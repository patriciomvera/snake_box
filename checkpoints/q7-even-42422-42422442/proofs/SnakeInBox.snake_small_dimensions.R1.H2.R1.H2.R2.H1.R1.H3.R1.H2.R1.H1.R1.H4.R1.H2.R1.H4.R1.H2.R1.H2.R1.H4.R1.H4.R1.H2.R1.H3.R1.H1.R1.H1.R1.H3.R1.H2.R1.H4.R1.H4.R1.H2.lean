import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s29424 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 105563317100568) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745617040) (lf 105565197156382) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 15772262603) (lf 720654015100207116) (lf 15772262603) (lf 15772262603)) (lf 132506789159081)) (node (node (lf 84122371432581) (lf 116561320247380) (lf 84122371432581) (lf 84122371432581)) (node (lf 128654337392778) (lf 9150503887250951602216) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858317001) (lf 96766955749396) (lf 114912858317001) (lf 114912858317001)) (lf 8892402629997261095088)) (node (node (lf 927828394321764486) (lf 8855121781696298680336) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443154597) (lf 136352328220792) (lf 16443154597) (lf 16443154597)) (node (lf 1777753) (lf 6567833615037838524454) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 3691192343) (lf 9150341748868272947224) (lf 3691192343) (lf 3691192343)) (node (lf 565315) (lf 8265096218100487585864) (lf 565315) (lf 565315)) (lf 1892581) (lf 3473749))) (node (node (node (lf 872488965) (lf 105564056305694) (lf 872488965) (lf 872488965)) (node (lf 99517413499013) (lf 1008911880251244574) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323595) (lf 8560036924712169029644) (lf 130306155323595) (lf 130306155323595)) (lf 15772246187)) (node (node (lf 10403029131) (lf 1008913531129298998) (lf 10403029131) (lf 10403029131)) (node (lf 3288686607) (lf 136351522848888) (lf 3288686607) (lf 3288686607)) (node (lf 132506252353737) (lf 1071947981517602854) (lf 132506252353737) (lf 132506252353737)) (lf 16712114389)) (node (node (lf 79724190736521) (lf 1116987275252531216) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953510069) (lf 1080980470881976404) (lf 12953510069) (lf 12953510069)) (node (lf 16711950553) (lf 7010564482205951082538) (lf 16711950553) (lf 16711950553)) (lf 3473689)) (node (node (lf 1253401) (lf 954862087250280472) (lf 1253401) (lf 1253401)) (node (lf 8412670172896167502018) (lf 93469226459178) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852597349) (lf 3309923))) (node (node (node (lf 13221798021) (lf 107215269986344) (lf 13221798021) (lf 13221798021)) (node (lf 1035927981061849222) (lf 9150666011339979096094) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 100949364644900102929465358) (lf 130851279847436) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8855504637150434525356)) (node (node (lf 112709673787531) (lf 131954281152547) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567661928462) (lf 918844286689706056) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 1728659) (lf 1044939577892864062) (lf 1728659) (lf 1728659)) (lf 2023667)) (node (node (lf 7674638247921714299016) (lf 954868683783176208) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12953395353) (lf 7822347328837284118582) (lf 12953395353) (lf 12953395353)) (node (lf 1663131) (lf 127555160834096) (lf 1663131) (lf 1663131)) (lf 3359023)) (node (node (lf 10671579283) (lf 1080969473886650392) (lf 10671579283) (lf 10671579283)) (node (lf 13893165191) (lf 7674476113383164837896) (lf 13893165191) (lf 13893165191)) (lf 7449944167) (lf 3375481))) (node (node (node (lf 22541129293831) (lf 116561320181844) (lf 22541129293831) (lf 22541129293831)) (node (lf 15637749927) (lf 864791195287994408) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412361) (lf 8781587005880947834894) (lf 53331750412361) (lf 53331750412361)) (lf 62129722695729)) (node (node (lf 2080497675) (lf 1008919579315667022) (lf 2080497675) (lf 2080497675)) (node (lf 132504104607889) (lf 1117015864433901664) (lf 132504104607889) (lf 132504104607889)) (node (lf 778311) (lf 6567788577942053109796) (lf 778311) (lf 778311)) (lf 1007723)) (node (node (lf 5704425477) (lf 6198817661073102192664) (lf 5704425477) (lf 5704425477)) (node (lf 4228276267) (lf 1080976073640771660) (lf 4228276267) (lf 4228276267)) (node (lf 778319) (lf 130855843250256) (lf 778319) (lf 778319)) (lf 3424585)) (node (node (lf 105014032031887) (lf 7600815249972386922526) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906181) (lf 90169080578056) (lf 128107668906181) (lf 128107668906181)) (lf 66528037642313) (lf 107215269789712)))) (node (node (node (node (lf 1335429) (lf 918841536568459288) (lf 1335429) (lf 1335429)) (node (lf 8265006124671624741008) (lf 954862087652933662) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8634004080183119200394) (lf 6567707499954620760076) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 8855486620552901755048)) (node (node (lf 92919001391241) (lf 123158390014048) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 9150539916047970631720) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 7674728321559367811092) (lf 123709085573321) (lf 123709085573321)) (lf 16443662515)) (node (node (lf 26939175854093) (lf 864777999537651728) (lf 26939175854093) (lf 26939175854093)) (node (lf 1499191) (lf 1008916279774150728) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 7010564480006927826982) (lf 5973385241) (lf 5973385241)) (lf 3178761)) (node (node (lf 3691241495) (lf 900814493675225112) (lf 3691241495) (lf 3691241495)) (node (lf 1613893) (lf 8855392031758801862734) (lf 1613893) (lf 1613893)) (lf 1876131) (lf 3490135))) (node (node (node (lf 2483134469) (lf 927848736225869854) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 8855337962174994251806) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306155323533) (lf 7010555458514021908492) (lf 130306155323533) (lf 130306155323533)) (lf 1639370194860933196)) (node (node (lf 11476787339) (lf 109964049014856) (lf 11476787339) (lf 11476787339)) (node (lf 7449485351) (lf 927841590339813430) (lf 7449485351) (lf 7449485351)) (node (lf 8855446076609906966728) (lf 936842191719497770) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 16443547861)) (node (node (lf 97317584773263) (lf 918833289694380048) (lf 97317584773263) (lf 97317584773263)) (node (lf 12953510057) (lf 1117024661063794800) (lf 12953510057) (lf 12953510057)) (node (lf 16711884953) (lf 97867943788586) (lf 16711884953) (lf 16711884953)) (lf 3391773)) (node (node (lf 1261056275853262868) (lf 864791194214252568) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 8412670172895966150788) (lf 104464342736958) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 6778560549) (lf 3244397))) (node (node (node (lf 4765048839) (lf 1080971124227833896) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 900814494748966952) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 792721504877281294) (lf 131405532717199) (lf 131405532717199)) (lf 16175194347)) (node (node (lf 112711552835717) (lf 136352327729187) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703057) (lf 1080973873275338824) (lf 7583703057) (lf 7583703057)) (node (lf 102762089264516544363790356) (lf 1044942876427747396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577781943)) (node (node (lf 3422724115) (lf 7527172381168909221904) (lf 3422724115) (lf 3422724115)) (node (lf 864791196094234776) (lf 9150539923744552026166) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 6510321741) (lf 104465550524466) (lf 6510321741) (lf 6510321741)) (lf 3359031)) (node (node (lf 156136825323532) (lf 7822347312344609701912) (lf 156136825323532) (lf 156136825323532)) (node (lf 44535120453641) (lf 7010429355525432049672) (lf 44535120453641) (lf 44535120453641)) (lf 16577798375) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 100067638165539) (lf 22541666230281) (lf 22541666230281)) (node (lf 15637749925) (lf 8264961092519480180776) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412305) (lf 792721505279934484) (lf 53331750412305) (lf 53331750412305)) (lf 111225344864161882050265136)) (node (node (lf 5301854223) (lf 1080987068958376032) (lf 5301854223) (lf 5301854223)) (node (lf 1080969475564830864) (lf 918834391621926966) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 103367511432038938879508502) (lf 6567806592340562624548) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1999068)) (node (node (lf 99516071190661) (lf 864778000074522648) (lf 99516071190661) (lf 99516071190661)) (node (lf 516127) (lf 1080977173152399438) (lf 516127) (lf 516127)) (lf 12986944728738600517712) (lf 3391821)) (node (node (lf 855771900802154638) (lf 9150341752166807830558) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8560262142083443769540) (lf 8781397851398063046664) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 108807456308923179341512744) (lf 954870333050617872)))) (node (node (node (node (lf 1335431) (lf 878294296917508126) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 864791194616905758) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 792721504743063564) (lf 44535388872717) (lf 44535388872717)) (lf 1925227)) (node (node (lf 6198790635083801870468) (lf 136352529547384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 792728653582860428) (lf 100067639132214) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573265) (lf 936838893184614436) (lf 123709085573265) (lf 123709085573265)) (lf 66528306159701)) (node (node (lf 44533509398543) (lf 6715371526736136437776) (lf 44533509398543) (lf 44533509398543)) (node (lf 11437512780695877238806) (lf 1008918478797406284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901705) (lf 104464745218086) (lf 8120901705) (lf 8120901705)) (lf 3408145)) (node (node (lf 10268893319) (lf 1008900884732313624) (lf 10268893319) (lf 10268893319)) (node (lf 97926681115941660810297348) (lf 9150666041026793046100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1892515) (lf 3375457))) (node (node (node (lf 10000343173) (lf 1116999920575774750) (lf 10000343173) (lf 10000343173)) (node (lf 3691323431) (lf 9150503881753393463326) (lf 3691323431) (lf 3691323431)) (node (lf 8707800064226900869260) (lf 7674701295563557027852) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175177957)) (node (node (lf 7453250302387237781643) (lf 113262583898190) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228210727) (lf 1116992774689718326) (lf 4228210727) (lf 4228210727)) (node (lf 8855446076609906933904) (lf 1044931881311469616) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2023543)) (node (node (lf 97317584773261) (lf 1080962876280012816) (lf 97317584773261) (lf 97317584773261)) (node (lf 16711606441) (lf 954868686333313078) (lf 16711606441) (lf 16711606441)) (node (lf 1007699) (lf 114360618450986) (lf 1007699) (lf 1007699)) (lf 3359007)) (node (node (lf 10268893333) (lf 7822239225953552613400) (lf 10268893333) (lf 10268893333)) (node (lf 4899528711) (lf 855780691794182192) (lf 4899528711) (lf 4899528711)) (lf 15638241445) (lf 3441009))) (node (node (node (lf 10134610055) (lf 12886310947) (lf 10134610055) (lf 10134610055)) (node (lf 26940786647049) (lf 819754099502661672) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071971074416656526) (lf 10738581518) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16175194319)) (node (node (lf 918828891447050372) (lf 918844288233209928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390276241) (lf 1080976072298594380) (lf 97318390276241) (lf 97318390276241)) (node (lf 8117540287063797563540) (lf 13959954512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693419988264583256)) (node (node (lf 12013707411) (lf 7822338300747308433424) (lf 12013707411) (lf 12013707411)) (node (lf 1116998272919339160) (lf 927851487286640712) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 761933) (lf 127555295051826) (lf 761933) (lf 761933)) (lf 3350935)) (node (node (lf 1288081174635470862) (lf 8855446045267516456984) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 99135754527527676485877828) (lf 855771899257929736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040911015) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 12886376483) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637749897) (lf 918839888374759464) (lf 15637749897) (lf 15637749897)) (node (lf 44535388905489) (lf 10738630676) (lf 44535388905489) (lf 44535388905489)) (lf 132507192107241)) (node (node (lf 113809185431687) (lf 6198790635077291409424) (lf 113809185431687) (lf 113809185431687)) (node (lf 7717969971) (lf 1080963978207559734) (lf 7717969971) (lf 7717969971)) (node (lf 1777815) (lf 96768029491236) (lf 1777815) (lf 1777815)) (lf 2015470)) (node (node (lf 810731505810817156) (lf 774711505085333528) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953575583) (lf 1117009268706312276) (lf 12953575583) (lf 12953575583)) (lf 123709890896033) (lf 3408207)) (node (node (lf 123705863954585) (lf 900814494077878302) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 96766150443016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 136904835915977) (lf 756694357796782104)))) (node (node (node (node (lf 1597579) (lf 98966650249246) (lf 1597579) (lf 1597579)) (node (lf 10773348921001831055364) (lf 900825489194156062) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 100344237589254090412032012) (lf 1044923083876270092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 15906726091)) (node (node (lf 7379454317793767399556) (lf 107215270101046) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062944631225090188) (lf 113261778665550) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 801732003874881574) (lf 114912724066449) (lf 114912724066449)) (lf 136905641320661)) (node (node (lf 10035389073414974177288) (lf 819749699845537808) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282290327) (lf 1008919578309034062) (lf 12282290327) (lf 12282290327)) (node (lf 14564368585) (lf 8781695105466144456742) (lf 14564368585) (lf 14564368585)) (lf 3424531)) (node (node (lf 10671546503) (lf 105565197107224) (lf 10671546503) (lf 10671546503)) (node (lf 125908377215173) (lf 14161117196) (lf 125908377215173) (lf 125908377215173)) (lf 1990851) (lf 3490145))) (node (node (node (lf 11074117765) (lf 878301994170105896) (lf 11074117765) (lf 11074117765)) (node (lf 819747502366670982) (lf 8855392005370522796062) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1695823) (lf 7674728317161321299980) (lf 1695823) (lf 1695823)) (lf 132507057627309)) (node (node (lf 1140957189) (lf 116561118134339) (lf 1140957189) (lf 1140957189)) (node (lf 7449403407) (lf 116561118855252) (lf 7449403407) (lf 7449403407)) (node (lf 679955) (lf 1044932980823097394) (lf 679955) (lf 679955)) (lf 16712130803)) (node (node (lf 114910844559497) (lf 8855256889685120040976) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711688373) (lf 7822320307239519846454) (lf 16711688373) (lf 16711688373)) (node (lf 1810635) (lf 8560145030894435418160) (lf 1810635) (lf 1810635)) (lf 3490079)) (node (node (lf 10268876937) (lf 918839887301017624) (lf 10268876937) (lf 10268876937)) (node (lf 13893181639) (lf 14161412144) (lf 13893181639) (lf 13893181639)) (lf 16443547845) (lf 3178869))) (node (node (node (lf 13356032135) (lf 109964250415176) (lf 13356032135) (lf 13356032135)) (node (lf 11342766245) (lf 954862088324022312) (lf 11342766245) (lf 11342766245)) (node (lf 44535523156041) (lf 97866064740366) (lf 44535523156041) (lf 44535523156041)) (lf 1974385)) (node (node (lf 1140973575) (lf 954875284275494988) (lf 1140973575) (lf 1140973575)) (node (lf 132503030833297) (lf 1008922876307046484) (lf 132503030833297) (lf 132503030833297)) (node (lf 729159) (lf 15839002732) (lf 729159) (lf 729159)) (lf 16712114409)) (node (node (lf 1677893651) (lf 8265096187314162008080) (lf 1677893651) (lf 1677893651)) (node (lf 1007679) (lf 1117002671636545608) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 127556503011396) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 105014166282395) (lf 6715371534432717832222) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485861384) (lf 6125057697579801018376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1908841) (lf 107213927612432))) (node (node (node (lf 92918464454791) (lf 109964250480712) (lf 92918464454791) (lf 92918464454791)) (node (lf 94569476931722) (lf 1080969474960392232) (lf 94569476931722) (lf 94569476931722)) (node (lf 62128917192777) (lf 91269397528596) (lf 62128917192777) (lf 62128917192777)) (lf 132507192074417)) (node (node (lf 711647915559436422) (lf 864774701002719248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 113262584037454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023623) (lf 127554355527716) (lf 2023623) (lf 2023623)) (lf 16510730430)) (node (node (lf 954862087250813060) (lf 7527028270378879615000) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953575585) (lf 7600977402648716738632) (lf 12953575585) (lf 12953575585)) (lf 123709823844512) (lf 3539279)) (node (node (lf 106113677861009) (lf 1008900885134966814) (lf 106113677861009) (lf 106113677861009)) (node (lf 7181279307) (lf 8560172030501967134728) (lf 7181279307) (lf 7181279307)) (lf 132506789388457) (lf 98966986489880))))) (node (node (node (node (node (lf 1106053) (lf 105564056256536) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 900818892124389406) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13758980235) (lf 7010402336126691033100) (lf 13758980235) (lf 13758980235)) (lf 136904835670185)) (node (node (lf 92918464454789) (lf 123157382692899) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318390292621) (lf 9150512894450206359592) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085573325) (lf 97866467393556) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919390896)) (node (node (lf 927828394254614662) (lf 6198817656675055681552) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443154581) (lf 918844287226576968) (lf 16443154581) (lf 16443154581)) (node (lf 6510288981) (lf 7674638259462424887334) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 2080563219) (lf 98967590469656) (lf 2080563219) (lf 2080563219)) (node (lf 1614019) (lf 8855392028460266979400) (lf 1614019) (lf 1614019)) (lf 1925349) (lf 3539285))) (node (node (node (lf 1409359877) (lf 107215269904414) (lf 1409359877) (lf 1409359877)) (node (lf 125906229502117) (lf 1080969474289303582) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 91268860657676) (lf 130305886871693) (lf 130305886871693)) (lf 1941613)) (node (node (lf 11476770955) (lf 1080963977066709046) (lf 11476770955) (lf 11476770955)) (node (lf 7449485355) (lf 105565331488822) (lf 7449485355) (lf 7449485355)) (node (lf 123709085524113) (lf 11141382182) (lf 123709085524113) (lf 123709085524113)) (lf 16712114357)) (node (node (lf 88520417992845) (lf 819754097892048912) (lf 88520417992845) (lf 88520417992845)) (node (lf 12282405033) (lf 1117009267901005908) (lf 12282405033) (lf 12282405033)) (node (lf 15101272217) (lf 7674647268860702900266) (lf 15101272217) (lf 15101272217)) (lf 3490073)) (node (node (lf 13745439023113) (lf 1008905282778824728) (lf 13745439023113) (lf 13745439023113)) (node (lf 7822338331541218279556) (lf 96767761342512) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047258149) (lf 3342691))) (node (node (node (lf 7231862348606289805445) (lf 900827139132686376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1384489) (lf 98967590600744) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 7010429358823966933006) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1957999)) (node (node (lf 95117487743109) (lf 131954281570416) (lf 95117487743109) (lf 95117487743109)) (node (lf 1450033) (lf 927851485944463432) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1071961175657136190) (lf 1744981) (lf 1744981)) (lf 16577880247)) (node (node (lf 7674638256168252850316) (lf 1008911879311720464) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16711688361) (lf 8855364996966898057270) (lf 16711688361) (lf 16711688361)) (node (lf 120960373571738) (lf 7674701316454277955634) (lf 120960373571738) (lf 120960373571738)) (lf 3440943)) (node (node (lf 10671579275) (lf 1116998270905679896) (lf 10671579275) (lf 10671579275)) (node (lf 8486430125394151096454) (lf 8559919828922833928200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7986815079) (lf 3408249))) (node (node (node (lf 40133852209159) (lf 123156846370912) (lf 40133852209159) (lf 40133852209159)) (node (lf 128104447402121) (lf 7379517376979811090472) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843434569) (lf 114358739402766) (lf 62127843434569) (lf 62127843434569)) (lf 62129454063665)) (node (node (lf 5301723147) (lf 1008922877850550356) (lf 5301723147) (lf 5301723147)) (node (lf 864788446778294416) (lf 1117024660526923888) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 974919) (lf 8560036937906308562980) (lf 974919) (lf 974919)) (lf 16443613405)) (node (node (lf 99516071190675) (lf 774706007527112728) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 1117004870659801164) (lf 1564735) (lf 1564735)) (lf 778271) (lf 3457353)) (node (node (lf 720663361889681550) (lf 7822176178857304195102) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 119310502109321) (lf 6494001586253917896712) (lf 119310502109321) (lf 119310502109321)) (lf 66528037642281) (lf 900827137522073616)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 1008911880453030032) (lf 1008905283181477918) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1679437) (lf 7674512144379207122956) (lf 1679437) (lf 1679437)) (lf 9150634525732254580904)) (node (node (lf 110511187435657) (lf 131953476264048) (lf 110511187435657) (lf 110511187435657)) (node (lf 130303739125901) (lf 8855446054063609479208) (lf 130303739125901) (lf 130303739125901)) (node (lf 132505178595529) (lf 8560226080294565445652) (lf 132505178595529) (lf 132505178595529)) (lf 16577880243)) (node (node (lf 44531361898509) (lf 7822131135164449013776) (lf 44531361898509) (lf 44531361898509)) (node (lf 34638307680295) (lf 1080973873812209736) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 7674647266661679644710) (lf 6510288969) (lf 6510288969)) (lf 3211529)) (node (node (lf 3691175943) (lf 918828892184739864) (lf 3691175943) (lf 3691175943)) (node (lf 46734412161093) (lf 9150539936938691559502) (lf 46734412161093) (lf 46734412161093)) (lf 1925351) (lf 3359067))) (node (node (node (lf 2483200005) (lf 954870333990141982) (lf 2483200005) (lf 2483200005)) (node (lf 8412526037914533249156) (lf 9150485867354883948574) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130305886822541) (lf 8560081960708442816524) (lf 130305886822541) (lf 130305886822541)) (lf 16175177963)) (node (node (lf 13624270987) (lf 109964250579016) (lf 13624270987) (lf 13624270987)) (node (lf 4228259855) (lf 954863188104085558) (lf 4228259855) (lf 4228259855)) (node (lf 8265082710607389065360) (lf 11409817642) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16443547829)) (node (node (lf 114909770817679) (lf 927840488949137424) (lf 114909770817679) (lf 114909770817679)) (node (lf 12953510041) (lf 900825490804768822) (lf 12953510041) (lf 12953510041)) (node (lf 761931) (lf 8560145027595900534826) (lf 761931) (lf 761931)) (lf 3440925)) (node (node (lf 10330573011789929414664) (lf 7379517368183718068248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1630279) (lf 104464342835262) (lf 1630279) (lf 1630279)) (lf 15906709733) (lf 3309933))) (node (node (node (lf 9597689991) (lf 1116999921246863400) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 954857690277511208) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 855771899660582926) (lf 131405532684431) (lf 131405532684431)) (lf 132507192090831)) (node (node (lf 774698310208405636) (lf 136352328081528) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695639569) (lf 1117002670294368328) (lf 62125695639569) (lf 62125695639569)) (node (lf 102762974726248130400632852) (lf 13154648132) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2039929)) (node (node (lf 10109185075051545919507) (lf 7600959357463881646096) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 1116998272919437480) (lf 8855446061760190873654) (lf 1116998272919437480) (lf 1116998272919437480)) (node (lf 794717) (lf 107764085456946) (lf 794717) (lf 794717)) (lf 3424567)) (node (node (lf 1302559) (lf 8265096191712208519192) (lf 1302559) (lf 1302559)) (node (lf 57729259986953) (lf 7231790284410349322248) (lf 57729259986953) (lf 57729259986953)) (lf 15638257863) (lf 3506553))) (node (node (node (lf 40133852274697) (lf 100067639058486) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104447385737) (lf 8855256902879259574312) (lf 128104447385737) (lf 128104447385737)) (node (lf 62127843434513) (lf 801728704534691860) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510795824)) (node (node (lf 87420906365067) (lf 1117015865977405536) (lf 87420906365067) (lf 87420906365067)) (node (lf 8855301943827363070096) (lf 927841590876684342) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1777875) (lf 7010528450110397169700) (lf 1777875) (lf 1777875)) (lf 1933532)) (node (node (lf 117108257235077) (lf 7822131139562495524888) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228309023) (lf 1117005970171428942) (lf 4228309023) (lf 4228309023)) (lf 1585320401457348696) (lf 3440973)) (node (node (lf 855771350710796430) (lf 98967590518814) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7969930299079227113608) (lf 91268592222216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 136905372803303) (lf 1008913528579162128)))) (node (node (node (node (lf 1597575) (lf 107213927727134) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 7822239229252087496734) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 801728703997820940) (lf 59928820162573) (lf 59928820162573)) (lf 7449976939)) (node (node (lf 7379382255801213173892) (lf 105565330522147) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907620) (lf 12886376620) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595473) (lf 1044925284241702948) (lf 132505178595473) (lf 132505178595473)) (lf 66528306045013)) (node (node (lf 26939175837705) (lf 864783497095872528) (lf 26939175837705) (lf 26939175837705)) (node (lf 11437512784544503480342) (lf 1080976072835465292) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5973286937) (lf 8560172046994641551398) (lf 5973286937) (lf 5973286937)) (lf 3440913)) (node (node (lf 12282175639) (lf 1080958478770372632) (lf 12282175639) (lf 12282175639)) (node (lf 97926681115943859833552900) (lf 855758701561626632) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1990891) (lf 3408225))) (node (node (node (lf 11074084997) (lf 98967322124328) (lf 11074084997) (lf 11074084997)) (node (lf 3691307015) (lf 7822347315643144585246) (lf 3691307015) (lf 3691307015)) (node (lf 8707854109071898132620) (lf 8560145011103226118156) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507057823917)) (node (node (lf 1155085) (lf 113262785462350) (lf 1155085) (lf 1155085)) (node (lf 2886000655) (lf 109964049088584) (lf 2886000655) (lf 2886000655)) (node (lf 8855446076609772716176) (lf 1071953479075741744) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8121147507)) (node (node (lf 114909770817677) (lf 1116991673299042320) (lf 114909770817677) (lf 114909770817677)) (node (lf 16711606425) (lf 1008911881861857334) (lf 16711606425) (lf 16711606425)) (node (lf 1007691) (lf 8781695107665167712298) (lf 1007691) (lf 1007691)) (lf 3408159)) (node (node (lf 10805780631) (lf 8855256894083166552088) (lf 10805780631) (lf 10805780631)) (node (lf 6912860231) (lf 855780692599488560) (lf 6912860231) (lf 6912860231)) (lf 16443613413) (lf 3457393))) (node (node (node (lf 11208351879) (lf 12886311075) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128485) (lf 105565197238312) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071971074416623758) (lf 91268994875406) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16040943823)) (node (node (lf 918828891648401540) (lf 954873085252239432) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 132503030833321) (lf 1117004869317623884) (lf 132503030833321) (lf 132503030833321)) (node (lf 9003002018649834406036) (lf 1071984265401319528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 13872496543863466164312)) (node (node (lf 12013723795) (lf 8855355968876922372112) (lf 12013723795) (lf 12013723795)) (node (lf 1116998272785121432) (lf 954873085050912840) (lf 1116998272785121432) (lf 1116998272785121432)) (node (lf 15101305045) (lf 134152364916786) (lf 15101305045) (lf 15101305045)) (lf 3547567)) (node (node (lf 10551960982613777367054) (lf 9150593950447406153752) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135164195684672269221896) (lf 936836692550746120) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16577781927) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 12886376611) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 927847087629516840) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192781) (lf 6567788569145960087572) (lf 62128917192781) (lf 62128917192781)) (lf 132507192107217)) (node (node (lf 113810124972175) (lf 774702708455309328) (lf 113810124972175) (lf 113810124972175)) (node (lf 133602945179827) (lf 1116992775226589238) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728711) (lf 7010564478907416199204) (lf 1728711) (lf 1728711)) (lf 2015422)) (node (node (lf 954846693886673028) (lf 6715371531134182948888) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12819292319) (lf 1080987068757049440) (lf 12819292319) (lf 12819292319)) (lf 123709622460577) (lf 3440975)) (node (node (lf 106113677910161) (lf 918828892587393054) (lf 106113677910161) (lf 106113677910161)) (node (lf 8560262142083443753096) (lf 8560090965708674318344) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 128108608430249) (lf 878294296514854936)))) (node (node (node (node (lf 1335443) (lf 107214464598046) (lf 1335443) (lf 1335443)) (node (lf 1315106069256880132) (lf 918839887703670814) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344827885064449117683724) (lf 1071944681640542220) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 15906726059)) (node (node (lf 1138699) (lf 918841538581725238) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 116560313548884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353741) (lf 855775199403425830) (lf 132506252353741) (lf 132506252353741)) (lf 16443662549)) (node (node (lf 10035389090457605750796) (lf 105564660170768) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16577388711) (lf 1080977172347093070) (lf 16577388711) (lf 16577388711)) (node (lf 16711885013) (lf 127554489745446) (lf 16711885013) (lf 16711885013)) (lf 3375385)) (node (node (lf 12282224791) (lf 900818891721736216) (lf 12282224791) (lf 12282224791)) (node (lf 117111478853765) (lf 9530138638) (lf 117111478853765) (lf 117111478853765)) (lf 1990819) (lf 3514795))) (node (node (node (lf 13221601413) (lf 105564390883363) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981128999074) (lf 9150539910550412492830) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 61028197556295) (lf 107761535320076) (lf 61028197556295) (lf 61028197556295)) (lf 15906676941)) (node (node (lf 5167521805) (lf 116561320345684) (lf 5167521805) (lf 5167521805)) (node (lf 7449600015) (lf 123158188621920) (lf 7449600015) (lf 7449600015)) (node (lf 1745107) (lf 11946688562) (lf 1745107) (lf 1745107)) (lf 2040055)) (node (node (lf 114910844690577) (lf 900825488254631952) (lf 114910844690577) (lf 114910844690577)) (node (lf 12148088985) (lf 8855337975369133785142) (lf 12148088985) (lf 12148088985)) (node (lf 1810587) (lf 104465416306736) (lf 1810587) (lf 1810587)) (lf 3522847)) (node (node (lf 10805780617) (lf 927847086555775000) (lf 10805780617) (lf 10805780617)) (node (lf 15503794375) (lf 1071984262045827155) (lf 15503794375) (lf 15503794375)) (lf 16443547813) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 112161730093132) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447402149) (lf 1008905283852566568) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412365) (lf 7674701296663068655630) (lf 53331750412365) (lf 53331750412365)) (lf 62129856946281)) (node (node (lf 2080514063) (lf 1008918479804039244) (lf 2080514063) (lf 2080514063)) (node (lf 106114751733905) (lf 1080980470345105492) (lf 106114751733905) (lf 106114751733905)) (node (lf 974937) (lf 15973220462) (lf 974937) (lf 974937)) (lf 16712016089)) (node (node (lf 5704425491) (lf 8855391997673941401616) (lf 5704425491) (lf 5704425491)) (node (lf 417835) (lf 927853686309896268) (lf 417835) (lf 417835)) (node (lf 1810645) (lf 8781695128555888640080) (lf 1810645) (lf 1810645)) (lf 3342663)) (node (node (lf 88521357582479) (lf 864783498035396638) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147973) (lf 6493992579054663139336) (lf 128106595147973) (lf 128106595147973)) (lf 66528037642343) (lf 98966986424336))) (node (node (node (lf 110510650499207) (lf 112162266964044) (lf 110510650499207) (lf 110510650499207)) (node (lf 128654404575394) (lf 1116998271979421736) (lf 128654404575394) (lf 128654404575394)) (node (lf 53331750363153) (lf 7010528441314304147476) (lf 53331750363153) (lf 53331750363153)) (lf 132507191877809)) (node (node (lf 7600770206283894702214) (lf 7526956208386795044880) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1089971177395601554) (lf 116561118920788) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 6567806593440074252326) (lf 1630359) (lf 1630359)) (lf 3162371)) (node (node (lf 1237015) (lf 7822176175558769311768) (lf 1237015) (lf 1237015)) (node (lf 106115691323553) (lf 8855355999663247949896) (lf 106115691323553) (lf 106115691323553)) (lf 123709823778976) (lf 3375445)) (node (node (lf 123705863905425) (lf 1080958479173025822) (lf 123705863905425) (lf 123705863905425)) (node (lf 5167996939) (lf 114358336749576) (lf 5167996939) (lf 5167996939)) (lf 128108474212521) (lf 107214464548888))))) (node (node (node (node (node (lf 1138821) (lf 105563317362712) (lf 1138821) (lf 1138821)) (node (lf 1008911880453079192) (lf 918833290633904158) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 15772278987) (lf 7674485122781442850828) (lf 15772278987) (lf 15772278987)) (lf 9150666052579048063176)) (node (node (lf 110510650499205) (lf 123157383241824) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577771) (lf 8265096200508301541416) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178595533) (lf 7674701299961603538964) (lf 132505178595533) (lf 132505178595533)) (lf 1085498367650955440)) (node (node (lf 1187857) (lf 810734804009205776) (lf 1187857) (lf 1187857)) (node (lf 134702322458773) (lf 927851486481334344) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 8560081975002093977638) (lf 5973385289) (lf 5973385289)) (lf 3514795)) (node (node (lf 3691175955) (lf 819749700382408728) (lf 3691175955) (lf 3691175955)) (node (lf 1630403) (lf 8855365009061525962828) (lf 1630403) (lf 1630403)) (lf 1990885) (lf 3359063))) (node (node (node (lf 2483101701) (lf 900827138461597726) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 1116998271308333086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323589) (lf 6567806579146423091212) (lf 130306155323589) (lf 130306155323589)) (lf 62129722662989)) (node (node (lf 13624254603) (lf 1080971125167358006) (lf 13624254603) (lf 13624254603)) (node (lf 4228259879) (lf 900819992575541302) (lf 4228259879) (lf 4228259879)) (node (lf 132505178546321) (lf 801734202898137130) (lf 132505178546321) (lf 132505178546321)) (lf 136905641205973)) (node (node (lf 97316511015053) (lf 105565197041680) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282405017) (lf 1080987067951743072) (lf 12282405017) (lf 12282405017)) (node (lf 16711885001) (lf 8560090984400371990570) (lf 16711885001) (lf 16711885001)) (lf 3522841)) (node (node (lf 1261021641035644936) (lf 1080962876816883736) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8412634141899923931268) (lf 116010289201200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7315693605) (lf 3342697))) (node (node (node (lf 1543577607) (lf 954870334661230632) (lf 1543577607) (lf 1543577607)) (node (lf 26940786663461) (lf 819749701456150568) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405666967751) (lf 7674512145478718750734) (lf 131405666967751) (lf 131405666967751)) (lf 7584211023)) (node (node (lf 112709673787525) (lf 131954281152579) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288670225) (lf 954873083708735560) (lf 3288670225) (lf 3288670225)) (node (lf 64327135043605) (lf 12751994942) (lf 64327135043605) (lf 64327135043605)) (lf 2023655)) (node (node (lf 7674638256168252850312) (lf 1080969473349779472) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16711688345) (lf 8265096208204882935862) (lf 16711688345) (lf 16711688345)) (node (lf 1810525) (lf 8560145031993947045938) (lf 1810525) (lf 1810525)) (lf 3457327)) (node (node (lf 86871821664394) (lf 8265060162915189489688) (lf 86871821664394) (lf 86871821664394)) (node (lf 1646665) (lf 76974940848136) (lf 1646665) (lf 1646665)) (lf 7047274567) (lf 3424633))) (node (node (node (lf 13745036271621) (lf 123158389948512) (lf 13745036271621) (lf 13745036271621)) (node (lf 11879653541) (lf 7527091329569755938856) (lf 11879653541) (lf 11879653541)) (node (lf 44535523123217) (lf 8781695092272004923406) (lf 44535523123217) (lf 44535523123217)) (lf 13577312605488510992464)) (node (node (lf 2080497671) (lf 1080980471888609364) (lf 2080497671) (lf 2080497671)) (node (lf 1080961228892078224) (lf 105565331554358) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 581655) (lf 8781397866791225835556) (lf 581655) (lf 581655)) (lf 16376496348)) (node (node (lf 117108257235091) (lf 810734804546076696) (lf 117108257235091) (lf 117108257235091)) (node (lf 516151) (lf 954876383585796174) (lf 516151) (lf 516151)) (lf 1843297) (lf 3539273)) (node (node (lf 855771900802187414) (lf 8264898036627138740254) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 128106595131529) (lf 6567788562548890320904) (lf 128106595131529) (lf 128106595131529)) (lf 62129453998121) (lf 918841536031588368)))) (node (node (node (node (lf 1138823) (lf 1080971123154092056) (lf 1138823) (lf 1138823)) (node (lf 303139) (lf 1080962877219536926) (lf 303139) (lf 303139)) (node (lf 59928551710789) (lf 81373255860236) (lf 59928551710789) (lf 59928551710789)) (lf 9150666052579047833768)) (node (node (lf 110512261177481) (lf 131954483036272) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304007577765) (lf 9150593959243499175976) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858284177) (lf 801730904363253796) (lf 114912858284177) (lf 114912858284177)) (lf 1108019665060905138)) (node (node (lf 26939175854089) (lf 774711504548462608) (lf 26939175854089) (lf 26939175854089)) (node (lf 30239992635415) (lf 1117002670831239240) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 8560090982201348735014) (lf 8120967257) (lf 8120967257)) (lf 3293449)) (node (node (lf 10268893331) (lf 927836091439497240) (lf 10268893331) (lf 10268893331)) (node (lf 55531042086981) (lf 8855446078252865290324) (lf 55531042086981) (lf 55531042086981)) (lf 1990887) (lf 3391835))) (node (node (node (lf 4630814725) (lf 1008913529518686238) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 7822338308443889827870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854109071898132676) (lf 96766418878476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906726093)) (node (node (lf 11476885643) (lf 112163072270412) (lf 11476885643) (lf 11476885643)) (node (lf 7449600049) (lf 1008906383632629814) (lf 7449600049) (lf 7449600049)) (node (lf 8855378520966094717072) (lf 855780696961564720) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16443416757)) (node (node (lf 88520417976457) (lf 954862086713409552) (lf 88520417976457) (lf 88520417976457)) (node (lf 16711688375) (lf 918839889314283574) (lf 16711688375) (lf 16711688375)) (node (lf 1007709) (lf 104465013653546) (lf 1007709) (lf 1007709)) (lf 3473693)) (node (node (lf 1261056275853262856) (lf 7527091320773662916632) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 5302198343) (lf 1310803) (lf 5302198343) (lf 5302198343)) (lf 16443580645) (lf 3342701))) (node (node (node (lf 11208302727) (lf 12081004707) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128487) (lf 1008900885806055464) (lf 57727649128487) (lf 57727649128487)) (node (lf 1071971074416656582) (lf 936836692953399310) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16175194343)) (node (node (lf 918813498284261508) (lf 136352327729219) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1369155862660448272) (lf 927853684967718988) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 134704470204565) (lf 1044949473497514064) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466164312)) (node (node (lf 10134659219) (lf 8855337954478412857360) (lf 10134659219) (lf 10134659219)) (node (lf 1116998272919437464) (lf 9150666024534118629430) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6241820749) (lf 8560226096787239862322) (lf 6241820749) (lf 6241820749)) (lf 3506487)) (node (node (lf 1288081172555022350) (lf 8855392002071987912728) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 44535120437257) (lf 7674512142180183867400) (lf 44535120437257) (lf 44535120437257)) (lf 15638257831) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 100067638272054) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653513) (lf 9150404808059149271080) (lf 11879653513) (lf 11879653513)) (node (lf 53331750395977) (lf 882793497827508244) (lf 53331750395977) (lf 53331750395977)) (lf 13577312605488242360368)) (node (node (lf 113809185431691) (lf 1117024662070427760) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 954863188640956470) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 7010555471708161441828) (lf 1777863) (lf 1777863)) (lf 16376496348)) (node (node (lf 117110136316053) (lf 8855148807692109463576) (lf 117110136316053) (lf 117110136316053)) (node (lf 106115691372703) (lf 1008922877649223764) (lf 106115691372703) (lf 106115691372703)) (lf 1585320401457348688) (lf 3457357)) (node (node (lf 88521357598865) (lf 819749700785061918) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560226109437932765320) (lf 7010555456314998652936) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132506789404873) (lf 1116999919636250640)))) (node (node (node (node (lf 1204363) (lf 98966649987102) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 8855256897381701435422) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 855771899526365196) (lf 59928551661581) (lf 59928551661581)) (lf 7315742795)) (node (node (lf 7379454317793297612932) (lf 105565331415094) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8707655931444491223180) (lf 109963243782216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085556937) (lf 11007164452) (lf 123709085556937) (lf 123709085556937)) (lf 1675403390463279188)) (node (node (lf 44531361882121) (lf 8264898028930557345808) (lf 44531361882121) (lf 44531361882121)) (node (lf 12819292327) (lf 1117004869854494796) (lf 12819292327) (lf 12819292327)) (node (lf 8120901657) (lf 8560226090190170095654) (lf 8120901657) (lf 8120901657)) (lf 3457297)) (node (node (lf 10671546515) (lf 1116987275789402136) (lf 10671546515) (lf 10671546515)) (node (lf 117111747322053) (lf 87970326142988) (lf 117111747322053) (lf 117111747322053)) (lf 1925315) (lf 3440993))) (node (node (node (lf 13221568645) (lf 107214464679976) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 9150512888952648220702) (lf 6912663591) (lf 6912663591)) (node (lf 8707854107422429315212) (lf 8781505939988143390732) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 1140957195) (lf 116561118134307) (lf 1140957195) (lf 1140957195)) (node (lf 7449436199) (lf 112163072344140) (lf 7449436199) (lf 7449436199)) (node (lf 696403) (lf 11812470832) (lf 696403) (lf 696403)) (lf 8121147495)) (node (node (lf 114910844559501) (lf 864791193677381648) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953493673) (lf 1080969475899916342) (lf 12953493673) (lf 12953493673)) (node (lf 12765696389844770111562) (lf 7010564485504485965872) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3440927)) (node (node (lf 10268893321) (lf 9150404799263056248856) (lf 10268893321) (lf 10268893321)) (node (lf 5302181895) (lf 936845485086998576) (lf 5302181895) (lf 5302181895)) (lf 15906676933) (lf 3482023))) (node (node (node (lf 13355835527) (lf 12886310979) (lf 13355835527) (lf 13355835527)) (node (lf 57727112224777) (lf 918833291304992808) (lf 57727112224777) (lf 57727112224777)) (node (lf 1071970524325265550) (lf 7010528438015769264142) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16040911055)) (node (node (lf 1171471) (lf 1008916280780783688) (lf 1171471) (lf 1171471)) (node (lf 106114751766673) (lf 1008919577772163150) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 1099005863165591656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1693419988264484952)) (node (node (lf 7748434236364146507923) (lf 7822347307946563190800) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516147) (lf 1008916280579457096) (lf 516147) (lf 516147)) (node (lf 15101305037) (lf 8560226106682844512324) (lf 15101305037) (lf 15101305037)) (lf 3178821)) (node (node (lf 88521357615255) (lf 774711505487986718) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754527523827993837576) (lf 1044923083607834632) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15503777959) (lf 878288798419763216))) (node (node (node (lf 79791760605869319544422404) (lf 12886376515) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 954868685393788968) (lf 1400875) (lf 1400875)) (node (lf 53331750395921) (lf 7010510426915794632724) (lf 53331750395921) (lf 53331750395921)) (lf 132507192107185)) (node (node (lf 113810124955787) (lf 810731505474273296) (lf 113810124955787) (lf 113810124955787)) (node (lf 819754100241744018) (lf 109964049154120) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2023635) (lf 97867541135396) (lf 2023635) (lf 2023635)) (lf 1949886)) (node (node (lf 954862087250813074) (lf 864783497632743448) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105565935550622) (lf 1117015865776078944) (lf 105565935550622) (lf 105565935550622)) (lf 123709823844560) (lf 3457359)) (node (node (lf 123705863954577) (lf 927836091842150430) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 7674701293364533772296) (lf 1663051) (lf 1663051)) (lf 136905372803301) (lf 94568939978776)))) (node (node (node (node (lf 1597587) (lf 819744752982736926) (lf 1597587) (lf 1597587)) (node (lf 99517413531813) (lf 927847086958428190) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 10738565132) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16040943819)) (node (node (lf 1006739467) (lf 927848737836482614) (lf 1006739467) (lf 1006739467)) (node (lf 3288686631) (lf 123157383315552) (lf 3288686631) (lf 3288686631)) (node (lf 123709085556881) (lf 936839992696242214) (lf 123709085556881) (lf 123709085556881)) (lf 16443662517)) (node (node (lf 10035389090457605750792) (lf 900814493138354192) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105015642841239) (lf 1117005969366122574) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368537) (lf 6567833617236861780010) (lf 14564368537) (lf 14564368537)) (lf 3408153)) (node (node (lf 12282159239) (lf 918833290231250968) (lf 12282159239) (lf 12282159239)) (node (lf 125908377247941) (lf 1071972719723921428) (lf 125908377247941) (lf 125908377247941)) (lf 8929278100447367282850) (lf 3539297))) (node (node (node (lf 11074183301) (lf 105564391890984) (lf 11074183301) (lf 11074183301)) (node (lf 1035920284480454790) (lf 8855446048566051340318) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644900102929465414) (lf 8560226075896518934540) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 15906676909)) (node (node (lf 5167489029) (lf 123158188548192) (lf 5167489029) (lf 5167489029)) (node (lf 11142328850567661961254) (lf 131954281644144) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1728707) (lf 882809991307231294) (lf 1728707) (lf 1728707)) (lf 16712130791)) (node (node (lf 6493974569610265067656) (lf 918839886764146704) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 16711590057) (lf 7822338321638029361206) (lf 16711590057) (lf 16711590057)) (node (lf 1728715) (lf 114361021104176) (lf 1728715) (lf 1728715)) (lf 3227941)) (node (node (lf 14563877001) (lf 954868684320047128) (lf 14563877001) (lf 14563877001)) (node (lf 13490512007) (lf 5239505895649074839560) (lf 13490512007) (lf 13490512007)) (lf 15369543845) (lf 3342709))) (node (node (node (lf 1122313) (lf 112163273670732) (lf 1122313) (lf 1122313)) (node (lf 11879653543) (lf 1080962877890625576) (lf 11879653543) (lf 11879653543)) (node (lf 62127843434573) (lf 8560145012202737745934) (lf 62127843434573) (lf 62127843434573)) (lf 62129856946225)) (node (node (lf 43432789811215) (lf 1117004870861127756) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607913) (lf 1117009267364134996) (lf 132504104607913) (lf 132504104607913)) (node (lf 729111) (lf 16375873652) (lf 729111) (lf 729111)) (lf 1121531563521933528)) (node (node (lf 1677893637) (lf 8855446040869469945872) (lf 1677893637) (lf 1677893637)) (node (lf 1007667) (lf 954875284074168396) (lf 1007667) (lf 1007667)) (node (lf 1810637) (lf 9003056057440805912656) (lf 1810637) (lf 1810637)) (lf 3375433)) (node (node (lf 105014166282391) (lf 7379454321087469649950) (lf 105014166282391) (lf 105014166282391)) (node (lf 110514274869385) (lf 8560027915313891016712) (lf 110514274869385) (lf 110514274869385)) (lf 66527500754985) (lf 878301992559493136))) (node (node (node (lf 110511187370119) (lf 113262785364046) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053936882281627786) (lf 9150485872852442087464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843385361) (lf 7010555462912068419604) (lf 62127843385361) (lf 62127843385361)) (lf 132507057856721)) (node (node (lf 927820697673220230) (lf 7822104113566684741648) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16443154611) (lf 123158188687456) (lf 16443154611) (lf 16443154611)) (node (lf 2023575) (lf 7010528451209908797478) (lf 2023575) (lf 2023575)) (lf 3195139)) (node (node (lf 1677910035) (lf 8264898033328603856920) (lf 1677910035) (lf 1677910035)) (node (lf 12953460897) (lf 7822347338732888768584) (lf 12953460897) (lf 12953460897)) (lf 123709555343520) (lf 3391829)) (node (node (lf 123708011454617) (lf 1116987276192055326) (lf 123708011454617) (lf 123708011454617)) (node (lf 7181262859) (lf 8781695088973470040072) (lf 7181262859) (lf 7181262859)) (lf 136905372803273) (lf 819744752580083736))))) (node (node (node (node (node (lf 1204357) (lf 107215269855256) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079184) (lf 927840489888661534) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893197963) (lf 720657313635139596) (lf 13893197963) (lf 13893197963)) (lf 9150666052579048063144)) (node (node (lf 110512261111941) (lf 123157382692931) (lf 110512261111941) (lf 110512261111941)) (node (lf 95119232770189) (lf 8855392010868080934952) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858316945) (lf 8560145015501272629268) (lf 114912858316945) (lf 114912858316945)) (lf 1085497268139327664)) (node (node (lf 9346855575561) (lf 6715326490739862650896) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098977826827436180) (lf 954873084245606472) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 96768163708966) (lf 8120901717) (lf 8120901717)) (lf 3547567)) (node (node (lf 2080563207) (lf 105564660236312) (lf 2080563207) (lf 2080563207)) (node (lf 1663171) (lf 9150539935839179931724) (lf 1663171) (lf 1663171)) (lf 1876163) (lf 3424599))) (node (node (node (lf 4630585349) (lf 918841536971112478) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 7822320294045380313118) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 7010528436916257636364) (lf 114912724033677) (lf 114912724033677)) (lf 1639371844329750628)) (node (node (lf 10403045515) (lf 1116999922186387510) (lf 10403045515) (lf 10403045515)) (node (lf 3288653839) (lf 918834391085056054) (lf 3288653839) (lf 3288653839)) (node (lf 132506252353681) (lf 855777398426681386) (lf 132506252353681) (lf 132506252353681)) (lf 136905641074869)) (node (node (lf 114908697059469) (lf 900818891184865296) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711606453) (lf 1117015864970772576) (lf 16711606453) (lf 16711606453)) (node (lf 14564270233) (lf 8707664936990316838954) (lf 14564270233) (lf 14564270233)) (lf 3375389)) (node (node (lf 10330573011789929414664) (lf 1116991673835913240) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670170696942895236) (lf 96767761440816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7852564549) (lf 3178861))) (node (node (node (lf 4764852231) (lf 1008913530189774888) (lf 4764852231) (lf 4764852231)) (node (lf 22542605918217) (lf 105564660367400) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405666967695) (lf 747685508603494414) (lf 131405666967695) (lf 131405666967695)) (lf 7449960527)) (node (node (lf 112711552868493) (lf 131954483134576) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703081) (lf 1008916279237279816) (lf 7583703081) (lf 7583703081)) (node (lf 102762974726248130400632900) (lf 936856485370658884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023607)) (node (node (lf 7674638256168252833928) (lf 1116998270368808976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711491737) (lf 8855392018564662329398) (lf 16711491737) (lf 16711491737)) (node (lf 6510321749) (lf 8707718984583891894322) (lf 6510321749) (lf 6510321749)) (lf 3326257)) (node (node (lf 172045) (lf 8855355973274968883224) (lf 172045) (lf 172045)) (node (lf 57729796874311) (lf 720654014831771656) (lf 57729796874311) (lf 57729796874311)) (lf 16040927463) (lf 3449251))) (node (node (node (lf 40134925950981) (lf 136352529481848) (lf 40134925950981) (lf 40134925950981)) (node (lf 11342749833) (lf 7822239234749645635624) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192783) (lf 765699907515662356) (lf 62128917192783) (lf 62128917192783)) (lf 13577312605488510992432)) (node (node (lf 5301723143) (lf 1117009268907638868) (lf 5301723143) (lf 5301723143)) (node (lf 1080969475564863632) (lf 900819993112412214) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974871) (lf 91270471270436) (lf 974871) (lf 974871)) (lf 1999084)) (node (node (lf 117110136283283) (lf 6715326495137909162008) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309023) (lf 1008919579114340430) (lf 4228309023) (lf 4228309023)) (lf 12986944728738600517712) (lf 3375437)) (node (node (lf 855771900802187406) (lf 8855193846986918133790) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 128107668971721) (lf 8560036922513145774088) (lf 128107668971721) (lf 128107668971721)) (lf 66527500509225) (lf 954852740864573456)))) (node (node (node (node (lf 1204359) (lf 1116999920173121560) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 1116991674238566430) (lf 1351843) (lf 1351843)) (node (lf 42336231399437) (lf 738678309214519308) (lf 42336231399437) (lf 42336231399437)) (lf 9150666052578913616040)) (node (node (lf 110512261243017) (lf 136351522775160) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 9150666016837537234984) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 855774099891798052) (lf 132506252353743) (lf 132506252353743)) (lf 2007157)) (node (node (lf 44531361898505) (lf 810740301567426576) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437512784544503578646) (lf 954875283268862028) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288921) (lf 97867675353126) (lf 6510288921) (lf 6510288921)) (lf 3375377)) (node (node (lf 10671562903) (lf 954857689203769368) (lf 10671562903) (lf 10671562903)) (node (lf 97926090784102505085681668) (lf 9150593983432754987092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1892547) (lf 3318163))) (node (node (node (lf 9463472261) (lf 1080971123556745246) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8855355976573503766558) (lf 1368103) (lf 1368103)) (node (lf 8117504253868195217548) (lf 7010564465713276665868) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726061)) (node (node (lf 13624500363) (lf 112163273834572) (lf 13624500363) (lf 13624500363)) (node (lf 7449485327) (lf 1080963977670688822) (lf 7449485327) (lf 7449485327)) (node (lf 8855446076609906966672) (lf 936845490254381104) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 9150688575524852891828)) (node (node (lf 114908697043081) (lf 1008905282241953808) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282306713) (lf 927847088569040950) (lf 12282306713) (lf 12282306713)) (node (lf 680011) (lf 8560226092389193351210) (lf 680011) (lf 680011)) (lf 3522845)) (node (node (lf 1261056275853246472) (lf 7600878297068635340824) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 6912811079) (lf 14161330214) (lf 6912811079) (lf 6912811079)) (lf 15638241477) (lf 3375473))) (node (node (node (lf 13355786375) (lf 100067102187574) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241161) (lf 1116987276863143976) (lf 57727112241161) (lf 57727112241161)) (node (lf 936862535504150670) (lf 1071944681774759950) (lf 936862535504150670) (lf 936862535504150670)) (lf 132507192058063)) (node (node (lf 918828891648401546) (lf 136352529645688) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766697) (lf 1008918478260535372) (lf 106114751766697) (lf 106114751766697)) (node (lf 9003002018649834406084) (lf 1062963872007028816) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1693419988264583272)) (node (node (lf 10403094675) (lf 7600977371862391160848) (lf 10403094675) (lf 10403094675)) (node (lf 1116992775226982552) (lf 918844288031883336) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 761941) (lf 114361155321906) (lf 761941) (lf 761941)) (lf 3522871)) (node (node (lf 1288081174635470870) (lf 9150539907251877609496) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 57729259970569) (lf 792721504474628104) (lf 57729259970569) (lf 57729259970569)) (lf 16040911047) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 107214598996022) (lf 40134926082057) (lf 40134926082057)) (node (lf 15637815465) (lf 900825489865244712) (lf 15637815465) (lf 15637815465)) (node (lf 62127843418185) (lf 1044923084413141012) (lf 62127843418185) (lf 62127843418185)) (lf 13577312604388730732592)) (node (node (lf 87420906365063) (lf 5829855753602429288464) (lf 87420906365063) (lf 87420906365063)) (node (lf 3691405331) (lf 1008906384169500726) (lf 3691405331) (lf 3691405331)) (node (lf 2023641) (lf 8560081973902582349860) (lf 2023641) (lf 2023641)) (lf 16577847487)) (node (node (lf 117110136283269) (lf 9150296712871999160344) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953575607) (lf 1080980471687282772) (lf 12953575607) (lf 12953575607)) (lf 1585320401457315920) (lf 3359055)) (node (node (lf 106113677910169) (lf 105564660285470) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262138234951729288) (lf 8560081958509419560968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132506789404841) (lf 878288798956634136)))) (node (node (node (node (lf 1335435) (lf 98966986539038) (lf 1335435) (lf 1335435)) (node (lf 1315106069458231330) (lf 9150404802561591132190) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 100344827939109294114947140) (lf 936836692819181580) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16040960235)) (node (node (lf 7379454317793767399558) (lf 105565330628662) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1062946280693907596) (lf 112162267037772) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132505178579145) (lf 792724804620124198) (lf 132505178579145) (lf 132505178579145)) (lf 16712114419)) (node (node (lf 44533509398537) (lf 98967590404112) (lf 44533509398537) (lf 44533509398537)) (node (lf 12819292311) (lf 954876382780489806) (lf 12819292311) (lf 12819292311)) (node (lf 15101272277) (lf 114360350015526) (lf 15101272277) (lf 15101272277)) (lf 3522833)) (node (node (lf 12282159251) (lf 819754098428919832) (lf 12282159251) (lf 12282159251)) (node (lf 112713432342661) (lf 950373879980359692) (lf 112713432342661) (lf 112713432342661)) (lf 1925283) (lf 3473761))) (node (node (node (lf 10000375941) (lf 819747502097350696) (lf 10000375941) (lf 10000375941)) (node (lf 100616656707719) (lf 8265096195010743402526) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898083468) (lf 104463000387596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175177901)) (node (node (lf 5167489035) (lf 116561118781524) (lf 5167489035) (lf 5167489035)) (node (lf 7449436175) (lf 113262583971918) (lf 7449436175) (lf 7449436175)) (node (lf 942163) (lf 855781796473192498) (lf 942163) (lf 942163)) (lf 8121147447)) (node (node (lf 97317584773257) (lf 7822239221555506102288) (lf 97317584773257) (lf 97317584773257)) (node (lf 12953493657) (lf 1116998272918945846) (lf 12953493657) (lf 12953493657)) (node (lf 1810643) (lf 7674701315354766327856) (lf 1810643) (lf 1810643)) (lf 3473695)) (node (node (lf 10805780629) (lf 900825488791502872) (lf 10805780629) (lf 10805780629)) (node (lf 98531217785703672605851654) (lf 950373882396278832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676901) (lf 3506545))) (node (node (node (lf 11208417415) (lf 13087801516) (lf 11208417415) (lf 11208417415)) (node (lf 57727649128457) (lf 927840490559750184) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 7010555459613533536270) (lf 1712209) (lf 1712209)) (lf 1080995317913796814)) (node (node (lf 1140973579) (lf 1117002671837872200) (lf 1140973579) (lf 1140973579)) (node (lf 132504104607917) (lf 1117005968829251662) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 15570567272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1693419988130267224)) (node (node (lf 1220629) (lf 8855364976076177129488) (lf 1220629) (lf 1220629)) (node (lf 516139) (lf 1080973874617516104) (lf 516139) (lf 516139)) (node (lf 1843421) (lf 114362363281476) (lf 1843421) (lf 1843421)) (lf 3342661)) (node (node (lf 88521357615247) (lf 810740302506950686) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527527676485877768) (lf 10738532360) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9076870068535266164902) (lf 94568939913232))) (node (node (node (lf 84122371432583) (lf 13087801524) (lf 84122371432583) (lf 84122371432583)) (node (lf 876587) (lf 1008911880922333224) (lf 876587) (lf 876587)) (node (lf 62127843418129) (lf 8560036929110215540756) (lf 62127843418129) (lf 62127843418129)) (lf 132507192074449)) (node (node (lf 113810124955783) (lf 6715299469142098378768) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089971177462849698) (lf 112163072409676) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728663) (lf 8781695104366632828964) (lf 1728663) (lf 1728663)) (lf 16510730430)) (node (node (lf 954862087049461892) (lf 7379454317788934766616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575601) (lf 1117024661869101168) (lf 12953575601) (lf 12953575601)) (lf 1013430876934635680) (lf 3490127)) (node (node (lf 123708011454623) (lf 954857689606422558) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302231115) (lf 7674728314962298044424) (lf 5302231115) (lf 5302231115)) (lf 132506789388489) (lf 107213927677976)))) (node (node (node (node (lf 7158066364012550996100) (lf 878301993499017246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 954868684722700318) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114897932) (lf 7010510422517748121612) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943787)) (node (node (lf 9597722763) (lf 954870335600754742) (lf 9597722763) (lf 9597722763)) (node (lf 4228259883) (lf 131953476337776) (lf 4228259883) (lf 4228259883)) (node (lf 132505178579089) (lf 1044926383753330726) (lf 132505178579089) (lf 132505178579089)) (lf 16712114405)) (node (node (lf 10035389090457605734408) (lf 954857688666898448) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 135802505322675) (lf 1008922876843917396) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272265) (lf 96768432144426) (lf 15101272265) (lf 15101272265)) (lf 3424537)) (node (node (lf 6715326495144419672198) (lf 927840489486008344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 117111747289221) (lf 14161182740) (lf 117111747289221) (lf 117111747289221)) (lf 7315726437) (lf 3162467))) (node (node (node (lf 13221666949) (lf 105564391104552) (lf 13221666949) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 9150593953745941037086) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100948774286038799349235726) (lf 127552744914956) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906480301)) (node (node (lf 95117487743115) (lf 123158390112352) (lf 95117487743115) (lf 95117487743115)) (node (lf 11142328850567661961230) (lf 136352328155256) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1990867) (lf 936853186835775550) (lf 1990867) (lf 1990867)) (lf 16712130743)) (node (node (lf 7674566190327676371080) (lf 927847086018904080) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16711590041) (lf 8855355989767643299894) (lf 16711590041) (lf 16711590041)) (node (lf 1728667) (lf 8781695110963702595632) (lf 1728667) (lf 1728667)) (lf 3326245)) (node (node (lf 7969714099905612644488) (lf 1008911879848591384) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503843527) (lf 720652915320127496) (lf 15503843527) (lf 15503843527)) (lf 1892455) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 116559776604244) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766217) (lf 1116991674909655080) (lf 11342766217) (lf 11342766217)) (node (lf 44535523155985) (lf 104463134605326) (lf 44535523155985) (lf 44535523155985)) (lf 62129722695761)) (node (node (lf 5301739535) (lf 954876383787122766) (lf 5301739535) (lf 5301739535)) (node (lf 132503030800529) (lf 1080987067414872160) (lf 132503030800529) (lf 132503030800529)) (node (lf 680007) (lf 6494001601647080685604) (lf 680007) (lf 680007)) (lf 1007731)) (node (node (lf 5704458261) (lf 9150593946049359642640) (lf 5704458261) (lf 5704458261)) (node (lf 1007659) (lf 1008918479602712652) (lf 1007659) (lf 1007659)) (node (lf 794719) (lf 127557308317776) (lf 794719) (lf 794719)) (lf 3408201)) (node (node (lf 105014166282383) (lf 7527028273677414498334) (lf 105014166282383) (lf 105014166282383)) (node (lf 114912455598217) (lf 8781388844198808289288) (lf 114912455598217) (lf 114912455598217)) (lf 66528037642341) (lf 105564056190992))) (node (node (node (lf 110512261111943) (lf 116560313475156) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053936882281627786) (lf 7822338313941447966760) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62128917192721) (lf 8560081965106489327636) (lf 62128917192721) (lf 62128917192721)) (lf 1085498367919587504)) (node (node (lf 927828394321764490) (lf 8264825971336519286800) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12148056213) (lf 131954281709680) (lf 12148056213) (lf 12148056213)) (node (lf 1108004269683425430) (lf 93469628776486) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3293443)) (node (node (lf 2080579607) (lf 8855193843688383250456) (lf 2080579607) (lf 2080579607)) (node (lf 106115624206496) (lf 8855365006862502707272) (lf 106115624206496) (lf 106115624206496)) (lf 106994141370981130044981282) (lf 3424597)) (node (node (lf 123708011454609) (lf 819754098831573022) (lf 123708011454609) (lf 123708011454609)) (node (lf 13893214411) (lf 127552476479496) (lf 13893214411) (lf 13893214411)) (lf 136905372803241) (lf 878301993096364056))))))
set_option maxRecDepth 524288 in
private def p29424 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c7334df182be2a4c55c86a31be13a3e11883129d1b122c6cc47458f6a1d12521c515148536862a880bb0e3e36840e44e8b9cfe1b420b7c68f0dd1059e0b78167003d3a262ad86ec9d0f02ec0e44e858d1e1b9a523c169003d290e0d48ded0da12436523890d0642290a72dce5b0d99134e25d86ad09a53a0e29185789cff369c3e14e75810201dc00f4e71896a0e2c2634e698fa61d223c2c7d30f0a13a271dc6c10d8a1672527c51d09a529363748a4b8d1e1b424eac7c713a929262508a458a3e15d24eac7950ad51dd63da877492e318d424f8432921b29147348a47121a275473a8a4d03fa25c471d8a4f0a2a06242b18e7f1ce1243671d8a4f0d6e07cc0fb81ef121a29344b8855f0a1a152c2b581810f321e54723879b0f8e055c0af87cb0e3e292c36881ad09761a3c0358a490a323942740c06b035939fe0af8a43149639f63568e798ab61ba2734ca451cd227542b181891cf2140473e8a4d0a46145c4b88a4b02be39c60d48e710e3539f62808e738ac639ca73dc15f035139e673a8df9149939de06780bb183939d62b18e3b149e1434739c54b0ad61e44738c7d30e6239be1b58d709cdb14342a5856a9cd7129c2bd4e69948e0dc452283651989399e0b684d29ccb1444731c5e10da9159e28584790acd39860798d9a97a701ac5e94e5f9ace007a72ec49308a5396e27183d69cb3155424d85749caf18ac3724e558b62089a729c50b08f615a26f8c4bb1be139462ad84d29c23152c7084e4f82c6007a11ec4bb04793936708817f0f3a073c39dc7530e75392e2aa849d0aed39263e3874a9c8f152c2878e11035239163ca86bd8f8e1c7a35cc6bd0d721672721c4e90e361f4c3c24e418ca2113271fc3710de538662af85690f221f4c0bf83691c31386e70d87308d1b12fc3464e3b9c76291a71ec5ab0c1138ee19c8a429c7303cc2274e37897615642694e358976134a719c395099d38c6059813c9c5f12ec2674e2d8f361e62715c15105e9362e6c581a881330ef427f4097812e000c04c4e298aae1ba26fec5f51bf937562e385ab1ba9389e2b180db03a53896321866c9c4701ac1e9469f8d761a5c34f8e1e9c43158c1b481ce9c3f1bc470ec6490c9a167270dc7d30f21386639881ce9c2f070c07581e29c0b142425a8e048e9f1d4c3a74e15820e0722709c55d0c6a1baa708c50f0ad5383e1dc83f09c1b02ec0358bbe9c170f643bec77d1c131f443af4e07896a140c2658da91ae5381626581a91c071df43e8871c9c0314846fc4dff8b8e1bc26fec6bb0bd6167432486f09bf71a5c34f859c8e731e6c39c47298fa21ca26fcc5570af137de3cc879b0f9537d635d86f29be71cc43e987269be3156c28d84d29bdf0eb41e94de18386079210cc02d043117562ac839509a1174e2ea85d309fd374e36386f28f7b3784344801d0b390c6e10885d51ba5016610887bd063613fc2ea80588f7b084411d834b0d7a1ef26f6c7cb0e471e6c3914deb8b56181a13fc61b01460a2c13f4de9815a150a069c2e1019f033c00280d29bcf186c13d4de589de1bc211ec55309a5016602c823c9bc7000c07c4de1842a0bf434482f89bbf0eec1f84ddd84ba08fa6ecc65b1bb1376e1de801e9bb3184c3134dd78a3213fa6eac6710c11374e02c823e8f7b175427f44cd807e1332381c7030f7937462ae86e88df71bec00046fd8dfa00021d4c38308560ea2392c51909a51c1e38387249b9f184c2e087a78c4e15fc3d387cd0f3d37360d082009b970e0c1d44dc98b8e18223d6c7030f59371e10780410b7a08aa3d1c57f0e061e8a6e2c38500aa112c2e783c28c3318642a14dc3870601042de83a4886f0e0c02085bd074d10c621b853908611efe10780410b7a08a239ec7bf0e792e162d2802b04352dfe2a985170aed2de638789578fa61cc24a7c5b50dc9040627487350f8e1e1a07fc0ff001a04024a5c94b170a253c237845912ad252e5bc894f129a11744a54b7996f22dec22f8b7e96f311dc2358b78970b11f423884651709370649989a700d62c324a7c94f12a6118c4a44dbf949e17945654a2b815e150a211c617070e108c2ce8655081128a6054861b0501183e30789dd1456178c5144dbd8f9236ee3da876293d3147c251857693cf280c50785e11419183e30789e90bc2279a307c5e50bce2902306c60f0b0218326dcc2c9157936de25d851709fd2f76126824517b936d629085789b67120c6d8c3ff089d0f86051828301950f6e1f083db09fd36be6c381eb1b5b070c00f43f387760ef412043ed87e613b41f644cd870613342dc83a89b5718742a14da98f26369e3e8877c8163070c0584da58a9e13246d1c1c90eff1dfc6d0c7c70e55367e2a581c90ad2303e39487d10f251dde1fb841884cb303c1328c108e0b1c143bb4d9d8a3e12246cb85390ae9366e1dc83ff0902113a6ccc3b908a5365e1dc8d958912113a6c9c4951b2315542ba4d8f8c3e0a026c6c1ad1b171cc43e9871a9b131b242ce4d87832a07040f54d858b5a18126c1c62d1b0318ec2ce4d7f8c5e18f42ce4d7d811e0fba6bdc891111e16726bcc6ad0d5221bc435859c9aef14543684d75837e02241a54d738abe140c2a3856a9ae306240e74d6f8a9211d420c4d6d8abe11fc287856e9ad715242af84751ad3143c2b34d67814202942a14d6582a20be26b1c20d0431) (ReplayFast.packedGroup 6 0x2f162ab8a48959f1bc433986ea8e3f116456747118d3a1aac70e42eb9bee1b52062c90d018a1c4455d85570a4215d438f8abd178a364c2518ab5019e246c1758be8978b1c7c3888abb018a14842ab86bb0de23abc37286dd0b56372238fc0c50e222aec29085570aea38e44c3890d1492129c24d8ab31236025c55a80cf00de02ec5e24711921a031471c8711157a261c6818ab31ca6143c2a5855f03023a4438d871f0fa61f1c39887951ae235a44f7847308ce11fc55a8ab71cc2246a681c50f0a96157c03784790bca35a43ca87c70ec21c7c1eb84e51d211c464c38df50a1e340c38883749ca72a8c681c32715252ede5db8d03063613fa727cecb0db938e6062833f15251e66762891a8ec702ec60b40c5921a2afc062879915761d8c4f78c2b9df60d42429c1f51cd51e664c385150f322af43888e9313dd1e662af85150bc638443cc87950f361f1c3e5871f0daa139c74847118a96157c77d8aa303023a4438f87c70f2a15a47098ab508ea116c48d8ef1156d031606289ef157e243471c8abb0aae3aac29185790aea07ec22b891b1d6a2af41658c2b156e03747278ab31b262ad42a88ea10e221f443b488529c9f01b47704c2b921a246c55e82cb05d61224241860d156a033c05d8c2a9c7327bc2b1854b0a1a38e455e85e30ad61e443cc87d30f361cc43e587b7099e2a8c36386f30de20d8c32181d101aa0b1c769866c9c7314344f785631b9e2adc71c87310fa61e442b4845b1de938e62b18e6f15461b1c379836301d207426e7c65110af1bc437a86c706e903160628ea915751d261dc848d1c71133e35b86d4818b2afc286854b0abe243477d8aa30d6e03142f184cf0da90b8e0798ab6818b2afc77d8aa30d6e2434286854b0abe2af4062891b0e92215c55982e3156e11a42b487930fa21da477a885381760fdc20e86230dd50b8e48d8efb1546214c48686510916366437a80f705c6077c11c8a47858a08c464b48578a1a157c42988570bce394c3cc87950f361f1c3e587610da63a7c3478ab71cae1b9432886310edf38ec378474992362af435b850d0a96157c42888550a7215742ad8ab5019e2ae405d8475096a367c2b487910f261e643ca87d30fa21e6c3e387490ede1e2c3b487cb0ec2291c5598e4f09162adc1fb8777083a14d41c684c50dbe0d641ae86d3061e373c272843c9c9f305c0dd8ebf156e1ddc1c484c507da34562ec86d2948f179c036838b07b1031677d818f03da393c0628527011606fc1a583030dd103167788ab71c9e07b455f8efb15461adc486850d0abe063c42988571566179c06283ad1a2a127c55a83f71dee1f4c3b7843f087a035432181e30de207040e184ef09f21b1411d8e75037e016c523834a9def1f040b786d29ccf14747334d159de22adc55f8efb15461adc77b8d149df70dcc6e94d159de22adc55983ad157e24342f38d150c8610f43b787d30f821d743b386d307ae1a3c02e86e50c4618d433a8ab5028e3be6059841c9def0fdc77ace131569345655f890d1566179c42986f10d8e1b14551823b046234541a5860b1de718c435586e49de3194407986f109f23972727c1ed031e2afc4298857121a14ec2ae855b03ca078c55a8ab906e6035407780f301d62adc4ea8ab30a4e022c0df834b02d2393a4eac3f708b614342af85e707160eb41e8843f1d661d72062c45710a6215c2368461156a2adc31a80f307fe078c22784330382070c1e080c5003d132625a84c8899f27543e24399899e38cc1cc86409ddf15e42ba84a704013bb62a78eeb82be3812774c4e70da93b9e3218d988e971cd43e3874b1d1d3b9630b8e3a98ff31fc0e38c2a9dc33a7c08e87610f8e1c4a564c5e30bce2b22761c38b1ab11d8e4c3817f0ac6072c28a8ec30e361c843e987b50e621d8c0e78363130e145475585571dc23b8e27786f29dc3261c2bc85750402115c251849115662adc0378edf875a0f5a76eceb30e1d2fa61658be89db715447434eb588ae158c524848f09363b6c5598ab7156a1d7406e83ad07ee1f4c75a4edb9492123c5598e9f156d3b660fd89e89ca3146c7284ed787160f4276ac6a11cf135c62b18d7106c637d2769c47308f2119c55a8ab31b362ada768c53b0dd91bfe000878f0dfd39362a585631c99399e3568e669d9f05fc0d44a4f8976156c5274ecd81660502765c6710dcd3b2603481ac9d8f246405d8aa69d8b2ad406780bb08ea305a73bce7715693b0e0bf8e909d8306fc0c9834a9d2714342b1817f1d2539be2b18e6e9d7f0ee47204ebd8a4e022c0a38145013e034401d803707d63aee27d81be9d730f5c75bcdbb0e412fa605d8c2c8e2f1d4c38b4bdf97fa2f7c1248be89d6b1dbc21f4eb38fa61dba758c6a30dd106be034806d131106960d784dd03493abe3518a929d5b07d448d4eab8aae178c2f38abd14922aca754c5571d4f07c47414dfd8dba1a346fe4e5189763942752c4690a96157c1fb8ea10e1e1c543e987b50ede1e5c21f84d90ad13a8e26e84db062538ce25d8e329d4302ec22f811a8bab12ec2ea4e9f8bce144403683ad08ca0f5a74ec03b01951ece3da87b29d37157431a86e49d3306047234e978bc61b5274ac399099d3a4e748871f0f8e1e547084e91835206b40ab815f00de2a4c55c8ab30e4b12ec2ad86ad0e4939463508e509cf7142473d4e678976)) (q (ReplayFast.packedGroup 6 0x1ab40be84d70a320e2455983d307b20eb42f08ab709262af2010c021059a261c3858abf0a2a1c0c0fa84a3094e12444f78ab3157a2adc0bf85e1075a1e6e75c81ac8e0703144c38abb0a961c0a1aec6230dcd01161ae853480430b344c3870b157e1454010857103ea127425184910ae627bc55a8ab3156e05fc1fb83ad008a2ae40be81a90e36255c75981cf087a068e1b186430de905f60ab8e35016f1ab454940458aa2057c70c4021859a261c3858abf0a2a03141218abb1dfa1e4c3ca8da700c6068c022817d0f8e2a4c0108ab3016e39f455c46ff8d5a1ba205bc54b0a2a13241e78f4480430084082885510a20f1424c8073156a1c2405b86fa80c73bf43ca86bd0ea61e4c3a887911d66152c28a885510a239ec0d48ab902ae05740ac8f510ab62a4c55e86ad094a124c24f84d715662adc55a838900c60eb43bb83f7016e0f4420b843d0dfe1eac3cd475b8dfe1d6a269c51709a50b367a182cd0e162afc0fa89ef130e05fc28a8bb5976a06b27a1cabb130e152c16680c50e071c0c6b442cd859a3cfe0fa89ef1e7e261c0bf8bb51cf53b362ab8a44976b1c6c3a3c9571c410b360628987059a1c0e0c08aa3096f0c8c54942cd818a3d0c16f86591e9e2ae44c38abb1dfa1e5435e87690f22152c2af805d0e162afc28a8105048606a40ab8ecd15262acc7a386b70a2a35dc36a85a107961e1425b8bb50d2a0b3438187469e873d3c55c8987157601743858abf157a3bf43ca86bd0ed21e4c3a887911d66152c28a8f510352139427386d10daa1a3c2ec85e11e862acc1c485191c663c4455a8ab707ee105c7a9c65b08793d462ad851502ae3cc45498ab30d5a146471a4f4f930e2aec7a5cefd0f2a1af47a54f4d8c020fb27a5ca93130e031473d8f4983023d1e1918aa29e8b1af43b485151dd239ea7a1c5d90bc20fb45594f419c06069a79fcf3d15713cd679a86cc9e7b154c28b85749d9b0b7c3c987510f223acc28c86011e2217541f883ed156e2ad41d5838907ee10fc20c80d51d993cee2f083d89e671a3c6bb4f318ed23cc479983891e731a3c26b4f379bee0e4279ac4e307a13cce2f086d69e631d4c3b485e11e5f0f44796c4e30da93cae28a83909e5319443784f279e0e1bc2792cab707ee3c8e322843c9e430fdc21e4efd8a963c72778c9870a1e152c78e87951d7f1af4736c0c5130e0cc477e4d798a36055c6bc8e349c8f069c70184c89c330e2c26487830e0e39ea703c1811cf5379e0bf8e209bbb153c78e87951bb31af473d4dcf8c060fb2385c0c5067a2a4a37ec6fd0e1536961dc83e89b3f39147084d798d4e2a4a5eec031006a13425c2c39d1c5d1f4e322866a832f065c00f47d1882e10f47598766839b15840e6439989760e623e7cef11b9d108e2af8e46814b029421147cd896a36923e3c55f1b3d1f1634d8d788f7b143c70c47b58a8e381a3d2c2150f791e862458ebe843316a410c479f8abe39b23cdc59f1bb11e3e1098de68f1b08446ee478b84962f722b7c20d170907462b181d08723157c2b7438187020e421c7c381071d0e4e1c08392842f083410b421b841a086a21fc561087d132e25a84ca898f12d4263456d8abe15b23c4c5630399074e2b181d288871584221443d8ac210f2220c56108811c663cd87188dfb1f3c37e476d8f6a1db238ac7b50e2913a63e384e882971f1c0a547698f8e1f123acc7d10eb11d463e887688a6b1f4c29a47418fa61d02380c7510e011e1e3a887a48eaf1d443ab470d8f1e1c322bfc7cd0afd0ede3e683b68df71f3437d457f8f3e15fa3adc7a10afd14d63c585348eb31e3429a44e98f0e13a238cc78909d10ede3ac83b68e031d6c1db414b8e32052a000c7010001159e2af85669e3f06240e7c563039d3c7628785698abe15a2719c5190ab238ca6bbc6b71aed3a562ad8e9497d3149c5f44f1b83fe39aa715c2151c5528a61098a2887e708441f94d8f8426363a116c20f045908ae107822a87430e0c1d043a787060e9a0aac4c102a9089e10782268453083c1144225841e089211fc211047d0906108824084f3084c13c423b842208ea11cc2110471135e25d84d689a312ec26844d589761352204c38708110e8e1c183a2874b0e0c1d243c3870a0f0a140c213050109ee109827a84fb084c13e42fb842a0bea17cc21505f10bd610a82f485ef085417b4d65842a359277fc51f1dfd3c661b78dd29e2f1b04346427f842609fa6c9c51f1b253c560c681be9dfb3bf40d44f13877613fa788c3b9091a0fc2171c46705c63b4a787c3f7082d3c360c08d698a1e157c0d68e451ad13c2e2fe86dc9e1306041894e9589761aa474a4dff8d8a37fa783c6a90d363872782cefb15453c0e3158e3a9e030ee427f4eff8aaa12542bb4e998abe3a6277ec18115453bde165866c9deb02cc2174ead8ebe1c740d384e502fe0f5c4f7847d1d5938261d6877707a638243b44ee18c861992765c77d07a138462af8e109cff39fc36940eb81d603bc00f4d038a2a01bc2f38d029d8b029c0e24eb587da0fac2d685cb0c0d3aae3e087318fa61cc4737456b8abe15aa749c6b70da13a4628a806f0bce06b46f686d49caf1554241842c9cab158c0bf81ce9ca711e43364e39841e39526e4c15703491d860ab8e348ea71f1c3b0472f8ea61cba429c55710a5340e77481ac97d3063c0f6808b037d) (ReplayFast.packedGroup 6 0x261c010891b15762af423f8efd0f2a1af47038aa30f22255c0ce84f309e22f044f7817f1cd913ce4c3802112362aec55e847f1dfa1e5435e815f0a1e067427981a71e7e05ec0bf8aa313de2f061b981e489e72aec55e870b157e261c287815f0a96008448d847f1dfa1e4c6d384c907121e5c3d987950ed21e44759819d00ba3e2c4f784f30f3212bc1dc8c4507de2a8c2ec84ce89e7157427983ef07d62f042408ab69f173bf43c889570a1e05fc3c481070f8d3dfe010891b018a115c23d847508d22acc55a8ab70c023dc61ca8da49edf06744c3850f0a2a2aec7008abe9edb0e2420c4e0b8716153470584c89d173a2c2654f39956601ac79c4f558ea61af47b64f4180760e92792c17f01ba069c35e8f749d7f139c6b44eaf89fa07922b9cf4109950b9e3a983d2833b008448d8987033a115c1738ebf156601ac289820b0ae215cc24d848f156a2adc05d85511c120e241c58eaf15713c16289868f09ae0e247b783d29d7f0b9c0ce80210942082a756c03501251d9636383730df11d7606f811885cf067422b80211236261c55e8f710ae215cc1738ab50eba2afc28a87651572154405d817d03921cb4394876d1d7e2adc2448ab300d617847564ebf8eee0e24757c0b71c5d39b606d87889b4705fc28a83f701ba1e2439a87370ed21af43ba81a9087e055c2718a4b1c691d964c38f7102be008448d82e7156a02ec0ce875d157e153428a85710dd21a3c6d184ca8ebb0b9c55a819d1ee215cc2b88abd08ae008448d898701761d7455c817d1f0e1c743b88e6d09b2144c55984891e491d76010891b05ce2ad405d8551130e057c3ae872b03911d764c385091d7d0b9e0ce8f71157a115c010891b130e12542418ab3156e01ac28983ad05ce2afc2f083d70eba1d944ab87071ec627bc79f8f0485cf06747b885730ae20b9c55c86a11c5e109437342e7930e3dc47aa819d092a2acc2418ab7075a15842898021123601ac25a82e70d621afc55181811efd0b9e7b889871eaa067424a8ab309062adc1d685130042246c035857308ae39b475787210dba36ec1734f6382fe073606e81cc9d9b144c1c5815f0f993a7637986f106c6190c0e9844101331dd439b405180a20262622cf6306e61b1c22386f89783008448d85d90c8a0b2433642e78bb20f5a0cec0211236261c7b882e7178a3cf455c819d156a033c0af80bb178106760108f7105ce3a742ab857509da3cf44c3891b178a2acc035863517f6067401a802f0861067655c898702be008448d8093001e012c0b98db3033a311274ec5570aea13b45e28ab3123611c42328ab5156e18d41ff8db3086610b404f8e9c85cf008455e891b1d9a0b9a7c4c5570ae93e1e2a8872903913b367668f709f0b10b42188403006e032a7c1cd83080210b2179c6c305e61a32173cab308fa0b9a7c0c39b07d52f0655c8ab50042246c4c38ab300d611c41c58bc1181630e401883a29eff390c0d34ded9e7e37b42674f7d8062024a7bdc01502e13de6017842e8efb1df42634f779d66110a7bac73503993dce79f8ded1aed3dc6010820a9edf13940d64f398bc23ce27b6c51b1ca21a840ab8e2f034e0e247b3c4e507a53ce61ec83d70712139427181a70d9a055c79c4f658a1e17841ec83d709ca138c0d384c50d993d8e0cd837303d51d8634787609b5736ac22484089e470ee42274c6181be3182279c3ab09e60ee42a18ab707ea3c8a7afc403085d3cfe0c081ac9cb70eb421f4db98bc2396a173c91b05ce36e469e42e3859204720cec0df156d0086010845705c63cfc75c4197833a065a79fc02108ae3cfc17144b78a4215d2171c02108ae031455d82e305be3d7c55a846d08b62acc55b808d0c023c441f685191ec6051c0a2803b01e2372c2c085bd04e612dc1204f6380422aec7af8ab508da2acc22b80c5011a0b8c30083ed08b62adc16f82050e9203cc2038141007603427afc0c505c60b7c55d802108ae261c7b18ab308c22adc1ff8f671ebe18d42ae843302423d927b5c17f0f113d7e2a5850f028a035407989ef02fe3d7a7b4c9570f2215aa7b3c02115763d8c5598461156e0ffc1718457040a03cc7b2c65108a13d8e06282e31576008422b8987011a18041f68389072a2ae42a3850f1ae61e4c6d38ed382be13226d4cda9098d0b8e4c38abb0a1e008455e8ed305c603544f7817f1ec3152c7afc56b1ebb1e447adc9570f113d660e48df39be61e227abc08d0a4a180c7884f5582be2ae42ac8d789e9f369c3c9856a9e930e2c264841710a31db43c044d3845e09ca166c4c91b4e018e3c985688043214403184a7157a128c55982cd157e17842488ab7075a261c289849d156a00842698ecb15723cae28b8df89d9715341c58ecb099137c621e86650e0b1c143db44d382ae155c0af8ab909a62a4a166c06300423802031c021130e2aec6f88f2b0f223acc031817b09ca06040bf8aa313de0dcc36381e901aa03cc55b8f4f0df1018e0318987157637c479587950d7a143c0d44063818a261c5498f49130e37c455d885115263cac3ca875300c60b32778c195003d37c655d8abf1be23bc27a8c1e30a8211527a7c643088537c655f81571be2261a7a1c5b907493ae62ab857a9c331914221485587ee10fa428c02119a11eae2b48da9099505560ca81548e07174412042cd8a2a055c0af8ab90ab6))) (q (q (ReplayFast.packedGroup 6 0x216a3ebc3790fae1f647d38e050de61a3c78186e693db057c2a78203020a3e9c7ed89ed1c0e381438e86bd0d1e369c3ca8e9b099215a44f9838b08b61ba44f889f50a721e8242dc63510b6217478186f295a33f0c0104aaf82be153c56f8f19155e06047038e050e3a1af434787291b4e1e5426485690dd2157456884110391310629285fd07d1068e0108d710346263c6208fe09be707dc7e389f69883155c0fb89f71f862b74737873515971da479986e8954b001404941a3804235c478c81a28e5f05fc284815f0a9e15cc265877b0f06255c3978e150f110d76347835c834707dc48c8963130a07fc7e189950a0e260c35b88f30aae1ba4375868f0d56188c552898908fa178436687c10f92255c3d98f1f03461992552c8f30cb2147c6c985751316033c32084890176185c4c68645188124662ab81f7123227b47e18f2513f924660af85570a9e07fc565891902fe14240af85570a9e3c946f98aa500d605bc2b94df382fe147c2ba8ec7091207246f98aa89e4b14240af854f1e49246628489191e4b1adc0b78e8a959705fc284815f0aae153c7928fc315623d64565806b1f8a069a7acc51f1b2615d4569848901763d6456b4df381ba37ca792c1ff1f862482763cec70aaa364c2ba8aa5090601ac7928aa89ae300846b88fb91fc33c645554fb99f4a2b642a58fc315ba15ac3ca87690d6e3ee454d4d7180423c646b88fa500423f847f58991132a26146b986b70f2a1da47dc89829fd700847f58aad15c2381c3918a9d0f96133c2f1833512193fae6b9854f02be1e4c6d384cb0d1e1e5435e81f303521ba40c08fa70aba11fc76387c69fc3080c7f0899113f22ab47e28e069fc335cc3c889571fc2258c73789849f730cd47dc4fe1820a3f840104fe98b561b9a6b8c0211f4a0cb47f28d709fcf35cc3ca86bd1c0d3f961b88df49ae3080c6b8899113f22ab40af817f1fc7362c7374d71820a35c44b18fe182be3e9c2114d719ae61e447ed89571ae22612333c2bb0ccd1e8e0d687a300be00027efc98f15b23f761b48e4c9fb705fc7ecc15f08453f5e73789570f2238427eac71b12ae389a7e9c09908853f461c385429f9f03a43c44fcd9f7615aa7e5c5470ad13f2670d8d729f8f3cfc7e2c7310e353f0e1bc8df49f83151c7dfcabd1cdd3ef603585e11bd9389e1b58e269f770d9c3c889571e3d3ee674b890c9f6f0da40e84fb5807208b22fdc5f30bf616727d9c5b30d5d3ec62d98faf8c2e16727d6c5e30dad3eae06e8118862308bc1884fa992ae379a7d3c18102fe24640f989ec9f4b3e944c7850f15b13e96284850313213c360348f0c8eaf1d5c39f4fa38caa194c2ce4fa19c6a38bc372816b1f3f16d41d24f918de21bcc32183631f22110a7cecf930ee53e6e1e88dbd0d993e661e184fe9eb303747ac4851898e214420f4f978a9a1ddc42884c69f2b39fc2634f938ed21b527c8c7790e7607427c7c7190f95246e48d87889f1b1e2439b86450eea110a32ecea10cba10727c5c0db03a13e1e2dc83a09f0b100c21a4c0f981e15aa7bfc0dd18993dbe04f80ca9ecb0ee42264f558a6610727a7c7690ea63cd2781c6311e053d2e1fb85349e8f13bc27e81be9e7318d424f8686874700ec1d14ef581ba074273bc3ad1e4138962a3850308da0e2c1664e199e9e132a6bcc3a70b6a10ca64ec5e7099d311606f843e97830fec1fc875a957f369c0e384ca957b386c2b44abb8d761bc255cc0d5021a389422a4ab7875a386255ac0bb08ea1f1a559c5bd1b952a4e6668c9d049232424c3c7750f2d246e272843e818b116c79040218042031419d8a9289e70ee4257419d86c61bca05bc6170c8100864c380211236067405b84f31ede155c5e28ab30af215ec035851708ae126c2478ab9156a2adc2a780bb071638224f7c51f094215f2279c0b7033a008448d8abd09e611f423b8ab31dfe2ad2279c9ef09e52a8e1c4868f1c5d27be0ce8f2b016d13ce55e8ab909e62acc7b7898702be008448d806b033a02dc7008abf0bc2382c55a854f0aae27bc0d3871d0e421ca46d38dbb09920f5c1c483ad156e072424183ff1de927be4c38021123601ac0ce80b71c022afc7b785e11bda2a8c0bf8efb13dd13ce0ce80b702fb147c6fc40b78042246c55d84f3157202dc0be847b1efe1464559417d9576261c010891b1dfa1e5435e817d178205f44c3802112362aec77e879309e62ae405b8c450f322ad2622c5190ab618d424b85d5072a3e120bec9870042246c55d8efd0f2a1af42798ab90ab6143c062817d15261464559806b1e7e3d1a05bc4f31572261c55d850f0042246c55e847f1dfa1e543b487530d7a156c6228abf1e72008448d819d1cee13cc55c80b71c6531162798ab90ab6261c010891b15762af423f8efd0f2a1e4c28786a11af21e6455a8e33156601ac7aa479981763e1a279cabb033a008448d84f3188a115c23d84690f322acc55b86350aba366c1ff8433085a027c1cb80ca988b3d2c4c34bc195661c2e03581a489e7261c0af8abb0a96143c010891b157a11fc77e87930f2a1e5c6d387690ea61af43d984cb09921a3c1c484f30a7615043e380b301762ad4376842f0c461c2c5e080211236120455b8645059219aa385c70b157d13ce4c3802112362aec55e847f1dfa1e5435e87530ed21c2c55f84f317832acc0358f6489e7) (ReplayFast.packedGroup 6 0x13a438483c900e5406e0e38c029c0b381419a832915de07cc505836b0682268c1a18b270a2a1adc78f87350ed20b6c54e821f09a640662ec86d49c0b020c16d83350682268c1948aef06862c9c80c8e0499430a9c6504e05800a000c0c086b70a2a04f40a380d51c0a282c081836b091a124c0e98b09164a1cd42f08f929f3b115c588849f09322c9458486450bc20eb47ce8442a033030c54e5017806e00ec268501588ae110421f8645075a2c942528b0881d740340754dad9e063c9a075c0eb03cf40340f481e7033236b27ddc08300f2007a116c03904593c9604f80fc9d0f11ec7924c818a1e15aa3c3c08d028917a66b185e90f0e1cfa398c56708e611fc233899b133a320447a42dd85ba0d0419a83290e62268c4d089971d0e25947dd8d729d0f0cd41a183410e62269c16e89a313423b3419a83430682269c19489970d6e1fec3fc8e3f0d8a1b046b987950ed21b4434786e71afe260a640ce61133d018e1c585470eee1d44031487f8152363a398c33510fe0b7458f815f0a9e0ca45778c811622381c38d871d0e521cc450590151d0e24ba80ac1f31fbf0b6c7024fc989e213ec1f74e0586e20dfa640c33510fe0b7458f815f0a9e0ca457781811c0a1b9c31f8a9c90ff0d0c19a832910fe2bcc0c08fd916452bb67e48f1e90ff21fc3478335065232047a28aec9fb71e5477e4f459aee2c1e6fb8e1090ff0cd41948c8115da060435b850f1e8a38443ca87690d7a06b402e86d50bb221fc44083711c7e1b9c37a84ef09f23c0c30b8b211c76398c2da83ef160d3d1619a8c8114120cd464083291fae2bb2640c50f1fbe0cd419485471c321a3c7f3815f1fb627fc70887930f2a369c35e8f45099206942ec83cf0712017457383ed18e20df40f98c810dce248c0899007181a10a45745013878203c42275011940a116c50344d383021af472481ad062601742694e1982be151c2878e18a01f164c3574fc5811a3f12806c1c1032a0792805c4a5028d05560e081549b03185c6c050098aba18fc37550078a062ad2802c447095d400e22d900187ee11027ffc29305363ff605182809ff70b2469d4ff981b60b2408d4ff1830205fc4ff42dd866a0d0c16e83791f67155c7a94aaf83022aba7a9c6f30d821ba47d986ea9de306647784f4988de0fdc7a98f4885bb0cd41a182dd16460cd41a083431fbe0b747f889a6962f155458b4fe182be14246c54fa7892215ea7c7c189075a0dac7f0475d8eba15e478dc4ef1c7d3abe7c786d48ebb14ec1b88eaf1c7d0b763ae8fdf1fe20b724c7c6371d090b763ae8fa705ba0d0419a855713de266c4c7899d0716153c283857b1e36290c22b88f5133e02ec1d6877707ee38243b38eb3087e043465a498f8aaa263a7fbc51f1feb128c2be4fa78aae15ec6fc84ef131a1d747ef834306820cd47f889a51336178437886f306ee1ba47d386eb0c2e16cc7f986af11ea163424886569fe70b246584e7f8a0e39fc2654e058d1e38127f8c15f18e13bae2f08cd69803153c0c08eea8ebb0cd41a089a106522bb43ae8c010a2a1adc7c94fef8c6e1b9a600c75d066a3004590833515363fb62ab8ee18c6e1baa600c7b10aae37e42bd84ef0dd6115c37886231dc12c5e24e857a8ebb0cd41a089a118021c4c3ae817d160d1d762f08b211d72115c24784a709362c5c4968b0f00d602ec3ae4c01866a0d044d0832915da1af42ab8c009fd714547f54c018a2a30044c6892d160e3fae0358f3e9fd30e2c6654fe181d23f4e7e981d290a315341c588509fbf0d0419a81749b1706246c58f1e94530a44514829a9f8f3acc2204fc58c0212941f64c019e3627a46004fb98c6e0a6a7d3cc3b0c0a16343574fa586ce32da766c50d1d993e5e31b82929eb305fc6c58e549e6700fc6e54f2580d635a2766c5070a2a272a763c54d099517262e585c909fd385626983129be7151c26549cf939e143c5c74d718b761aba61dc5ad1fd108b62db828f045930e60bf818106e227fa600cb210bc22c1a56fc38b09912b6e3688ad19bee15a2557c17f142d290e247857a93db0b3c14d49918302290a4c7c49b0af5263628f8578931730045e38113189121861dc848b07e1217e23f856c86f714343e341a38042068c1bd898f15b6217c4308aab12333c64010486183fe247c5e28ac500d6144c6f9485f95b63f7c4fb8a9b10be21841b886f30dea1b047818e1d11e71aac37347d788b61ef21bdc1a300420dec0ff87d71326155c5e2891913062f144c485050aae23cc7798e131316033c1d080bb071611c47cb8c39091e263248cc98911e61a3c4c18ef30dce18d44c580cf0742216e05d838b18751fde0c48e268faf00843eb837a8feb02ec76647d79e3224621bdc1a300421f5c4c98fa513220dec4c2832113050dee3fa87f71c26262c42d86c11e061b9c1bd8e1d0d56260a1bdc6f506e20dec4b1868308ae3f02431ce1b1f95216e37986f106e219444b1898d0312116c1fb80e91d3905e62ae8635085905d60bc800702e91f5e7d281a300422abc5688f1902be153c3eb886510c62ab457081810d6e381c702871b0d1e39a437386311e061bcc37883631c3a0c3c1768f168faf27b40f9815f0a9e0de43eb885b09ca060437a8e130c8619445538aa908ea037c7e589f5930e110a42dc15f0a9e39ec70286bd0d1e1e54373856908ea)) (q (ReplayFast.packedGroup 6 0x1adc71387350d7a079c39b87750e661ca439a856308ae3b6c4ce8d930906266c4cf8511071f03741d684e904bf14bc21f421f9e7a145c10f825f0546269447a8e59133a08d43fb42a3831214547f1425f941a24144b28e59030214545028da1035108d63cc8732843f265c57889ff124614547f8848f03522bac35e80dd1ee9079e28a81a883873cac16e41498a2a3ef205ac5151aee1d840d44087883235dc3b4876a80cb1adc4c840479c5e011c71a405f8d821b1402acd7f0dd5012617b868b0de5011e01f8170804b129430083f080030cd41a089a306522bbc0c08343164e1adc28a82dd004a24bc00080551612146402f82c9164a1804024871b035206b40ab805d008e218458c404781be0d8c6b180650e9a0c4c1548d370ef21cec02340658e72011a02fc00106ee2e9a02ac001066a0094497834113460ca4577818106862c9c28a806b1e7e1c6c024c957008f389c5d14001866a0094497834113460ca4577818106862c9c35b8515008e01545d48bab00022c240358f3f17a21c6c136825f04e21e146568c9b19820eb415482a7078e2c646618c4b088e32fa000c055008e0cd4012892f0682268c1948aef06862c9c35b85151112221416e80010092079c62581e90736021c7e48bd104de0434656404980aa0cd416e834113460ca45778343164e145435b8025008e00048068889110a01245e8826d04be021c03f8cad1936007c14e80a9194d01261e2804700aa2eac5d48335004a24bc1a089a306522bbc0c08343164e1adc28a824300ca01241898c9b0e9a0964130825d0e32323c6608cad0b8a168c16485e880930cd41a089a3004a24bc02f806500aa0b741948aef06862c9c28a86b7008e00048068519078a2eac5d48181110e130c11a8049081617541ca815702e232f40d48003000a0e3c38d80fd0eaa1e1421c83b6809308bc02e892f162202ec60a80cf013e0b3c0668cad00720b2408b82a904e62c9465f86771985000628c83c517562ea44978181110e220c50580db1c4e312c39a80ff0d7a39242748439035206b4189830f0092055c0a48065046a17543808001013602d407c8c150193000c0664055804a0d04101837d008e0cd4012892f06522bbc1a089a306862c9c16e84bb00aa000c0648b090a320e6c04381c305922a74592821f0c0209cc7e485d30481070e023837d1a7503260c086b700d63fac0e1871b0e422c947348715062603245f68031005e2ec463e40c9854e2a7410f81991622032431c829a833302ec238811880ab24bc4d18aef03022c9c35b844908ae01540cc8b0900d63fac38d87211cd21c5418981c3164a121458880bb023e0a9c08c41c3859217845f682711a710666497848b1ff62c9202ac457125e1adc4d18b1901be06640e180fd001e014c02a804b02e20a8c3a78b090a32125c30083ef162203341c485510176307c3bb8c2905521d9c7598d368e9f15840c086b70a2a0eb40358feb1726390a0e1c92f002a027c054817103860a8e2588c37095d070e0e180bb153a2c4431c8296838730a461382a3153a30d43398296833324bc06f89a3030222244428d8718ae05c41648c43164a071c60181c303d6066400f80a318aa0a8c14e8d3706261d3c3bc41c38386316e70980cc889324bc44488850892361c0b88c5f1632037c6b18c5a98bf361c5fa81eb1b5e15041e0844e97eb13ec0cc844f1793101c00f444983ae2f2422486f4979324bc58c8bc9002a027c0b88d63190a071c6184bc9963224bc4d180fd001e012c0b88bc91ac62fd40e38c3100d6317c0664d37888611041d683f71a6d358e22f84651a6f2c4462fcb09186f14642ea4bc9990a31f408b8bc8889312ec2248bb38ab6150a1e4c0bb186d011e19a832906ca2bba012c329066a2bbc44488851c0a2ecc012836b141607cc075402597660f2470282db066a0d044d1832915de06041a18b270d6e14544438889110a090c62f80eb195a2ea45d58a0b1a6e0c4c64d874d04b2098412f87390e32323c6608bd103a6011c01285a31ac617141e580e90e021cfa69bc2a9054e330c62581d3088e1cdc58c87751f3a0fdc80a4c5f830207cc099812b1416362c78f8bb10e6a392418982a720352ece19a834113460ca45778343164e1adc28a82dd06e2282c7378735149b1da42ad8a4c87930cd45d983c917470dc450543c997660d8c5d183c905b60d0c19a8b2706522bbc35b83411346145462f814504ce09c426987351ca9317e1b18aef03021adc28a80d503a61cd435e8e49035a0c4c02e82a9053a051c04f8cab1b1e336a5d9cba31c0a0ca419a8aef111222140758a0b06d60cd41a089a306522bbc1a18b270a2a1adc16d83c91746060478f87350d7a39240d6831300ba0aa414e8145028e330c653809f1b1d2e8e1e483350682268c1948aef03020d0c59386b70a2a0de40f98a0b06d6362c78f87351c920c4c15381c7186e048c62f43c985b60cd41a089a306862c9c28a832915de0f245d181f314160dac6c583791763071c6144ba3828e2e8c65743c986520cd4577836505b60cd41a089a306522bbc1a18b270d6e145412183c9174f0de465a4ba397462e9c0c086b70a2a0174138808d1e7e32c4584871b078e1e121e4c1050302221c4418bb11a6e32b45d981f3025a048c5058bed18ae03940708d8b1e3e05740ac87350df6) (ReplayFast.packedGroup 6 0x1a3c16e81810846055c0e184f11c6e017c2878e110f2a1af40d6808303cd0fee01d81a483cf3074067803b059e033465a809f021a31420e1c2dd010e000402f815d0a1e38443ca81810ed2133c2ec8f450d1e1adc211815701063c6c71b8e350a7607940f1836306ee134c02081c7183a069604f80cc82bb021c00082dd06860cd41948af30386069457481e7071205720f3c54b1c221e4c3ca81a515d21e640ab87690ab6170a0d2ce110f2a1af43a987690a96143c0d241c388ae11fc23a847b08d22bc45748ae703862baa02fc235010e000416e8343066a0ca41be837900be2bcc4ff81f31246079c22b847f08ea11ec2348af115d22b9c57586010d0a14641ca83e90896366a0f3ce110f2a1af43a987690a96143c1fd8ae9034b15643d185c302ae079c0d284e700d61b44573868f1c651e8e2878389072a2b9c03586159ece35a22e1c50f09a2135c28c868f15ce1b440358ebe87f738443ce87170f2a1da43c987290a96143c05d815d071207240ab83fb0d1e1b4435886f287f7135c26a853b09e214640f58ae701aa01ac0cc415d817638443ca86bd0ed21e4c3a8854b10da21a428787991ade107c0ac815d0c2a0fec3118e850dae1b442cf84e70b861acc3d148f5814603323a3c1810a32019405a8a050f2a35aa02fc37905ba0d0c19a87471122223c550855b00be1bca443c55b01691d1e0438001160e021c000850f0d6e1b443478e7905b91c66108820f04e5020e0438001046a0b741a183350652020c0f98a0f13fe3d143478e7881070b6c04380010a1e0b741a1833506521c640bd84e703023fc461c81e503d22bcc437886b0a7603cc07780eb1c221d3404187950ed21b4436a868f0bb209cc3a3803d09ad1c6638c86b106520cd41a182351c7e220e50786b713fd1c6604380010a1e08d42af82dd06860cd438c8fdf141e152c7a28e1108461a3c3c9879502ae1d443b486bd0daa3cfc2ec805d110614647888e3309aa281c8088a050712071c3bb488394061c061e587008ec300f402084d08e9f163c2ca86568e9b090436285d10df11d1e16d82dd0652020c020839f00760e6c1398147048212a432686f48e330b6c04380010a1e08d416e8343066a0ca4579886f10d627fc1b88e11084603ac3ca81570006020c3b486d10daa1a3c2ec874703ca14ec71a84d709de1c623a3c00309e213f426a8719808209cc38186f88e032eb427443b7872a3f1211ac235076d0f1e7838dad0d0508d604380010a920f1c11a850d1f990ede16e83c7046a021c0008341066a1c044ce8e13134a1adc2868e6f076e1cd44cd8769149638ca380c3c7046a0b7438087351cdd1c062ad8aca88931bac6d686e8878f08d40e5808700020b741a083350652265c7f8844915ce1c041e38ae88e03072c7f885490a1a1a2e2b587470f21171637986f50c9238ea224c2dd06520cd42248ae9010e00041a0899703963fc411a850d084638440ab87910f2a255c35e8789035a035402e806b12460b6c2e28141018e2a422e2c5590a1a115c24f8f3115e11126043800106820ca419a899703963fc411a850d0a9211b42b58d690f221e5403589570d7a248c0f382db089239343c4837f038e0aac297cd3d026630b2224c3631c990f1e28c85d502ae108a05ac7690d7a02d21dbc50d08f23cdc73140658a3238cc2ea868f02ae0192151c50d0e6a255c3b487910daa198c1c84235866a0d0c1a089a7046a39544ab879106860cd41a089a7010e38440004235866a0d0c194836b15e5087e297843c8387180428c8f70810f0b741a18341066a0ca42a98517038607dc0ff8f3d010e269c5798a0f155e24cc1518d930912087c58a8b1d07120374268878902ae08d2151c933141e269c5868dc10a263f540d6421f88ae364c2448b15163a02ec2a883f7083203747ad8766810f0b740e18f3d08ae07fc0fb85530a2e0d0419a8329043e055c2688e3507121a3c1db89ff120a25940c08515078e28341518a031b2612245028a07017615441fb8086878f115c5248e59091e280c50283c7140d0ede16e85530a2e087c0ab8e350d1e13441c481c31e7a07fc0fb8341066a0ca41db86b70b8a1a2c38087f70e661cd43a887690892266c28885e10da5112622b8d9309122674224899e8e03154c28b815709a20e240ff8e3503ee0edc3478d770aa6145c268838903fe07dc75583b68d171a3c47a8eab1aed1716194833506820b740e181f703fe154c28b821f02ae13441c483b71c6a16e479e84571cde1ccc3a885c51262292472c848f1252370c1d2892b0aa20fdc20b803b0c4627b448b45c58e6a1af4399875103121adc22b868b0b8a14441c78e81134a123c4cf438f8e6e1dd439a8563071d1a2e22b8d931492122458984491635171622b8b0b1cb2123c5818b05089302ec2a88776876f3cf422b85170aa6265c49185151fe20edc5788a491cb2123c5738ae915d60f1e03580bb0aa238221dbcf3d08ae145c2a982a315ce364c2448ae91b462baa151c5150bc201ac0d68eb707b1087e16e81c31e7a07fc0fb834306820cd4194821f0546265c4ff89231fe2079c38d871d12ae1ca43c48edb01ba2ba42418aea8547196479e845703fe07dc151890512ca060428a81e70e3a1c843948dbb1db628146c984831406279c503806b1dbd0a8e79e81ff076e0a8c47a43b78312)))) (q (q (q (ReplayFast.packedGroup 6 0xf84180828888930d541ad8d2c85130a8c1f086e705120a3c17f83550891112e262884488930d6c61381c718f50f862ad82a305da1bd437983e10c2e1b8c31e8235089611221f0c2ed05461e342ae85570de61b0427786f51bea1b9c35583e1001608d470e8fa30c3e0a4c14c82cf05aa00bc01d84af1d6a252c44243e18dea0f84149829b0c3e3ff2445c839114a1e8c45343e185461b9c35582ed0f1a1bd437982cf05ae0b541f082990c3e363c443c0191c750f8678c86f30d8a08ec6fa899105461b9c355855d0ab6372c2ab86c109f213bc37a83e1019a006404f8fa3095e0fa444347ab8a061eaa443c94b095e34c468b82b318c522161be835b19511e362ae855b002e002410782130f1a1b8c149829905aa03323c6c20f00360024224c307066e05ca151c6f30d821ac46fa8f19089215142ad85570aba0a8c2c480170012083c10986af0dce213431b878d059e223c44288330f46222a3c6c94f019a0a42151c4490aba155c2ad86f30d8213e427786f51bea1e3432882dd05460b5c17086750cf219ec48686e70d5e20d62dc83e9106921ee23a8a92906b2a6c48b8a9d15422a5c54c8a9501be2752151c4490ab61e3416e86f50ca20a8c2ae85570a761bcc36084fd1bea3c644a7834f079220d448689eb122e2a7454b8a9901b60b1475248358c6e0a4c6b886e68f1b11242ad82dd05461bcc3628df513221e343edc35506b634aa3c6cdf50de61b144c882a3089215742ab855b0a8a1b0427c84ef0f1a2ca45938b2314be2a8458a88910a0617942398d7f161a1b9c35785b90b760fbc1f482990526017409c80b3058624cc2b4811f0f8b1c5c3ce478d9e3237d43a286f30d8a264415184490aba155c2ad853b0d8213e427e84ef0dea1e3454f888d14ba35fc2f386e716161abc2dc85bb07de0fa41498139200a07ac3e2478d889215742ab855b0a8a1bcc36286c10d62178c4868a5914aa296c41a850708e635fc2b486e70f2a1a3c3b486d0879307bc0f242a3889215742ab855b0a8a1bcc36286c10d621bd46fa8f190c3e0f241bf894f05ba0d3c0f787db1bea1e343a287c5054624cc58a8b27141e2c8c23b8e6f10c7140c43142a38bc6275c1518a5a8f8b2ca44988b2516262c8443d8a0c8f1b37d43c687c512622c945898b21141a2bc443dc4750a1a3f023edc27b1b1e18dc00c80a30dce38742dd829a8f8b1bd46fa8d7b12662ca45078af3187619441b380ff163a037c62e478d8cb226443e28933141e2bcc3c68a5e8f8b1f144eb8a5b14a20a8e7378367054634ea3e2c7a3125e282c577878d8596221a1e4c275089215742ab85450dea190c37986b109fa37d478c82c304f60b54167828305ae363c0068005003202a46d783c88e8f143456886d28e8b2bcc52885e315e10f263a28ae9124627fc1b483c88e8b0af45078a0d14161e8c4eb42bd9cde0d9439b874505790afe05d811e857b0afc15e80db0462243a224c6f309de1bd46fa8f530dd6185c224821312520e0c26881b7050a09ea0dbc6f306fe06dc02f44498de61bd4375861709de37d47a985d508961ba436284f51e321124494805f002600641c38543038a07bc1bf83410f1a1b143e287471069112622486f30dea1bac30b84ef1bea3d4c2ea82350dd21b1478c8017041e1f14426888f0fb618dc31f888b019a21ec14880bb059e37ac41985e306ca30ca224cdf51e32112416a837f03f2249a224c6f30dea1bac30b84ef1bea3d4c2ea844b0d8a13e427a84490dea1bac30b8df51ea61bcc1bf81f9109a017a224c6750c82195c24383ff0a86113c2248ec49337120c2ba41fd83fa37e2113c5bb044d264661d8606929f0dfc0fc892b85ba0d3a494c6f309de1bd46fa8f530dd6175477247018de613d42778df5019e15743808f52924f00041a74901957a1e2202fc4ef0ab6017c2eac55b0d52253c717405f8baa006402f436186c232aa47dcad10da909ee30f827a910f0d9c69c45d58ab638ec35485d50dc91fe61278cde8f4714342f182eb85d615aa3a3c3650462326a398c731053e0ac468047319a6a0a74684405f89de08d42258e3b0026017a380cd67202e032a2eac4ef008e38bc2da844a8b872ac47d289fc89a711240f4444b8036007471d444981e6195a194c5b7044d00de01b8176846b00240058e3a810f021c23a847f138d021e480847311f5017e0b8801f07061342000c33506860d0402f89a7010e000422489a505ba0ca44cb86b70a1a08d44b2854b089629343ca444b8e6215a2224c2dd066a0d0402f823512ca1fec3fc8371035a17120f3c55b0891070e220852b0ad106b631886a90dcd05763008860822715242b440838a9211cc2b4405f810e000470887950d7a020c19a83290226248c287834312663cfc3b484cf0d6e060402f855f05ba057428c8701124d0576043800101060cd41948113124606041a189331c221e5444382dc8227021c0008e110f2a1af4041805f0a1e0b741a18341066a05740c08423035a055c0898dc10a32175458a80bb03ce156c2684113810e00040ae81810846055c11a82dd066a3d1434781c302263c6c26a41c38a1e38443ca86bd030206b40358a030ab61d1a089c087000205747a2868f0302108c0ab850f1c221e5435e81ad00be0b7419a81c309e238dc22580bb02262a5c1678cb48897021c000815d1e8a) (ReplayFast.packedGroup 6 0x1b1436084f909de1bd46fa8f1905f6017c7a984470c820c0419a823f110e07141aa82d506fa09d21aac37f03e603341aa44479bea3d4c37a86750c6e210a1abc0f907de12cc227435585020a4202fc135000e1bcc2ca8e7d00bd079609a80070b2a006431f827d03c90af6450880b1802238a151c8e5114a30044064275842e112465c42358f661e5a0f2c135000e1bcc37485950b0e1b1478c87a5051234a41ab8d48826b04d40f241398ab615746e5413582721bcc3628df5059e0b5c4c88134827308d4109820f0012005c09c423585120b541098211042a1cc46908cfb054a34720f2c2150512352478c8365109d04e614982910c7e033209ac289042608541078211027204d46748cf30562338209ccf19106e0d9410a82891a9104d609c82130422085412481348273084c10a82110435018e2da85b90dcd01262368062805300a4129824d04ae2f62014c2bd04aa09245f1400784ea37d437a86f30d821b14003813905ba08d40f2802900921b9c6bf8f030b6a210c15142bd8ff22f6a151c2dd06fe1bcc27c84ef1bea3c641a782bd03760fba024c2a30b060b741bf86f30d8a13e427e84ef0dea37d478c85b30d5616e43758fb3129e0d3c29c853b079206ec1f780490cae12cc22782bd05260a6c0518de301990af66fa82e484eb37d437986f5000e04e416e81e50d8238ec30b861f0dce0a4c42186ae846b30ec70e899083cb1b1436080d30dce185c6bf823481a716ec18086ae805304e4003837f06aa0a2437986c50d8200a419b80d30dce35fc0d141398ab639f449440d38dea1aac17e8e3b0c3e086a014c2890de61b0478c802880931944255868680530bdc6a8400786aa0a2437986c50d821ac46fa8f19005230ec06981390546001c6bf82cf05aa1bac373868f0d5616ec14c804904ea079452a890f017630fa13acd0d184235940e38c7683cb155c2a281e504622bc20f2c1e504622bca0f2c23115de2ba42398746809309d4375853b05860a2437a86430de613f46fa8f190092363c05481eb03ca275c15e874483cb0df410b4007800e0792151c55d0c761baa003c355005204e437984ef0baa30ec2c182890d8a1b0427e86f51bea3c6416d889f121a195c2698007069e0bdc13d85c304362b240458f108437349468682b11a89001e37a86f30d8a160c09c84ef0baa227c32b82db18760a243608df51e321aac19b86e70b6e16d410d82e5121a0a8c17d800f000e02545ea8c9f048e324a172c90d159236fc57142a3921a0c1c44682a319ea0b9412a824917c90b96686824717e50a8e0188094842f323464c82491971079601481390de613bc2ea82dd05c904e637984ef0baa30ec27c86f51bea384c32882dd0cea0b5c170867b121a1bac37385570d5620d209acd0906ae33ea069c1351c260b5c06941358de600a42c183550d8a1b0427c86f5026a1bac37385390d5616ec10b82cf05aa0a0c32b8139088e3c6402482891a523c6402482891a1e0acc62c41398dd6157429d85390de613e427e844f013e04e400180f906fa079209ac5830c7a36042d980cf0dd2049409a8539089e195a10dc4f909de12341f442178de61b1427c86f50e020b84151865680530d5414486f30d8a1b0427c84ef0dea37d471d8fa31c3a184430b861f0dd61b9c2ad85570aba1abc425860705fa00a209cc2e5019a0a62014c6af0602085c059829905ca197c49985a50052086c39f87ad0c52071c209888f095204e409d83ef1e6631aa10bc6af060224c44478d510cbe167c31387a90e7a24cc2b78217060631ca499ccf306ae33a210bc249042d197e6a383571a4d189e2cf865f0c4d24c62578135185e0d5c612489f85aa07e40d1488f9a86342c1588d2290971bcc37a8e3b0c2e22121aac6f30dea3c64425861706aa2216375855b05b9212e3798e3b0de613bc2ea86c51e320b7411d478d8d1e3bb21f0c473061b06046ee42a3824a04d422742898dea212c30b830d05121bcc78c82a307c222143a6878c85471bd44258617061a0a8c73e828905da1bcc3628f190d5616dc1838001066e223411f878d04fa001400a8172911b000c007817290970a8c1448f190de61bd418686e70d56221419a83550f191f6e286847315b51e361ad878c86ab1b1411d430d86aa0c343ed884a910f19c46f547db8dea0a8c73e8289108609ec37986f505461b146fa86750fb60cd46f548858426187c443827c90970a2437582a30dce1aac2ad830d0de61b1437a8df5108609ec1ad8d2b0cf20004303484386fe0cdc0d1430d85120a8c37a830d0dce09ec1ad8001060224341248cea861b0c3414486f30dea185c42582db1085212e37a8289061a19d4151833505c9210e11a890d04920df464744498bb2004c00583831092212c04883ef0bc2210a1f0c011002638ea186c6f305120a8c000837f066e0c2c37a8617061a08d62db823504510c36446890c86171bac2ad81a285130a8c37986c50d821ac46fa8f1905121bac374863f0c6e1a3c3568301066a37ac2248213050a0a2c6bf833706060f8441c830b061a221444688451dda1fca446c249049a33b2442cc87038e30ca41cc839114a227c453889b0ffe178c2a6815f1cfd0f8614486e905461bac22483030de61b14360828b1e320cd41f08355183e071c63a478d86aa33f21f0c211047e004c6bf42898546)) (q (ReplayFast.packedGroup 6 0x16242c886068b0316047994be38a0e3a2a5efc04b01f12f6e045900a97b3178c66b4ab380822aca5eac5e11d852f460358bd68743018c1d049919bfe26425e4c2ff176300f41154bab8d921b0c6bf45d38b9237aa02bc2390476015c2e94ba9815e0a021dec3bd10c9107e10782130521106e20d852b083d24a603485e3125116de2db822a974f186c1404ba3877a01fc1f74b9381ba10fa18fc5b90076372a18ec31f063a13fa594c5b30b6a135a591c2311a2d2c861fb80df1f8d2c7622d8112963703c40a2486181f2012c4304b198b7608aa58ac49308a12c4e1dc886495630eb45584b0d81be318a585c6510de23c0c3754b0988b62da2279c3ef09e60fb2583c3b901d92c161c58d56960711b41c58da90ad12bae23a811295bf160c807494d88da25321ccc51907311c163228ad10e0a19aa568c64520012b2e001800501f12b2628f84891c1d2ac61fb80dd0f12026421f452d8a5a3d52557c385097a13fa549c4bb0ab6359a52cc0bf0186007a526c51d02ca3c52524c4ef09fa1b1c6ba458b8b06162c3054a078322016a4f9c4ed1d7521461de805a906b022c428883493db0fc41f585af1b95279e29381bf011e0d2a4eacd3106b6353a40fc4b50a9a1d623bec77d07a11b3e36784db0dad207640e881f003d273e0c8807d037d271e2468f22934f147c24485768f0f12943c349a5892215dc27684f1089e267e2a081e2933b153456f499b8d6e1e8a4a7c5151d91252e28a8f72926714547d649318a16398a494c5151bd923a62828e0a91cb141476546d38a2a1b4a3d5c5470f55227e76689ce911f145426744b98a2a3cfa0a5c4b90295221e2e38886911715544cd43c9831e0f2210cc0a904f108361068218850b0a143c742cd8a06151c16646798a2e19e20fec52303f91d760fb875c896f155c25b48858a323a5243dcfc31c01114e229845107822f22433c56708f21e5c3d9866e90cb12ec6eb443d88c20eb421e40ab8a8602ac6d547d187ee1f42369c6b70da51eb623a841f0f5a0f92171c06b05c5218e1fb837c90bb12f41c285290d7613fa422c383070a163c2c385191089216635186e690a3163c2c3860b0efe181a427c281052d212e1c183871cad212628b85531c5d211e1c183850b1e161c28f84a3108b0fa41f5808d0c0d1f6e3ed8bdf049e0954672484389321ea241cc08f106920de06a805d02791f6e5fe8d19048e33da3c5c5490fb51dfe25287a8805300a43bf878b19c609445f3483587060e1429383ee901b127c0bc47f988e20af23f9c52707060e143008d7c8fb312f41c287458d8e1d12242c48502f30e0c1c381788f5b1db43cb47a987060e14045852707d51e9624987a4886b0e0c1c3855d0c6a10d23d2c387070a39023bfc02917de33bc1238d048e9b0e0c1c28c408e8f14a425e83850d7e1d160c984fe8e7f218c0e7473d915e0e2c45d40ed81da101c2274731875a1544289838b02be1324765877b1d663d22380c48b1b4919e62a984d08ceb02ec4f9465f8a4637e2320c1890f1118ee2b68e1b03a10ea601d85b5075118a600180050205034600480d08c4f028c13c461f8b6200e411445c38b9a08ea024c5110091167e2d8826b006608a2131c2630b3d169650f838b1431167e2e6804d047d15be2e8823a89a7014c11c444b8a162d4a224c0e903a1111e2a581c887cb140c7e543e18a4607ec725437d875a118421f41a5805e04840d2436d8a36156c3508e2e86af193c1df844c86ab0f942d78035074d0be622f8faa859f132c3bf8eda857b141442842a38b5616cc36e42898a1609f6230856884eb142c1c8421b936e38cc4dc421789b213940f2c5691c36073a0dbc19b06da07cc0f441358d6e179c36940d38a3a02040b581be80bf00d42d783e50749001e78c8df50de61bd43608135000e004c02f86eb0dce156c2ab855d036e0b743a685870d5e006406983371b1e079433c867b06fa0b5c170885d121a219443d87d883cb0dfc14981a2836f1bcc3608df500be1b9c09a80070b0e1bac2ad86af0d1e15742ab85450d623c640db833703ca20e415182cf057906de442805f80be156c16e8135000e0e0c37984ef09f237d437a86c5110e086c02f855d0b0e1654320801300320e1c2ab81b709fa14ec1e4865704fa0b5407c844f09660fbc00e8f190d820bec146823f0dc60a2435881bb066e06e444885570ab6151410b884904ea211a13ec37f03f206ec1ab421b836e017c2ad8135000e0e0c2ca801d0032004c14486f30d8213e427786f51bea3c6431b867105ba19cc3a6827d07d20cdc42c82f90436219c2f3890c836f017c2ad81b7034606dc02f855b026a001c2ae85570a8a004c37986c50d621bd46fa8f190c6e0df416e823f110e07941aa88e91142211c2f182c7046234121aac88b059e23947f3880c859f1e8c4228fe70fe509d61c187a31aa6352c2258c8283cb229c40788e711ba23b41f088ea836f017c2ad8135000e007400581730dc615742ca85870de61b0437a8df51e320dfc16e8675069e190414682fb060d017e02f81e5026a001c1c386f309ea150c1c18595003a00642c3801305121b1436084ef0dea37d478c82751ea60be426881b70cea19041678285047e07140f78cb719320ac46524275866e017e0f286e9026a001c1c386f309ea150c0058595003a00642c380130512) (ReplayFast.packedGroup 6 0x201c263855d1cde26a4363818713820f5c4db85e10726139c366868f0dda18fc01043d7835a131c01389bd0a0e153c4df856b0f22255c1b481d101aa366c07489ba8727141c2a7868b137d061e74d87110de1009e0d684c719ea102c356821b1d3627042f08801100a15744df847906d214442a5856b0f2a1d4c3b487930e521e444ab84c3039e074410b84e7030e060c1eb83d10d9a0e2401385a709ae0e4c0ab8755088e027437d41ad898e2c5c0d644cb82be132a0d6c1ad1fba2bf20d6c4c7035a1e6c67bc84500412ed60598d78908b18fc0638d228f3714540bf8fdd14ee01bc5da47079bae00820d6cdd9098e1b2c0d685c5093230dc71988450d5a1b942f98dea8dcb002400d81708b8b3f745aa41ad898e378c0d683b70b89131e383879b1372155c4f489b71ac627042f0846f1bf23cac2bd84ef137a124437884c71376190c34783f7075a1b943118df08f371c1c0bf855713d2358c6fc8d511e5615ec277836309221bc472a86430e661cd439b8da70d7a1dd43cd8e7b16b91e6e28a879b19c62d940af899c8f372d5c0788b508e0f1c1c4df850d137215442b5879b137a26643c889571cde26a467b832312e933de28685510ad61e543a98cf7136e11b42f3838b07a20da410b4cf78a1a15442b5879112ae1e5c3d98cf7138211cc2f1836903a2035407482c7137619b42468ee699ef12943e78cf719a11e6e38389bf137214342a8856b0f2a1da43c889570f3626dc1b481cf03a2139c07489bb0f9e39944e0483786d233b23cdce6f13521b1c25d851906d2073c0e8817b01d23c044dd478382ae1c92383c79b0a2a05fc6d18ddb1fba2d7c5b6815f071626743e6877b0f0602cc4ab870700421e240d382d1106d376e7ee8afd1fba2d7c6ed85151a55376e356855b0a2a055c71a84d709de0e241b48e550e6a1da43a98ddb16e617842378f2e9bb7072c6ed8c9a9a130f146844deb8d960d4a6eec15f1c491e6e6d1879b1bc637aa3cdc51502fe37742f08fdd14ee2d7c748806f08de138c3cd4ddd96e637747264da39b4637661b48dd89bdb103c40f4da38a2a3f745aa8afd1b461c926f5cdd91bbb0d8c6e98ddc9bb305fc72a8e4d0e6a37645b64de39bb6377636583509bb706b436386f30de20d8c72688bf117a2bf478382f31c3917165aa88ab115239341b185c49baf02341688cc28be7157424c808d1c660e5434d83ed0be63e0c2fd4dc19c6a135c28c8dc29b7f11e42398b4e878f0b7c1e34db188c22da26d6c643185936ae2da8dca9b532cac76b8b309b47055c6954d99992a09146514d8d807a05da6c2cdff184f309c6c286e49b1711e4288855b1e61361e23c8390878f127c1e38e9a9b03190c6bec5e11ca533f62688f431c6933b63c8879512ae1da477481ce99931574063863f19d90ea62f08cc880a301441d44bf3827a051c24681028f0f055c3e343a9894a3f1430082df028e0ea4343415d8a4e05ac6724051894a12ec293808b0f0e2fcc0ae8cfd00a22a4c0814d79827a051c06a8457087d35d62f1866c9ae3386c3cf4ca587ee32926b2c2350cd9358e2ab8e6a9aa71ab411e4d519dc637e23c3c2df0f0d018e0318dca998712646614d4f8d5a3a226a3c5e31a8d351635b8d451939352e2738e2097b31b2c3068b5717b229ba6a4c0d51f6d351e2678d458f8239a469c4d43875a11641e9405380a608fa69eca4d003d34e60c4836b1d1d34de7378b349a6b2bd45298c9d15c91d2e0c4836b0e9639ba695c3691eb134a616c80209a4f118c1d680e91f19349606380209a470874168829a9a43145435b8eae97e713e4277860117e534762438db086c30d8465d4d0d88b603a48004d0b87ee3db2684c6cb0c1a335c682c5e10bce29e2680ce6f165933f604482df028d33ee0bf8d8d0f1133de22d89ba99ab12941f54c9d8a223272637cd79085d109e3068cd518de071c2628c191992109c1d14cf5893a2dfa679c0c1027d30ce61981d099df161c00f4ced87fe121c2194ceb81fe3142674d017019933961cd8bdd202e1d840214c2f985e19442478539089a13e43784ce388b239da670ce33072a022c24c8eb499bf1dcc2214cc3818e051a2bbc5230aed0b9e173879495b7143456d4cc1888a13fa65fccb517ae094464a4cbd8bc214443b486d709c63992263c46f098d215622d88549973178c2f08a6e898f15341c585e1098d32de0c883bc995b023c0ae4ca78d923c4a263c511098d3296074843e99370dd43794c9985b22f6a649c3b9091a27b2647cc4107dd3236355869d0b39321e2478f3c990b37fc3024c7d8a0e3e5263dc0e91f2131de014890c98eb11bc76b4c738a3e31ae244857498b30a4c14886231df1131e26387811b4e36ec3e18f3498af18842044c5588be1dda625c5e1111d08f628b823c9887147c1dc848907d531061c28dda8e0b11dc1648704987f11c47114c3982ae19e261ac7790e761e22551c5e115e91b5e3b487530dae2a8c1e84c3396f2046a617c651091e37942ba4c2d8d8e1bc2614c49116fd309e2d5860492671a3c4994c25843a3ee203cc079003d3086354863d0dd908de2468d9881e311740748ad080f3065c11b807901e2307e1e0805a9807117407481d301322b425fec6eb0dd21a6c6bf4bf3811a0fc258ac65116292fbe01c8b1897db161c2c7860697cf161c2c7860497cb))) (q (q (ReplayFast.packedGroup 6 0x10ce379836301ba11a421984dd09b23f4a13ac47b04e934d6234856d19e61e42692c0e90865342614b85b7052133de70d856c8e0f39140d345638ac61c1c5ab456388f2158a67ac51b1c6d33ce4ab8ef4906f250453a82cb106d33b62d0875a99c3255c1ce4b07891a2c1a2f6c5f70bd933361c58f3a994b1524607cf6907392f66162811c8bdb17b42ce4b09897a3f4255ccab9127611fc5ab4ab988f611e44a24a49897e1aba4b8c63f0dd9246e809801e90cf11fc2348b42908714641f446f78c020fa236bceb312ae14cc48d439f873e1342369c0970c1a00a2316c0dd0c590f6655c83d88d1701ac6dc462d839a139422144f781b60b8a223c3ff09023d92219c6f10de6190c1b181c303a1100623485490ad21e441dbc9571d660eda1eac6c706de1bda1dbc3f701ba246a1d3c5d90da5070e39b89570eea1e440e1439d81b63eda1bec3ff0f410b9e2498e4085130efc72e4051804e01441f083b715fa111c144802706fa0224040805d076e0e4c28883c500a2157436582e70c1a341457f847915f635cc27b8795090e1d4c76f8af885cf02042ae849f0c6a10c41d385b90dd90a26013837d01120edc1c986d7004e0df40dc802700a20e4c1be80890a3a12ec02e85110aba38dc268868f07060e24144844705ce341436783d50f920eac6dd83d908ae11e421988c30c5a0e72173c55d12e10a261c4851107fe10041ea85e714e6152c23082e705110f5628886cf1b7a0f52200c40107fe0e0c25d83ab075a22c41ce437d80a2009c1f083b715fa0edc1c9851106fa1a2c57f84790a963efc572468b8d160cbc013470788f236c236bc511078a152c2b586c38f2a1da469a468b872634241bec0510c6a127c1db83930a2215742a5856b0f223acc223813f086603541fa83ff06fa2be2223cd2500a10e760c9851d073a13fc3618d88876f0e4c02883b7088d13de1e28ccd18de11e423083ff16d1111e67b8d08884f178443343d78a96303c223439387ae0e4c02884270d961c1c1a543d78726009c02883e115fa009c213808b0a4e064c0df8157065e0e4c0288499076e14342a5856b0f221e4c4ab8729088e02cc09f80d50f12139c57f87a314a50e4e0288027076e0e4c1f083d716e62db4283802700a20f841928b330d6e0cec6a38a7687af009c213808b064a014424c83b70d9614342a5856b0f221e4c4ab872909ee055c22380b3027e03543c484e703120f5c59a44f78116149c263849910860cec4e781bf13e605ec1f883eb0f122f941cb80d519e6007a213c4f7084e2bd22b1c46716a10ede70980508727009c02886cb1cce14741c983b70116210c24c8e33072a3ad443985f2876f0edc27bc02700a20f845aa8b2b078f143473943b78726009c28e80510d960cbc6708393004e0cbc5ec43938d96009c0288393093e05e420183c7076e22a2201ce6706950e4e01380510aba399c24f86350326034c28e8af510e6022c1ca8a4d07d610b42018c4080a3009c32f805107262bf21e5c4f70322397a028c6d70d16159402883c507261434013856315ee2bec572846d0a9212d41c581890d6e15a43c887950f0a1da41d68d3515f2022473286d515fe0f2c16f849317ee0e8c0a346d78d1615940288393004e143457b8afb08da15241c585690f2a0cbc3b4875314a6179c797468b8aca0e4c57b850d0a921594028846d0ad215941c986d70d150bae2a582ea8daf009c2b28051065e0e4c2ad851d032612ec36387d909fe0eac5248af70a1a11b42a485690dae1e52524c51d0ab60f142f085e7107a29e47938fa08daf147436b479b807e0faa028c39315fa009c028808b07262bd2028c39300a22bda345c79112ae39bc572419d9c621dda028c0270726014419785490a1a2bd40ce81570ad61e443c989571d661ca422380b300420b440a3813d091a03543c484e503122cbc1fb8d78833b009c2a4850d07261b2c4f38a4902f615ac3c88957033a073a028c3930d960d2c1c980510d161e6c57a483796de35d453a479b8d96009c1c985271d82055c2a4850d0ac62bfc23985690f221e4c3948da7088e2bec25a84c914a6103c2f1853506b233b2345c027032614741c986c7097613fc1d580510a9214343458f010ad61e447598711194a2be2388c47316111a2e2868a6f16ae178c6df88370ad1014601381cb0d16014457a468b8d961a2c184834a8d172b9436386f10f9e190c57c85490a1a03a422d90010893261c2b44393804e0e4c22487111a8a1a2a388c325166511261c985110a9615ac3c889571cde152c1c985110ad61e543a98769078a009c7338427165a11b419d8a610bce3cb46d44427864a009a1ebc33b084d0e4e1c98027064a0f5c2248b331cce2db42838b730e221f0434587558bc6133a388c027064a2ccc73485a70d170cec53b45a78d6e34e2263c18d02c606fa224c027064a14342a5856b0f22255c6a58d37067639bc213c7a314c10f5e013808b064a399c0e584a51936149c27c8f4702d227b21c9cb55169e009c7338b531ae61e444ab839316ae11cc3ca87690a1a1b2c1b4873f09ce0cec53785e30d9a1a3c5ab847316a635cc3cb87b30f26369c394855114de18346668427058e055c3378447082a13221c9c7cf16a206b61b48448804f06b44cc84c7162e06b401389bd0a0e153c4df856b0f2a1da43c889571006) (ReplayFast.packedGroup 6 0x11d455e461d86c63e2a204c61d08112a262928f00948b37ac59a49718aba25c251ac52507e116ee2dd8bb092b7037467d49598ab20e542164955858a36c2160c2c70c8a0b024a8c2910041250673e89ea926f178c77b492d820e069a48fc4af1c6612c2050c0a1019923ce0c781e2871f1adc0c483670a2203741c781d28e43251c1648b768ae730440838bce879706341e54131875a158428984b502be153c2b981a70d1e1c6c39087851b761ac476f85d90db90496098812503c506de07981b68c6318c4479490b8c963d920dac3ad08ca03747e9407780ee022c0da8f9880b3016402b48fd8aae38a43758ef30d3a3c0c70f47e988e615b23f3c93712b225043ae890b125a247c3f487e70aae07f40038e291dc223f41b186eb0d3a1aac4ad817f0c7e18bc4a88e3b18061bc47d18954816f155c71486f1159e1bac35580b6926f29144a0837112160d8c1b789370312073c4ab8791146929160038940946b384447e8941066e24b2514c63710b104065cd8100940f1a3c71449a597723c02480c1810351221631a88178aae1baa3b7cbdd19f91b6e22d8113186a1e422becb2909ae38d421585191e810c66291857c80b30c6402c44318c7210c2154c2a91966328462742a985520abc15c8c96855331241548c4687f70034002809087cf1b6c1f3860c834b0fec0d283ea8dc707d47fb45c98312074a2cdc6510edd16062518a4489f307ec74144f38382078a0c8c491134905760c881ed01de078a060c08b0a4e15641ca8c37093205741f58165188203047af436186c23312123c24704a2341a1ebc4f30965054629285210965053e001800f02ee273a093c337029e07e416a808b1986049c2cd83d7018613e41a088350b02055c7fb8b11163e15341958aef164e1adc2938177001e054426081b1164e2f8c34786e7045a18dc6fb45818116149c4e781bf031a296227cc52703f20cdc1a08ff514b50f5e1a08337029e0b540fc808b028e128c52d808b03f20b5419b83410656326409e8527132236f426989f307ad054e17a8e2b02a606fa1ebc3ef1b8e00a20a8c23f0b0205420a7c12705ba166c09381f901160b546618835029e05ec0c7818d0322296464c813d028e035422b848d0a960f5c27c8a41146228d451d85031c0913e60a38457027a035414543d78a1a07e404582d51986166c41a814f0322063452c854b028e123422b813d01aa32640c9818f02f615a43c887951d661da448083d7066e28321ebc3d70eaa0cdc4ff43d781aa277c56889e085173d742b6414f83f2022c16a8527037e053c061803d0536022c29381f9037e053c01e82d5018600145d3829082a30c6c11f85cd07dd053e0a7863d02a23694373415185aa053c2c1863d1ffd053e0fc808b0a4e06fc09382d519863ccc0a783bb07de0cdc0bb84c10b91053e0fc832b066e022c29381bf024e05dc007823f02a2053c260801504560b546618f3302ae20d42cd86e301660a2c1498d7f0c6e181c6fb83ed07de115c27c83d6851707e419b808b05aa330c29381bf024e3ccc0bb80150982053c0a886e30656003c11f822b0516205c2528d8f0d05205e14580b303f2022c16a8cc30a4e06fc0938f3302ae181c01483ed07de115c27c833707ae1abc37343d78d1a1a3c1eb87ab15111b8e11581f901160b546618527024e324c41a859b19320a6c68486070c360fbc204859d09f21a3437185428b37049c0fc808b05aa330c29385890b22002400d83411b960cdc2cd8177037d166e045852709f63f2466a8606824f049c1a08337065637ac2cd881710d620cc428c6b70e95166e2cd85970b2216246bd4127824e174e1a08834824f07e40458a4d09760b5466185271452030c05f8a591882273c1a0832b110a156c50384cd0dda18dc02b81910682022c25d852710a2049c2e983f09c17176447dc50d11f50f5e28683d69637123458d49018a1a152c4804e098a1a3d82702c44915a128a604581f905aa04f4442855b02ba399c1a0822b145137de2e98028940f022c29383eb07de129409386070b9a281a6f9c1f513d137c66c487c58f8a046a2dbc5b7052e08926f5c371000d378e28685e10ace37dc3664cef841e33bc1154ddb806616c62d8822a9bb31a2417b4dd7831e385c0f18145038239d25d8c305176136f6514803d0b6e08ac14b8583015302a41404db983ea27ba672c51919c936c611882c09b53194455d4da586022c626d1c4811b4936262a484750ad930d62b085491e952b261fb845f01be110476e8ea0924f053c0b842e388fa0b8a3fbc08f15911d6623a8abd0fed137e493834c8877137c21d8758934b03cc4d281f50a7214ec227862d89f6078a295c4690c5a1e44295465d87ee117c06e855101761e2461a87330e6e1d4438a865c9af3041455c8b5508fa2dca6bac15f1eb1352e2a5856a9a6f1a7c74d462d9d66255c31641c38e6e070c3ba84d9088514ae2b683910a5634da5c9ccf30f222e4a008c011002e03e25c2c6a50a362e12495c92b06992b4622e8ad0934b07d44d241358a2204d25d4c5031be52676282899c939f149c4e746218c422ea2167c54f059d0e3e232838e97eb06545fa4d478a223d3a2b9c5090ae51cc622e87309a8b1a847194d398c060fba69ac9571f152e4e06e84691a6a0e4429584d903a202645c94d3789ba30d606e8c350881)) (q (ReplayFast.packedGroup 6 0x155c6c28cd685c70b9458b8e0105f226546b18ae3016e155c5698f2b0af60b8c56e42e59ac6380405b855700a207f438f8f2b0af62c5c17281890cf6264c2f0867719ad19ee35b8e9105ba2432172c07f130a2aa45558731154d09ee01085571e5602dc1e28e0104f6361466b82dd05c909ee6fc84ef0aae290c37880ff04f619ea562c4ef19352b0632a8c8c94d739f40d1465d953e245c54b865d153129162bd8f3d03450bce34e82f28cf7155c2bd8cab18a20adc1508cdb0cf632d250ac321004127c60ff802093672acc139499d9ae62626670879092b7036c7b0491d838e305a17cc1fd004106be22f82f882fb1d9c20e40b7804207f4010817d131202dc48e8df90a2e2b140af8c71111a3df45eb81af0af3000448640b78aae15e42bd8b1709de02dc54a49599c0239440d1492196223b6a171c38b0a12057c39887cd15ae02ec248892083a705fc06d82e303a519de6ff85571bf2263427786f10cee309a4a0c9fb13fa17844f8477d8a0a0e2c22c83ad0ef9110e06d844283331c5c0cc42e396f20b8a49cc54b1f7d110e16480bb1865067e009801d033e2aba08ec06b075a037c232811d1dba110a493c4dd0ad118662b78aba884b0c542b7439b884a3e7a1ccc4bb06da1a84728839b0dce249c30c839891d314246ba48a586020d3a451c23b0ade1b143784887858e32c227ec1e909fa38fa433c019003a0714584479989163d923afc06f02be23a23abc379000d0ca623a8f0c844f0ca411386e68e5f068c0fb89408e3f07fc7d3471d80d233ea098c06b02611c2e38584610e3d1c2e563845b1581185628e8e2e8b5313146654513806a3e7a265c1fb00a10e060f88f2a816b060405a420d8b520e043ab820c823301ac2328118887f3bc427f442f875a0fdc5da877685b71aec6fe42cf840a009a03fcacf136601fc578815f1cfa2d1a03fc07f059e2d2c2ab8b3503fe059c2c08df91e5615ec58b8b4d167614045a3845709222cfc2a78b43133a0e2c1fb83ad0ef61e044728eb31b761db42f3843f1a861ddc53580d500ba02cc16d813c859f0b3c5a38e7d15e10b3e56789b31b3e2b3c4d98e7b159e26cc0bf8a451429059e0ff8db4821707fc79541078a9e132a03fc10b08ae0b3c03f8b4b166a155c30a407f959e26cc5a685150216115c0838939114622942a58bb108f611d44338e1116762cfc1ff83b9088e1e4c6d384cb168e14642ac8395186e25646d183eb085e221c03f809f02ce2bc2167c10b020e24e456789b3059e2d2c2a5850f08f611d47088b3b167e1e4c6d384cb1a8a2d1a167c10b08ae12da085cb3502162b3c4d98939059e1554289870b1686364c59d806b0e3a07dc4ad8a148e3b041c56789b312723cac6da8b47169a153c26587811b760b7474f8a6a8e1715542418615820e24e456789b31e7a15ec5a381f70e5e2852167c10b020e2b3c4d98939167e0b3c5a385170c2a1c9c4ab8ca11bce285230acedb02ae354c57842cf82be14241674513959e26cc2898d9316750be605d83b70e1e0be20e6c5530a2e31aa085caf1020e2b3c4d98b4b0a96143c77e87931b4e132c5a3810b167e15643ca875312721c2c71981cd1676055c03584d707121852385c107159e26cc5a5854b0a1e3bf43c98da709961ab45a341cd820e2b3c4d98b4b0a96143c77e87931b4e132c5a3810b167e1e5435e89391c661c2c59d410b820e2b3c4d98b4b0a96143c77e87931b4e132c5a38939186a2cd2017c02f012600340664107959e26cc49c868f148a28540bf810b039a01ac59d871d1696152c77e87910f26255c3948789020e32cc0e48b4702ae1cae28c855b1c691c7649c8acf136607340358b3b00ba042c5228a150d1e1c746c98b3e8e3b2b3c4d980bb0e3a2d1c0af85090f9a32cc1c4872718860edc5a1471d8176154456789b302fe212411e838902ae1e6476d87330e5a1cac3c4876d1686035420c83f51b2d07360858a45142a2b3c4d9817f0d1e24e40e68b4717362cfc2a880bb17c6212411e838902ae1e6476d87330ebe1c74396872b0f12069c3b68b4301aa144c20c8c3f16760fd46ca4be397362cfc2a8810b148a285456789b302fe35a45a54b9b9272291450a810b039a2d1c56789b302fe1a3c7198b3b0a262e6c0d38157047a313c5a587531fb52e6e49c8a45142a2b3c4d9817f0e36255c73641cd959e26cc0bf854f02be14240d3871b0e3a1af44ab87291b4e1e540e68cb31db6132477e8b4301662cfc1c48b4b07fe04562aa8483085d042e5228a15159e26cc0bf868f127204545cd8b4702be14240d3871b0e3a255c3948789021632ca5cdc9390d1e115c5f18f3d1695045656789b302fe01ac08a810f16761e24399872919662d1c5f18e3316962cfc5cd823c9967153c0af81c897c711ec23a8be2989f1a3c56789b31c6615646274ca183ee37e261fcacf13660eac1dc8b3b0a2630fa395c72d0eda1cac3a98acf1366326459f8e331676144c03584651bdd32662a880bb18a9313e59d806b188f37247824c35959e26cc2a5850f0ad21e4c3948af10f2a1af43b48edb02ae39443928001169a2cec6818a6a97c72cfc7198b3a97bb07ec7004bb1976211ec59d431983f60c625dcc3c5071611c460b83a3198d2ec623a88671b362cfa5cdc1571db52ca63e2856c96230edc3934acf966a0cdc5784abd873a) (ReplayFast.packedGroup 6 0x22ac41a8c2a835b161c2c783c50c16210446785e70706004c4068efb113208fc1188d130e7a100c1a8412b8262233c33b832d0fc204ac40382b3117e0b341c18fc511561184286839107063f144558461035a208c77d82df0b1e004c3c88eb304820eb440688af018a218c15c82af1a0d06b628683910f22255c0d642cd8cee04c419687e10256201c15988bf118e119c467849b059a13bc3a786f0859b0e1425e874508810ace29181fb1bf104ae19687e1026219dc1c1812b118e3f1445582b3117e0b3440688ae859b102c22c84a707063cf439e8d5685670acc46340278962009a159c3831f8a22ac23082cd07063f14455846105be233c28a855b10ee1ab426b81570f8e02cc61280208257165400c8281065a1f8409888cf0a2a0c3409588990d6e0e4c0c088cf11321adc32c86770b2a163c00982410cae0aca1c9c6590262233c33b8847117e119c21a42b38c8a19642b08be7115634cc68c8bbb075a118c15984e919bd04ae1868659065a1f8409886770b2a00642c78393078a118c5f382810cae19146998d5b00420b4469f82a118ca04ac66944b18aca08121c9c6590262233c0d0832d0fc222ac42384b1104608141c944b18cb20d0e2ca858f0e5d0c3632c832d0fc204c44678677070616541c2858f0bb217844558847011a22fc1f784670a3222ec2a3830d1132195c3de876510450cb61a1832d085a155c0d4c807118e04c446784b10a2a0e0c4338efb1132060444787cb0e46381c0d48c39117512c640381050706002c1c280190bb21784455851f07de364c02e88af10ce033405d8efb0962226442485718d1e252a258c8070016007445d817302be3032216c5571d52219a196c3430cee231c2358131119e22fc1968807085a110424dc5d90bc220e4455444191321adc21ac54b11f510b633b88c708d604142ca84bd070a00642c780130e8a149c07e865709610cb609888cf117e19dc1a188c708d6152c08281a1065a22fc2868677118e11ac2a585690f2a1af43b4810507060e147a28feb1c0e223c34788ab1176176448f884282f30e0c1c2817886870d0c05088be82f3147c25086f681970e0c00583870032155472c8d930936145c637842d0c72032a050c179115e2f144558387097a155c2a181050cee002c00c801310ce028405d8ea9100e024c07e806b0867037c5de43438262233c33b84690a1a152c1a187f3115615a43c88eb301be218c70988ae8687152c33b846907060e144038f1d06861e4402e806b1d6622ac30083ef07da13bc24b88af07ee1bc432180df08810d0e403867708d2041409888cf1e3a1e5435e84b9065b226440385650032004c07e87bd10460dcc0cd820b03d106d603581b50a4a22aa0dac383070a01740358d391155067e03480df17b104c635d832d0ae204c433b8df515760d8c3218343117e202c78c8fe5114220b40cf81810a4a06d446a43439576190c35d832d0ae219dc21a85490e9a3c647f2819f0a020d0c21987ff0eb21fba219c5490016007400c80130866207419488108e9b11a455d8643100e35ac5908790886b19dc2348abb07060db43a68807115e22ec1f287930e5232cc3a780b308691d3633b84690d763c647f2819f0a021c9c69288268e4f1574433436f8a062c0a196c5710e9a0dbc19685710e9a1c9c3a6891902be0ce444049198ae2002c00e81730b320bec64185710e9a002c00e81730b2a0064140835b0eae319a1b7c6bb0a361bcc71f836f033d1d363f08571100e04c445f8677123222ac3a6874f1575250626a88ba92330e0c230836d0599245e3c88b1c859b22ec0af82cd0f561cf444ec68f0ff725c4010472786721fea258c645096119762a5854f113915c61a2833f10ed04c6098857111be208c0f88e008ae30d14098c5210cee237c09886a70ae2328441545718cee237c098865d0e4e102c00586a7003a05cc00c8e0103ee07fc06687d502be117c05d8c0b0ae2219a393c52119421fba32ec67711be04c432e85551b6a07dc433465d8a42328441341318a42208c403865d0d4e226445d8727115e04c43f081f51c9504c60c088b3118e11ac29084b7092a04c445547278d4e22ec25a880702be153c290865d003a166417d800b02e6158400c840b07ee23843f080cd01763b6c60480450e4d23860fa8e0091bf155c0e588669167148472c474d894a1d32258c4b118c122761c1836d11c521f61b98df48d4f0e0c005801d0cf2212435381709053146c35384d482f3126c0bc46778cee22ca397c6570ec919de33b88e10cf7155c3ae88668cef21f433b889d1bd6001c41483631cfa2bb446f4677864221f2135c26b1bb5197635f819b155d110e65a824d19450e6e2a587a309ce108a084c2671b4903260848bbe813f027c0648f24873308c4687835b19fd0be629d86e885c7078c2a08748816f00843ae8919016e0b8c01081fd14d62a440fe81ff14d6245c0fe8a6b05f22a7c0fe8557148a29ac0c484570346145c5e28e59091e2a5454b8ab115310be60fe81ff14d6155c522865905f207f45358557148a068c4ac836d0d4200fc1cc839b0dcd0be60fe86590312260c5508149152a364c244865c857b02ec15e42e588ee110a171c2e305f2258a171c2e3016e06843978dcc85c727c405b427b8aae2b1477740b7923202dc70083c504f6358c17189411c02))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe462838ccc86f715243d6435981be1c121a1c50b1b0d00960468024846b19b411a83e483cb152c0f2432d88ea37c2075c18f01a603aa015c5a3005617a2112c03d05fe0892186c559073d021e04388ff13a211dc4e243058a9618ea05cc54f017205840e442fb8aae15ec7c4852304010b3635b81810f0909f6717830509a105e61fb8561103d05c60ff8ff68263116c2a484db09c615a44c38f208207142c6718eb3122d03ee29283ee809305fc7e740278262009c02480fb1bd620c207dc0270262012408188ed0cee03ec475854b08ce15b43c889571e3205c2081c049004e04c433b827d0206203c0e587270cf6040446e88eb0a8a1f5a081c1fd11d6040c0bc81fd11d616542cc858f0b0e0d9c0c4873f11ce399c6bd427d809204c4166883082f3229c190889082e339bc453410388d211843f6877f11ad01460ff8b16809319dc01380510a1a152c0bc84670ad21e443ca89570d7a012413e81031bce05c2081c103004d012633b805102f2119c01380490aca16542cc801d00320c3478c810105020bec2ae84af13a90c762938383070a0fa41f5808f17d90c3601381310ba60c34013804900a21594254855d02010c36013867700a205e423381f919a105e6024802700a205e46f5882e82f314346a5879112ae39bc78c807e80a3014407dc67b004d014602880fb004d0146405830d004d0126013804900a205e4405830d9bd6001c416836310ce156c47488e282f3012401386770a1a05e4406830d1bd6001c78c836310ce156c18e8e550e6a255c35e8791163a226c70388d8863b37ac286882702e2391458e430d8a1a202458e879112ae09f66f58f190fde39bc3ff4179804e19dc0bc850d1bd63c643ea87270fba1f9422d893882f3152c2868049004e19dc23485690f22255c081827d1bd63c640bc87ee84fb152c28684690ad21e5435e879112ae3d8c0b8c00b003a00640098deb1e3220ac703881c8207156c080cdeb10cd032e28c855b0706002c00e817109a101260658049004e19dc1958deb0efe0cdc437881b0a961434737895710f21e4413e40cb804e01243bf80510cee23541d685111bd6032c450882d03121adc33b85610032004c08180e902021902065c32b004d0126013830d00a2032c024872711b5032e02480270cee032c18e832d06c6001a196c4690a1a152c2b4879119e61c9c413431d861a009a065c02700921f9406587d5061b07bc00c80130685032e0e587268093014401386770092149c06580fb0a1a100458e87910fb20dea07dc3371111032e06582cd0fa9032e02880cb059a20b2065c0cb0092149c00580190816033433b83f70ac2166425e801d070a14342a48b1d01f61e4207ec371079103ee05d8b95008a14d4609835905f60c7460a40cb8cee117c0058019081603341fb8051004e16540f7882d0a9602ec2868b1d0f261d4420e862310260b5c42740498816014401386770032004c25580fd03de03ec18687d5104a20b405d8049019620aa186c00b0032102c066830d08be037405d8c04861b0fdc3f587e30a1a2c743c889571d6639bc21e87dd0c860f5207ec67700a2102c255830d065a006400980fd08be2c321a1c37101fa13f2196c3830fd61f8c22d8b04861b102c02884ab0cee0c3419686770032004c0e580fb06861fac2a5850d08b615a43c880a106f7255c73787dc8687117c7bf432d8cee014420584ab01960c3600580190816033447187e708b61d8a065c0510cee0e0c28e855b09a2055c16687d508be032a166cdeb004d032e41680bb06f5014602881fd004d0146013805103fe358a028c8df004e01443ae87ee80a3014400580130126032c00c80cd11be009c33b82cd061a07dc3ea80fb104a01ac05d8432861b002c0098093003a3cac0b9830d0fce3834469430d8706057c6368c07071602ec3f142cd904e23443f281f717a105e673787ff1ec61f72028c38300160e14009851f02f2128402842b98a4e1d120b8c1711c5d0abe041898719c508fe0c08d20835b0e0c005801d0cf221240b8c6ad02e106a60fa8b16833f127c0638430825711641fb83ad1889028625e83850a3a1d12028c09107d5009e09888cf00a222fc2868677004e1f84234812b1082152c2b4879d0e2e02840cf88068143009c3f0812b108219dc09888cf00a222fc28684690a9615a43ca87531d3e22ac3b48793070612f41c285270e8a226426787551d26176446383e9092e22bc34787510e520e0c76d8c9902ae13144a0405180a23aa401387e10aae02840d44051804e1f8409588410262233c33b882301ba014440381ad085a22fa0d6c0dd00a2201c25e838508d214345c9839106ce1e5444c87530e8a3a7c29388aa80a3145438e4027825604c401388bf00a2208c0d688ab178a211a0d6c8cf0996201c420800b0b1e161c00983c50bce01bc305809517fd01460fa8841119e0e0c005858f0b0e004c15986e3162e3cac40388ab0c16025439e85e700de2fe2013c131119e143409588410cee009c463846700a2152c2b487950ed21d541a1889880a3233c4208027118e178c233850d097a0e14411805109620e4441a87951156152c3a983ad13360f4444c87450a3a1c9c39e4027919e06b4411802711560eb4286880d115e2c743c889571d6639bc0628dad1131009e0d68823119e20d401341ad835a) (ReplayFast.packedGroup 6 0x3cc249803d1f76050404081f3036e01e20dec20f045a3eec0a041b7818600820d1ce5d078209020a2c64f051104de04081f30042014c04081f306a600e409b80f30926064431c814508a23a3472e86850a7213b436c804703790516079808103e604dc01e84931b1e05140a08951006634220a2c1f301e604b40618873028a109462f413783e634a201cc08103e6068c1088d2909261a0c09b80f3092605040db80390b6106de32581f3036e008209bc1f3026e04b4135829b004108460d1808101e600f416f821904d6084210cc2df0432083c10982931099086616f80f3092605040d185f9007a086412d81451f690896328876506990866079803d05be124c0a0808103e6008414980c31b1e114a108c12d1f760a6c42641bd93322bdc57e8af51bba2bea0dbc2d91ffd068e04081f3092634a434340d19bf61b9a040c65101a1014e079803d092607b40c780d103c615046c7880d0102014c43981b70682084410a886b073220ca040c08101a604fc01b89f2828b03cc0a080c314b22fd460f40d181e6124c2288e5d0a8218b2029c0f3003e2fd44cf9012809b000c026832b06820d140298637066e03440fe890d15422a7454b8a95152211b42a485e701531adc47d40778a3a06e43b7404d80060d141a081f905c20dfc19b86e7028a1a1c33f8493084a068c37585370ab62b7c02686ef00ee04f46f580a90c5234242db8c76809b1b9c170800303f20cdc1a286eb0ab62b7c195814506822fbc02682871f2d01de0de80768347193433f41458dce000c1a2834100a60cdc61d860b0b1e16440f385ea81a3000c1a2834100a60b8424f8f390c6a204c30585ad1d35014e00182e103f22f6c06880c7066e12941958f390c02014c31340d180060d1400181f905c2049c405400385c2000c10c8f97041e162a026c2e1121a03440a28d4104920954683804d17e10516170825304a209145ff804d1a3503461708cf919e2095c1268be119ce0136097804d0e061a12001c0011e32034400182e1028a3b5473e834e828b068c16e890d192a335c1298cb480070004001403d870e2042001c2270c6208a40018f1904720b8406882270c6208a401e87bf121a0c043f881a30886335a068c2e1061603440a281a30ab609a411382250f7e0c0426b41458b3e187c0a340d19e320b84068890d056a034410c82e11e320de42e1814481a3086417080d106160984138814706f205160a28d1f1a0e0ac469d4145828a344414f8cfe828b0a741528d2c80a71734131805302890346185867d0ce218ac31a8f1905c217bc48680d10e16068c15ac27904c632fa068c2e10cfa18d405b830b0c5619c42f780d1121a113461d82190b3a172c2e682790246397415a45ef889a30ec16e85ef0e1603442ce444d870a0e1c22680268cfb0c2c78c82e10dce1a0c36c8001069e243435681a30ade09e230fc2690c3d0c2e33e86e7094a3c64170830b0db21a7c13488a48d3f1b9c61d869f05ba207448685cd04f10c2e33e830a8d3f156c37542198d3e08643c781a284331a7c170878f04311ef63de881a8bd716342f586ae84330b7410c478f8d3e156c3c7481d85ba1b64305481b950a2794474897c8957153425542879ffe02a4143810902791a7e109858b8c6e1b9c78c82e108021a7c0f3892b05ba18c434e83011c3a162c7ff478f8f1e1baa409c6830b8e1a1a385c55b0d361ba215ac0270bda1c2c6988d61056a345a385c70b15aa2b342368ac290230e1440680268c83190400a80050ab6011c3f885191f3d034600b80d0901f12ec5d94627921a32d46518279049a38e466b42799b3232d210cc62704f208640a1813d001a00142528094901b124c22741778012006c0bb480b894a3af2404c00f000605da2c5c6830cfe12942c547f3815a078a3f8c55b09ad1fbe6f28df88fdb05fc28781e48fd71fc47d147e581b60c123e2c47f0f8a35b23f1c65b18311f765438a670f5a278a3ecc64515911f5e0c48c028fab062414547bd93ca0dac53447ad88fe24e23d2cc1d038e31c23bec377000d1d8e4bc838b12f515662ac8f8489ab0e9426a47598a4e3c423a7c15f1b4239ea3a6c69f02211cfe6b5817f1eb91cbe387871512ae1e5c49387888e4f178423e866c822f0d941b48a108223149435d8f0a821f043c5fd8c4d021a32ba087c10f0222045c5e3410f979e043c624471d8d2e1a32382c51b09fd1bde375855d01991a2e3f38149144d19ee44f8ecd0a0614244e9467786ca0da44ff4641800a3dea2f4c51b0bd21a9436e463b9f521dea2f4c5af0b5a38ba2e9c50b08f224e22ddc54b0f7916ae4c4827483a70da40e9444586d20b920dfce75037d0f0e22283c28b4716041004599838e2e7a2a3c005050115160068d8e89fb12fc25e8fb089d312ec2608d8c89c700d46d544e18b8e12fc25e85ab1f5d136e30b865689a3370c2dd8e2e896311ec23f8b7a81f3004c00c80f889571414738449b88e22fda242cc2d06e9110617d8206887b3e8c55d443b89c210ea145c54b05150e462378390830f0f240c344358a2a2402194c54d0ef908362a48328805b00b410644338a123b4a218c3c91a6d01ee03d8b1a86df15241b741078a12041a216c405121504260198108815f02bc62b44038ab22e12200c7a5004d0f56425802687931214013439f906e2dba1c9c5110d15)) (q (ReplayFast.packedGroup 6 0x5f43d18a7482fb0c8c57d40f18b462632054c1b7000602a45988b6f16e2000c4de817d01e21f9c0a48b5300061f9c2ab8c7316ca074e16487d881e3155c0e98a1f1be607d40c88b5316ca03c432187ee82fb04dc0fb87e7029205f20fbc13703a606a450f41d38aae1adc73787350ed216047328b52836f000c5b889bd01522cc435b818116de2db42a58e111e8a266c21187910d1e29d457d81571cd2008410e830705da0d9418740a9836e000c5b78003117622dc4de8dd31df60d8c2428a1f02fe02a409b8c0316ca2bec32a8653191a38a2054c003137a05fc6c980a916a6349c5b28cc9004106de0018b7100062db401189bd00422bec2a58b6f036e066c1b981d30fce082c16480bb03d203543e241d38eca190c1b9819b05e62dbc45d88b703ee2d9409881d283ef03cc0f9c6550ca607ac6bf8c8d1da1074e3d1832314e906de00189bd16da38443c889571bce287a0becd9316a503c62b086b70bc2118c73283ad0f8208fc759821e8153000c4de87e703960804054404981e2026402440a99dfe074c5a9409b8a4e022c649407391ea0a4a001cdeb000601cc19b8a0880e701cc02687e703ee04dc0038363013611d43f2409b800607f40f940739bd607dc09b8551000607f403987e70176026c51c8b8d06d2036c23a8abd186614341628b91068e2a1a04dc00303fa01cc3f381f7026e111478c809b0d760cfc0db409b83ee04dc3f38a13146e154451d850d13360b743ee40738006026c51c8f19159e01cc39a8e4905ba0d1454385a71721026e00181fd03ee04dc2a8809b146e11cc78c8a1305ba0d144f18a3b0bc602a204dc0071e32000c1a28363000607e40fb81370aa205f4239856d060a0844668879101d21f2c4ab8e6f039e026c5a084e7091a24c459c417d800607f40be812715b105f65c78b810bc22b6416a82dd150a18340b3c2c71a81051e05d855107ee0edc0be407988ee02ec06d80791ff100be1b582e4800700bc3ae8002805f00bc00181438aae3b8405b402f8006155c0fb8137005e25ac4e6814313921c7c22287e682873c6400389b106c61f5a017c00303ee04dc0b3814710f61f9c001855703ee04dc0038363048231cc0a1802f17060b945134143800e0d8c78c87e70aca08641728142848328cc1728b88828f21ec0a342338b22165c32b414783ee04dc0b387e708be0fdc21c80bb0aae154478c86eb1c52188c347841d0ece1dac4ab8769013635dc0a341678aae1c7c0ff8ff702ce08cc5c58b8916fa3614775423383fe155c38f8ff702ce1fbc78c80070c860d8c1198ce30ee61de43b4873b1caa051c51c8c4b147508ce5c18a2702fe300a017c1370fce02ec0358c1d005e2f5a114c2c9044f02ec1964147942601245a04003828e268419c8002828f051c0018deb0672282478c86771c99089629c86e8828f000c19c8b1e8007000c022cf191255000e11281f7026e051c2a4855f000637ac3f382030176362460e8bad0f22033c7f7863705fa0c7c66c8cbb1996103402242238b0618cc1118ffe844b051c1138f190449089e0a381f7026e38443c889570a920c846f5800700e6026c1b18e4d1426266c16e89e2828f2e3c6f58f19146e2d1435b874b028d037606e83ad08ca3e4210cc7e7139a2e0c5c8806b1e3238a42b8807e83ef402405b81f68287050c509868b147507de804840b00462b620f9c337163d051e16e8a848287272c0fb896a818f127c16c80c703da051c0dc81428047008c0109009026d062e29886e10eb6062c1da8784833f1a3c6f141598a96217a0a1c639093e0b640cf81ed17d205640a3814306aa21fc3404023804607cc09b42119c5a1ce43cf809a83e7402419b8a9a830f26243cf4159886e0a520a0c47f19ee39ba04dcb491cde28ea039c07f1cde28e2011c137004601cc04d89bd1c221e444ab8de716de287c1b9819b15f61e5c3d987950ed21b1c2a585651bea1be45b8864302821f9c105847f059237840f48021073e363c06a863f043a2ca4059829882831574010863f108a1bb44998a7481373c640114073804604dc78c8afb0d8e22dc0c340238a9604dc0de8141166226f470881810f221e5473487690d7a22d445c8b6f06ca07cc5b88f450d6e399444784b9086a266c18783130bbe176c011815905e208cc34a854b0aca157c3dc87bb0afe1bec386861104ee1b8404d83fd00e60a0429a810504162e820f9c137037a05040f98afa828308441128e110f221e5c4ab87b3044e2d2403f81410431089e10882251c221e444ab8e6f1bd640244fb42258aca19ec4d88deb0a963f344b54211842226c4708879112ae379c10ccdeb1425084610886bb1c221e444ab8e6f067206da108c9a103e7157475841bd9c2604da0dbce3f1411068e0748ab6828b253c27387a28283143c0bf8e4d1ec2050415582bb1afa2ce20a0c50f02fe3d8402480d51b362d0209bc141145a2d7478c8b3d000e0d8c78f87351c9204dc5c385a7161e0cd453f4137826e2d720a0cdeb16b904de19c8b0e825b022c3ac407996f23daa029c76312ed00f601e8dc304f900f63b084d11632370201cc49301e600f401c813705be06f404081f300a601e40a0812d0e3217fc112414184260a444264079892603cc01e8039026e0b7c0de8053010205140f98fbb00f20d342ff82730ca2068a03cc13705be) (ReplayFast.packedGroup 6 0x1a8c2e18a291bd6152c4e083b105de159c281821b13790ec651489c10d461e5c3d98abb12e2216432189b90c4611cc33582c7067a25d2177c56705dd0ebe2a58e25071611b41b783af0762056c20c86910d262f022efce071659176e34786ad1c3202a22e6ca6107362cda2e1cdeb004115862b785c30cfd0afe23a82be8a0b141463a454d84fa2fd226bc4590a9913060018a1e885710ac26b418b8ac2062a124c32f0491003e260800e861b102c18645b78d1e1ab42db45cb935a33244d745b79c32000a04cc0e9013116d62f085030a96073c10b84e707a213146f145ad9c0e01fa177c0830b59052e177814a8b5b26e42d689b68b630b1c11a444b8a06112a10dc56d08e6086a2d6c1590ad223e42338e61137508d6233864504690b3e0e582ce861711f403587690ea61af4623830a8b53179419445a795fe2a8c58045a595f2037c49245a395ca2c0421a89988b271cb438a8ff88a9b0e2c2a685928b3f057c4cc4593875a1f422c8cc710b52337204cc1a301323eda2c6cead1ef1162e5b18b5909562dc2027c04f1b651616284815f034d0d8658383608aff1adc784457388e624f22b8c17f0a1e3d822acc55908da116c5a8441d883a2dba108c6bb042108ae3468d7e806700cc11544f3832a13ca13ec385070e09f2006c00d154915665aa845916cd151e78186f084af18f412b45458a8602b46c7453f8d3a0d0229ac4bb0e090256005809488672b7c2a3409580320f240664005801a001404a40af815e10ca0f5cef103d514c627a86f084df09bc27bc77d05d112c627b84750961146e21b829089ef13dc239894c89ef254c23c894889af16d47a044d592120b2451144d1966608c453b449594ee0b1c5b9448b96be2db41c58b5488a71514381444d91f226dc03689748887110c06d80e9127d110e48480df143910de30d8621086737a4140442f8c42150a216c5a51435109648480bb1435092e1258ce688472bdc1c58af4883b2d5c1c58b6085fb394457d42f785ee34220a6c4bb05f901be0a6891300de24ea0a6c06b00d229ba023c14d008d10361638db087fb02ec5384361832e2c4a128c25106c10fce347897087b7034c69e43d397d2059462043c1816617642ac8c8e876f0e243f843b58a9e154409b43a7891e0bea1cfcabf0e650e662508f4c8727342c33c40eb83da03aa1bcc45f12410dce22f83b686af01343e743558a9e10ca0b5c51d02d50d36245842c868319343248651004e1672196cabb0c9219346d480271bf50c3e22c842e861b130c5dc430b88fa0e4a157c47d09ed043628582ae8193262c2b9810d01910bf66b38ce885ef1d8414842f19dba0462170c51703e50b6e2488f3c859b19143ed42b58c6e3a2214ac3f7052906fe0c781ed1c2e06fa158c2db053f1aec14e8699053d054e19f852905ee37640a98e2b0b0a022c67a84d4854b03cc11b429f8d76387a0fdc1fb185106c61b683831ca21a842ad851b09761aec55d8e890bd21b7430b8dff1c561c742ce86e5068e06c41ed8dd4853b146c35285f50db90a5622c8e5a84d717f4135416b82d60c32144c2f51e2d03b606f8ea4807303b401c428780fe08c4545427d889e009a124c08905be00947e28601049109ee279803884ef122c2168357191909c62938cac84d7022c2528a3484d317f4292870084c7063c0f682f903c501c61e985e500e109863288e8c82ab0b6417e8301060605547cb8fb90426296212fc3ad08b223920d1c4630345096e2a78e7b1c0610ca12bc6f10c5e38ea129c9d7121e295452b814788be051a127cc971962093c5e742519b1e21fc3f9400f801e06347cc424d85262fbc14b424987e626ca106c58d041909061188d06847f3e8c07f421f8a7e078a10cc5571d61084629286dc841b164c32b41f981e634720fbc5e50cd907ce24e8d9083d30fdc0748f9109ca3a720dec4730cd505f6054800316e205f400189bd143e14546f389570f2206f45b680231ad62c743f387cf16c906f60018a1f185e2f1413d8b6516a61b1c07483ad1f2211640de417d800602a40be8b6d004626f42a58b711df62cc40c086b715f60d940f487e708ea35ac743820d1ad21e445a98a7500420174734860105a6087470a41e986ca1adc0c0854b0a2a1f3c5b2845b163a35a43c8879500ba39a43b48313045e08c40108a751fde0b6410e868f074e09ca0bec00316e226f40548c2f16ca3bec5e2885316622d4c3f380df0ac214547f58465075a1c6c759825f059902a6054816f80062dba054c0a900062dc20a7c523111503761188ea30ea9016e077805a815302a4001814f0a46197c0f881fb143e1f9c06e8445026d037650f87e701b63e242ab849511162d4c6c28b6501fe178432280dd18ca1b1c377811718b9053e054800316da008c239850d01061e7438b817d029e1f9c16480bb0236035406f8b65031e152c45d88b700422bec0b78b31133606de19d8a7482df0dcc3b282f303e5053e0c780230a1a020c3ca87690f223acc2a58003117622dc0f681b716621adc3aa802114ea0b440a78b6501e6375c0f1848d0a762d4c0b78de2829f0b4404481ed031e008c04187911d66000c45d88b70c8a2b4415780d516a6078c09e833b029e070452c41b786e61d940f4864301aa03cc8018b6482fb287c28680830f22255c7378b3108e6152c1b481e509ce))) (q (q (ReplayFast.packedGroup 6 0x7bc08f83c50a1a02f40d0854b067604fc120815908fe00843c9879d0e521c5c05c80610bc6298441d883f0d6e2b6c347897114e2035e55a815b00e901860ac87930e5202e43cb87b30f2a1da423f850d017a1b5436786b70d6a1acc34786931126225c53087fb126e0b2c11a8b2d0cde018455a82270c26056c06b875a8483244c4cd8934846b1e7c3ce87170f2a1da4286875505960afc59640f588ae11fc2338223063a24fc00f80f51b35088e23f857283df008c08f852700da1b2c05e818f03da385c5f4808b01c60cec0b6816902c60c941818027015207bc461821f81b2086a0f7c18f03da038c013808b1c2e149c0f785d90bc620f4620801f07e20fbc0ae84991b563b420f7c18f03da038c013808b1c2e149c06c821b107a16c4458411f80460cec0f7815700da1b2c011816d0152152c28680bd023e2ae42b487931b4e2ea434785650c1a03f43738d5f004218fc25941ef80460cec2a5806d0a1a02f408f8ab90ad21e543b486cb0046159430680fd1cce02a40f7868f0d9d07be3fd84b31916357426281c71aaa0e8c61e411f80da02f408f8022827f0c94011411f8d9607b419d860d19ae03f665c8d0516ad01b605e813f1602008c0368527017a03f409f833b064a047c27a8b3716ee251c53d82cb05d2015c120411f804601b4192833b017a04fc59b8b7701fa251c53d82cb0046149c0ac87910e8211fc0c782e906ca08c45db811f09022dac06f82c0823f008c293818f0aca2694257406d817a03f409f894716ee008423f802316b2142c036815702da2ad45b88b6307e61eaa036c13f01fa008c19d80bd16b2251c5bb81590f3a1c5c23f8a7b0c1a0b2c2f2806d05d2047c0598c7e827f03f409f41bf88d22da209fc13f037e008c05e83470c320ba44928aff15ca294c1648240837f0ccc011407380e60a6a09fc33f004503f605e813f160202f409f8b7701fa2cdc01188cf1196063c0f68e170a96399c5b8833b14f608c40df80d903de2fa4045816902c6086e00f8c4100b507be53d8b7716b218342f28c9e837f07b40c784ed0a4e2d6416385e503de08d43218b6b01e63d4207ec023017a03f209fc023017a152c29486bb067e21f41a38abb0362186410d4037831e07b470b85cf1b8a078c0e08e75037e00dc40483c3027d086e321818f15ca2bfc5298afb04620b1c5d784ff0b9e07bc57a8be901163c045f58af90cae08d42c182551792339a0f7c56708f217946b2419591960cfc439418b804603f61928b0081c703cc17140bd804607bc0c7837101fa070405e833705ea094437a40d989a6087c02b40bd8656008e06c8023133238443ca86bd0ed202f45808efb15ca168c7a2888f1c0e055c3478afb01c638443ca86bd1c0e2bec7a2868f056a0082071c72b0b4d02f606c8023133221f405e8e9915c903660118efb06e237d426f40398926036427d8195007103660798e1704f502f60ab815f05f9021e23c85e111f5008e77d80230b8637ac2b280871c221e5435e80bd0416038c06c84351c0e3d140ab817d0d1e1c943f88d4f12e23fbc25884b30856247206cce110f261d4428788cb119e251c06c817d0d5a353c0f389710c462ddc5b1847f156a02ec0ab83b70835038e70887950a1e226444a8b37126a03640be86ad0ab6079c4b8807f165a0c2c55a87831655036670887950d7a1e4c3948e1902be1a3c76d89710bbd02f60438e110f2a1af43b487911cd23bec01185c31bd602f4071817d0d5a156c4b880d9030210d435b888f0972055c2ec805d1b820c1c1a882ed05a20c4413940d98b86008c6f58efb010e038c0be86ad1fde25c46a7855b0976143c59680d900fd038e70887950d7a1e4c6d387510e52152c70c815f06aa32cc703868f016625c45968411081e3fbc2d685cd043a0b446918c590c5e057c7128b2b1c221e447598281160e2cbc3228fd909ca031205ec0870a1e3bec01185c31bd6232c46780bd09761ab42ad81e71a9e25c45bb8b6301b311cc0718351043a0b4428d40bd966e06047ec817c810f008c2e18deb0aca200c40389c30a1a02f410588f901b21ab42ad81e71a9e25c404389b901c62ad405d8c1702ae1c9425940d99bd6008c4e1879f0f2a1da477d89a90a1a170c06c81799fde1a3c74940d9804605f46f580bd11f2270c286854b0b863bec3cf87930f2a1da40bc8ab502b61ca405c879d0e2e26a435b8805100227044cd893100eb0b2411382bf01b2035c37e807482f340244dc40bd9bd6201c40180230b8602f44e0863703ce384c16c817d1372088c7f7868f0d3a0dbc1a089b7094a1a0a05ecdeb0046270c2868efb1352170c2a582ef0f2a1da43aa8975043a211416889b908e602f44de84bb0d5a156c6a7851b01c702cc3c3857c817b37ac2e18efb1352008c4e1850d0a960bbc3ca87690eaa25d442289b905a208743c987510f221adc2af8931136e05e42a585c308e614cc62c86df1d6637ac40288010c421d244dd864515a2031407184e50766052c05e86230c4a0a6c0c580b302c21f1a05ec6df0a6614b420b80bd071a062a0a5c15b029505e640f817907ea1d244dd41bd85fe3702011c5c31bd60c9c10d8e7d1c221e5c3d986a314522aec4b888590c86188c0de815f16de008c239866b058e0cf453a41bd9576190c70887970f660cf474c8a6100fe2cb416381bc8437) (ReplayFast.packedGroup 6 0x16d47124037801e2412012cde306ba109a011c55b1dc1003e0128059017a003c00b8009041e084c010863718b60a62007c00f0a1a016405e80371df61e7c3ca802315c900de007850d00b202f43cf87950ed200847f786310d1e1a741a086f10d621b42011c76902f20082007c023017a06540078059017a00dc58088770e9900de01b800f00b202f4011833f119e384c5b180211dc20cec7f7853914f609dc16280ed16d500de01280bd004600dc492400f817a00e443980bd001e1e7c01087950ed23bec286803900b205e4572406d8c6e292c373400f807202f45808023031e016401c808100da147455d86bb10ba0a74326865106820a7c0078288810300e40128059017a008c2a5844b00da24942b587910e822c0457283471576294c321865106ca16944aa406d804602f401c806186662c0201cc0231cce02f4011854b0896018401c813f0ad61e543b4806d01022d4c5988c9d036d020605e854b0ad61e4c01087950ed2369c02c8fef0d1e12ac7498b2a80db02f42a5844b0ad61e543b48023169e2cb464e833b14e100e603080bd08960164011854b0ad61e4c6d38021067e263c2c54037867e251a012c0bd006e21cc01181ed00b200dc01c802703ce009201bc0231cce009601286cb0046016405e80370a4e020403682491df60d2a040c023006e063c0f680e301162fa42938059094a009470b80bd0a960c94263816900c227b46208589116222544568dcb0d6e116c70583ec80c3384c02c403780da016401b8025017a3bec57d802303da00e428680bd0a962be457b8b1d0f221e4c3618eb30ea2022457a842305be0c3a01bc059017a00dc10a820f116e22a47098061115a055c1b7868f060d00de011818f03da385c02c80bd080200dc0b48163003e057429d8ee1004100de02c8023006e07b4200818f1c2e39d40e081e302421e9201bc02303da0cec02c8401027e02f40c789f300423fbc451805b02a90096011818f03da385c02c80bd006e1dfc2938be9011602040698e6702ca031c46580eb07a6086c012831501b1031e0c781ed01a6385c135887307a50206011803700b21dfc05e808111962c0404ec08b17d2149c0c781ed1c2e0cec0b48163064a087a040cbe90efe0cfc0bb874c806f008c05e80371cce2c0401181ed00b202f401b8e670072009c0c780d30a3a0ccc0a98873056101864548e25115900de011808100c202f40c78b0110ee21cc5728529068e294c35d8abb0c3200dc1188baf09fd020605e8023010201b419f8b5916e238945b14081817a112c01181ed00b2152c19f88c9119a2d645b884b502c2056c0368b6308da044c1b7838b0f221e4c3ca8eb30ea21d4c0408b6b075a338c36d82950eee0f442e086470dbe02740738cec80db02f40118059018e0082030c0bd00460ccc0c54059817a018457f854b00da143401180bd0d9603dc02c80d701ea15a43ca87690f261ca40778061124a2b9435b87550042294c047811f15ee2ad40ab8a4f0d1e1e2a08fc8730a4e30dc1ca8e3302d6055c0b2868f03921b3431f83c081af03bc02c80f7078a0184036850d0d9602f401181a1015224940ac87930f2a1e7443a887115ca1ca43b487170eaa02e408f80d715ed047e030806d017a0164077892515ca00840ac86b70f2a1da428683f30da103d623f8223186e05ac0b280f481df018403680bd004603bc0ac847f0f2e1ecc3b28643126e0cbc52940ef80b2018405e892480b303dc030806d0a1a1b2c05e8023031e152c0f68e1701c6009c02c834b023e02a40cf85690f261e543a8876903de2b6c36a868f0bb238cc5f48165031e07b406980e3004e022c70b852710e62be457b83db043603bc5d1825d071206720f7c08b0d621adc1de889507b5067e2398467116203045ad411f80da018407b805900462fa40ab818f03da038c04585270a1a02f42a58af908ce15a43c887930f2a2b947598da70ed21adc26486d5071217641f783ed0756126432280c515ed0166011818f03da038c013808b17d2385c29386cb017a0cbc08f80a90976034c0b28ca700b2086c107859717ca20f445886570599047e5298af90bc616c207bc06100da143436580bd0a96047c07b81ef046a02a412081570ab6249455a802115ee2b9431f86b7033e1bb2120c06d0d9608d4054811f03de152c28680bd157215a46c58794846b01b408f81ef0bc2152c28680bd157215a43ca87530f261d443948061124a21d443880b9046a2bdc05d83af0a0908d603680f703de152c03080bd15ca1adc44e8de283df02f40308af4823f0184036850d0d9602f4011818f0a9607b470b80f7023e02240f780a90a3a034c2ad8a4d046a15a43ca8cbd15e908d622b85631b7e11e41ff88ab1152246a0f7c06d00c203dc05e850d0a96130c0f785690f2a1da45728af50d6e39920f7c0bd0046115c2b18dbf08f203cc1ff845103f222ac45484ed006d047e05e86cb069503de011832f00da018405e854b01ee159c57a40f7817a1e5c3d98a5315ea0b1c6c0876480c301b428686cb017a008c0f78061128a008473380a901ee0c9403f811f067629e208fc0210f3e1e543b487930ea22314460850d099e3a4c2d085dd0d1e1a44262897116c202ec6b7837b07f21e9a07bcab50f6a0fcc5b040f58fbe119c11180f5127e03dc6cd406180da1b2c0118e670152)) (q (ReplayFast.packedGroup 6 0x27a438f8a8f150229f43988a82808b00f400b80070216000c0ff82d5008a057c2ab804d017a01444f4871f06c623a43ae89df13ba183c12f89e0808b042c0ff817103fa013402883a112ee014c4bf860d075100f600b8007007a01340ff8df91d720f9c275855706420b5471488a30dd60c0421b8029025e0a4201ec0d303fa001a011ce4901b9001e6f58f190046009400380a30f79001e01180250006001c1b18f191bd600f419c834515de268c7f08a0a807b008c0128003000e0d8c3ab8deb002e013416a8991007a011403389d311d228fa022c9d111d228f201ec2d5066e2c9c0448b2480473c644518757201237ac00b804d05aa12ec2ad8e7d0e16040437581b1086e034c4c881270a3a01dc01e8a4d052200a454981c5101e20cc31e80a504ad005e00080450046005c2ab8081064224446f590091dc22764532844500fd020601181fd0eae3804069404580020114011855703fa005c80487571c521fbc77081011cfa3ae44c6868f0d561a7400184ad18021faa022c02303fa0c2443d834e8047005c0228023000229a41908a5a808b000400b8045019e18dc373868f03020c240d080811dda1ab400140cf802e008c000897d01470cdc52d4023808a008c01240458002011400b80a3019e0c8419c8a6d14d2244403f85150f3e003c012879513b2156c35e830b1d9e1e0c53140cf83423c6404040a3808a068400b83090102028c06780e71bd62792073c36711d239f400140cf8302003c012854b0a1e3a1c74c856b02ae1e4439289571cde2772051c915001e3f5c4814081869e3b540128a5a808b005c0228335066e0c8419c897f11e225f44b989811bd614343d68960808b000400b80451e322942022c017008a02044be8345151902060128ed514bd011600b890f14b6003c28689d70f5a297200bc0451fda005c022855706720c8419b8243000e1d5c4518e2906ee263418086d2808b005c1908243008a0b5c31b8fef06023ee47cb80a31b1e033a022c01706720c8419b82431bd6001c3ab899111460ddc73e80450102325c1278cb1050e0fec5ef85e3189228fc06d895e819f37ac3ab88a30dee2b2c15440179e32001c3ab8377019e0d140d88e0102ea000c00b8025010231a40af89a2802f18dc00b80e3865a1b9a067c00706ee1d5c804824301a6197c0718025019e090c4c8892f164e2c942f18ff281c7402425d855b0a3a0534375843705ed033e31b86e7049a10cc06740d983021d3a00bc0170012083c109841f019a18e414940d39e320d3a05ec1ff06fd02e605e80b9048e092a067cda500e5031e1dd83bf095902f605c8be1048a2faa05ccbf1048e33c2040c2c5058e257203ac50f02fe1c1c640406d9cde01fa01cc30b0f2900de287817f12b500960018037133a000c03a80391e32140c2a5856b0f2a1da4012800f0102220c03689ea80eb000c2818037018e0c8401b8025020a003c2b280751fde18dc16b85b7066a0cdc1808561040609e44b04075801e009401b8e13020a159433a80cf00ea3072041c0030a06152c01b856b0f22255c0698039001e00940418fef0b6e0cdc4b74075866e080a012c045006e000c007800706c601d40128a0c80eb140c2a5856b1a6a1e42012c0030a06152c01b856b0f26036400383631e321e7438b87950ed21ca43c88e690072003c40c8815110602f44ff82c90342037405c89eb201200945028075030a052a06cc0030a06152c01b856b0f22255c01c80d30101011619b80448107003c4fe4045806e000c28180c7006e020c16e803900060114281854b0ad61e5435e800f02be176c80386e70c7e03645184045801e0b7400185030a9615ac3ca8769007225b44b7896106421d5402240838006140c01b80c70105034e30e80068107000c281854b006e15ac3ca86bd0072020c19a80d281b328bc0a289de81a7003c2a589fb121a05144fe4083801e258a01cc003010600dc0828003001e159406981a102be00e2069c00f068a034a06bcd650ad5034e19c896480730ce401c40c78a96303a041c99d006d01663ca86bd0f261ca43c8895702be05fc7b5892d196501160078a1712ce27640af839a807305d41018c70806f00e40018045006e013478c800706c62bb44914037808a00dc01c4045866e011401c8003009a3c6400383631c9a2bb447b40458072000c19b804d001e23bc0af8f191d32241a01bc04d006d00e60018039008a020c6b9879112ae39bc1a28f1900fe21a4436892315e62a44804812705ba2ba4573805914a1020e01c800f141a011401c800f018e24140018503001e283c40c881513d6402409382dd140a280c4eb80590105031e1a28045807201140018df51e320d8c0638e4d15da265a063cf19000602f600789ff1fce259201cc039066e000c6b9879112ae02f4737832100fd02f6001800f1ae61e5435e896d02be3c6419c807f086a290201cc337000602f46b9879112ae39bc01c8f191bce23da01cc0bd000635cc3c889571cde0ce478c800706c639340e887fd136a1ffc06a80e9135e26142e58473007226ac4e38237080a2b0411240bd8672000c0078f19000e0cd43ab8377132202f40af8e99196a0b1c4ec40bd92de2584044c5e302cd02060078a0e80cf178c44340598bc61e543a987930ea20e44712850500ce071c1d740399ae61e543a9879112ae) (ReplayFast.packedGroup 6 0x4142478885178a321c115425584a22bf40308105074d08ae75483a1045509465808251001e2802128c50d04a2384c57b4251994a0186000806102862bf2030c001049a003c50083691c9a26640308b010f3e1e444ab8fb701d20d5c57c40618d961aec0308c9a849f116c787424d80022492125c5490fd1054e70b84f302a501861958060849300042654247842a1a240654245865a2aec35d8e4e84470e2c111424196a201ac4dd417382e60c1a037c10500dd012e1ff8555009508fe2888f9a846b0004100406f80de1132115c175124a2bec57b8af50846167c2388c8880c30c940304165801e2dd2088c1650221088e22c8d568127003c599404f801e250a025c04b0b1a024a025c04b009d08864ab87910e6e1dd458e84d910a9087e2378b548437087410d80b6843b08744a1847700a1087623a84731289086e10d81bf088e088c5b041bf840606fc4a2421b80a22d7c223820283fb19640fe420384062d9c2358942840711fc233893e83ff1a6471941fd8e22119c5ad41f980a21c445b041f78bca346a0adc6bb004a2aec794843102b6190c57c8af702062bd202dc13f00b6007a0aec15d0a69039e00089c08043039c010400b80160082039c073004105b60b6802082c7058c01041efa01200820f5ccc90041079e62c802083933b84010411382260082066c0cd004107163178020836f0a3c01041b5851a00820d8c221004106b61418020834f0874010419f85b200820cec2d30041066e14d8020832f18f40104195852200820c5c2d1004102fe05f80208187030c01041858c7e00820bcc6a11c5105de0cd8ca680ab0154010405180022dca005c00b00a101560058054813b002c04e417180160d820b6c00b045505ae005854682d3002c21f4167801607aa0b2c00b053d058e005825681a3002c068415d80161ae20adc00b0e990556005843c82a7002c7dd414b8016079a0a2c00b191904fe0058ef0825f002c1e54127801623f2091c00b0b35048600585ec823f002c2f9411580162c2a089c00b1755042e00581968203002c2fd40f980163e8a07bc00b1bf503d60058e3a81df002c6d740ed8016360a066c00b1afd032e005859c803f002c00f40b7957235e44a1403180621e6a01ec6e7004f18dc0104025800221ca00ec001117900660008afe802f0acc009c00115f9002e000803d0706002c411800f117e19e40d6816d10ed002e00b803d0016004c0d682ce8027004c01e400b807a1f8400580139cce21da005c00b118e00f42ad8017019606b440388ab004a22fa005c385004e0e1c173800b0b2a0064140400b801600641e480cd007a007400980210c6e00e407a82d31a9e33ba04ac5171115005e01e855b0202005c4674069850200e202cc3630de61b1c08b403d8002009c005838500b222bc2ae806907aa03bc2418db30c7e00f47b74069917e003c433405991760164463854f002e233c28380270706002c25e801d070a01a403a88bf08e6003c2b488230f22255c43b8e6f11320ae40b98807040a176c2c840758aae31ca034c8c7002e233c1c1858f0b0e18145ea88aa80b3009c1c18387070a0f2417387a1115e02543f0885b115500f62bd8133024609f200bc001002e009c02c8487096e005c0138059090e00f413e80d5070a07e445f88c7104601a442e87a902f622ac23c828a80b30e0c1b68059117e00f446388af117611cc1f2879112ae003c411838306da22ec2818df506c624e472a88990e8e201a034c8bf104615c44034059802e009c24884b6807b100400bc00100b222fc07680b70016004c00b8075012601a40008027070622cc2478f3d115622bc39e803c81db00043f040919452008203ac027070609a202cc0590002003c411405980d2143c00b800107061f841b683c9117622bc02c8aea80d3000405b8806802f000405b880700021f8400b81570706057c45d882910ed005e009800b016e005c0488001118e21040348074802f000405b8027001612f41c2801301da017404985250c06005c22b8489117e197428785690f2a1af40d3817b030213fc35f889881db000446381b500eb03b445f865d001e01d441140ed800202dc0138383001600743538c4302e622ac5e5847d0e7a120c5e640b7800203dc70087470cba03b401386bb1e5202da076c0f71c0203b2000c001004103de0d9885c81eb0a5c01040ef804e0e0c1c3811481db003c45f40b78fc2231c45f882302822262041c4291b2100e614c8020804b00e413a4021816e03b401080831e32009419c81b081db2a7404183390041020e0768083016e2a72076c083001e27ac0108f1901062a441e38aa10107008405b80ed15c239f404140ed816e285401080ed155a170c4fc86b70e9615e2076c0211cfa0092075c6b71261033e06780a18d8e1bc4050851d014617542ad86eb0e163eba073c55b1841034e00788bc819f399c1958872817b11ac2328b56814b003c57e40a38a3a12ec36487450b9e1bc2044c2c703ed02066d38729196637b41aa407788de17943af4007800e3952033c08d17e5014e2a780db073a0e7c61940518ab62ff2026c51d1b8e1d8458c8614808b145474b4011802203e411f403d80d6126a00bc38507060fa2003c17f0e6a1af42c240018002005c00381ff1c02005c003810b000607fc01e804503fa155c02680511302)))) (q (q (q (ReplayFast.packedGroup 6 0x13c09a811103de000405e88170c46155c754803f095a3e242bd84eb09de1bcc37881d90c86150c0358409001a2fea09ac001100607bc3fa88ac82233aa477d80031c52205c2d9816301f21a7449540ed9c52205c2d980e31cfa3cac79e870b004a07d408840e38286000407681650012038a07ece7d004a052a076c00f000200fc2888efb1c2622f45998b5f02961adc5b68afd0c62009c01e868f0d3a12ac1a08da70f8604d453b819d1a2a19fa05fc00104ad02c60c5819a812f03cc05f8407016100fe00080ed012e24ec01f82b3136d00fe0008af5000203b407e8b530d5a00fa07ec00102be142407e8d2b143103f600080ed1df603f471440978002025c50c810501da22a410585571df638a43758ea916561a3c4db81811dda2d4c79e800b02c6061432a84ac8417050c076411182c6061407c84ac812f000407688a90aae38a437585b30c4607bc5a7814715ea025c093869d01f22d5c616802f165503f63478c01165503b60008241143203b407e8b590f3e1e440888b2b0d8e255c7db80e9012e2bd4179800111521bc407c86ab032e1b9a088c00101da090450c80fd078e2d6207ec00101fa26dc00082410b8a286207ec001067e2bd2076c00116a9025e0008b5080df000410540298002025c4ba8029042a0c9452940298002025c4ba806f0052276c53b854b107a39bc1b58aed12ae29d43c8856d0ad61e7c2858a7b14de044453c824b08fe29c40608912812f0004037802913b63f7453b406f800207bc12e827914f2000c53d80fd0c1a01bc04b8e7d14a5025e0008a6f14e211bc53a838b1c520e843478d5506521244539406f8002097453781ef14e203b4489806f14ea38a440b868f0c461fe2037c001000601bc73e80cf069501be00085170aa6244c0f780ed0006097413c860d14f603f40378097029a2f0a13cc001107a049c0008a5284bb00040f78a710aae205c5e28c730b02188c53c8a7306b2244a120c00104b9038e01380e280d70004035824109ae26e210ac00114c105ce000800f16bd006e0008dbe8013000410a80090036083c01288cb067e1a8c73e817284ef194c13ac655028909ae7b587330e52369c65982698822071c264407780023b545b6833f137e01dc19e8a7684cf00041ba425f8166066a12ec00f16a9095e0078b6684ab14942f88dde84a7063400f40a39cce028c1a540838002020a128c6d90dcd091634786ad0f6a2dc20b5c001102e013c0b5867305f505ae00087df02d6205a11fc365012508f60078af91402087e10b8c7a825f147480b812e8067099c0194219801e0142101c50d05d507ce54481cd8a7a271a065c69b0d52032a0dfc1bf040601420ddc473043d066600789be82f312ec5244155801e1342084ca2108e6286a07ac061003103b61fe8912812b117c04a40ad803e02b451540a38d521a6c05180ca80d3182471e8068817b02f45b4847d16a1031e30b80f4809f03b40278ea9018d03b60278e290d5a2492063c7e7015e0664714868f020e1dec4ab8c01126a3bec6f38908815f250c0cc804f1fba242201fc6e7047a212401f81851f3d024617980cc80d3160c034408380c200640418af90aa6024476c892508d63a9c6c98a0115ee02562a880bb06f20dcc0ab8767072502460bc8b0115ea020c57c80250a2e154c0308ea70aea13e45008925095a0e3c57285530e16028c07686ea810707ec49283811402018400c81791602025457b84770aa202ec04880830cf2293c1c4868f015e073457a85111a8e08fc36687350ed61ec41d584e50f9210643c48dbb07ea0f62057cb0100c200642ec85a70bc61fdc52940918d6e033c572408383f6249404a8af701760e045008061003211dc0ab85931db5015618186dc8053003c53b4003800200a40018e290d1e024417481790d460912014c817015e00a429080910aae15d40018083095a0864714869700aa37fc0638179063e0fbc6da81bb0d46000434782011df607ca057c5210d760a8c71482190d2e0552014c0290a42155c2ba8109032a02bc2108250815f186c05742518a8a2aea084c5571daa14842ba8e290006086404881090db207bc55d8697019a2acc25685cf07dd00a60ad85310a4238a410c84fd097e1aec15180f90ba2138425d862300021a3c0c286a300520916198834703e7266457d8c0115c900a671486a3000614dc6da800103e63aa40dd802904a507ce1a4887d0401000e29081f31c521a3c048855710f605e46fa84b711c22f74078849100060cc41ba40039bea0d8c001822d048a04dc12884c08007039c0018975137226dc2d489ba84a323a40248b64848b23a450d8a1900ee276a116ca2301ce23a45b7421984320092048c52101220094122422b812201820d7c33f00c1066600088f882b7056c18085370dd1056e274815b045a14dc375415b8b322e62001c003137904663f18c1a80c300040308afd02b60662030c1990a42018457c848f1f1101865e2806101be221457b80bb15ea0a543b887790ea21c5c64c838908462bec795867902ae04641bc899903e228020ccc199140201841158af901be094457e888515ee117c05d837306f206bc387876702ae017408d8c99058a0e24529867915f60e64211419980c208ac57c80df04a22bf44428af7178a3aa457a8999052a01ac0cc87788457094457e825500c2) (ReplayFast.packedGroup 6 0x14fc01e406b8a721baa025c44704ee3742021c64d0c92051401e40078002010c4a3804b000e28940b284a30009001e0008007016e03a402584570086251c038864516ee129c252849f012a00fc035854b0a16112414a40718002001c05b80e90096115c021894700c2025425184a7093a00fc5bb806b03463e3c0248eb3166e270c3d7832f011200a2030c54b03861e2426e84e513ea15a2025c001000e02dc02189470096155c7c4857b0b0213bc0fa803f028628941d68b7708c631ea025c001000e02dc04a8165144a03a40258b371cde08840358e1300c22dda025c001000e02dc0b28a2501d20254025806b1c262ddc233864500e215c45b880cf138501c62818d731ec21e442728f768097001c05b80e904423eda003c0010086251c0038491012e026451283191386379c3998da7140e041a003c001000e025404b8099144a140c49c8b3700e2012c04d803f00d638940af8b01064a270a038c001012a001c04c8a25012e140c5bb80b9007e03041f2836903ca060c3c889571f6e0394070854f042e1e543a98043128e232446680c302c21bec38481eb00d60e2c03885048187000404b8095160202e401f8e25048a374403540c187ca1e5435e87931b4e140c2a7817f0fda15c41aa858505560aec1e780d68173000404a80070132289404b850312722cdc021894706d200041dc87ed060a270c06a81cd0571025e0008099144a010c4a388cb16e2025c01f804b16ee030404a806101722cda030c0010086251c1b58060818300040218947012e00fc2468f3d16e102e624683b9010a1b1c0b840858a3202147c0409780022dc40038099144a010c4a38097138607ec04a850b1272033c59b40978002001c04c8a25012e16ec04a40978002010c16d8946800f000404c8a250086251c04b803f018230bc5bb846f00d6001c1708b70800f0004021894707c2270c1b48e55000e1ccc1e680b88183000404b803f012a11b4285847900d62ddc04dc0010132289402189471a961e444ab8d4907fe2c5204bc00108ae02645128043128e0ee40258b7701360254239806b1b36111c06a85711386025c293808b025a1e441f585c712ae16bc7378607065e2cda04dc00108ae02645128043128e3cf45b8854f018231cc29c8555138e01ac04d80d51386142413540c18002115c79e8b710a3e0264512804b16ee0ee40218947010a3c441f585d907120e5c03585571db2270c0bf815f0a120d543e6877b0f02104c4ab87b31ed6073c1558666817b00c467240998002010c4a3819102c9012e0258bc50129012e000834d0086251c465826101aa15c44e1812d0bee048a021c0010086025404c804b08fe11d423d8b7700d60df401f404b8002010c0b28a25012a012c0008099008605940828207017a01ac2408cd0817b00040218165144a02542a580db0e5e026439f80bb13863fe408d8b77058a09c401440998002010c0b28a2501b604141038095016e03fc234852b189a19145bb8099092e01ac7528221055a074204cc001008605945128095009716ac01f40438002010c5bb804b016e074c0358099144a364c00240b99b4e0d5204cc00100862ddc02580b703a601ac6c98099007d012e000804316ee02e4512804b088a01aa025c001020a012c05c814f040102e605c8105009600146c9806b0176367400080051b260ee4244851f034a077c0ed8b9718623c043638365166d02e6000804316ee11dc23e806b1b2600fa021c0010096041405c8a250086110205cc001009607c44e18bc50002221403580bb007e1fd45b88f3d091e02dc06f82f10255012e02580b9016d012e0008105017a01ac44285551dfe120c5bb8577007e012c4e1847d17a502f600080bb017a123c5bf8b71061a27bc01f40bd800202ec205810516ee11dc05e851f134e12241dc8539182e069422740bd8176000401f840b1e5630745b883a31fd102e60008105017201ac44285551dfe2ddc3908e83007e191408e89c2817300040e9814316ed02de0008b6a812f00044658159049635cc1a1894700d62dc4060803e812b00045ba406b80022d8a021c001110a2d8c2a8848f09422dac01f809500862dc2034c461007d018600088cb1e3e255c3c8834304963934576803f16c6270c0608b7080b7000461788b1024e0182021c0bb06e60e2c3b38c54801b0cec0144005800200340028e7d01490016071800d0086001402d81ef02e5016e00080b708160e84259805b1aad010e07186cb0086003401f82190bc207bc00083a11ab2016e007848a808730ec64240058002038c00681650012086455d864303de010c329865501a200140da8015067a029200ac0011df600a44518155058e341a002c001001a059455d80e30c8607bc021865300121954068821901e61aec07b816d05f205cc0dd8efb00b6363c1428453002a098c17a833d0052001405c405b81e6025c02d80b3018604fc0f18125026614bc63182a11a61016e000800d01c6086477d803f032a062c01488a302aa01a40fb4043800202fc10c803f074205cc254810d04462db2006c00101da38a440b85b301c6000c2ab8ea91df600340fa8191035235446fc87ef038a3e1c27584ed09e208cc10686571c2e1abc2e884090a8607040f0804302a60d42021ce1700b6030c0d883030085003600080031d5203b40be80e3007e)) (q (ReplayFast.packedGroup 6 0x3acc06284d907561e4c6d387510212152c02385d901f60e243bb824f0c463b5437384c10d1e071c763404784961e5c3d9866d058e0d1c0144041811600ac096848d0bb201040038f5704aa00a411d8b228083058412587950ed21434267402b808e00ac2ab81ef02b2160403a804f03a60432015c0470402024c2a580b7004204341dc804102b2092c23987930f2e1d443d98049009e087424680e30a4e022c09683eb0bb20e2400f802b01aa08dc4e3864307ea19b433284190586188c12f402b812602dc100804102b20124027821d01c611cc18283631bea00aa024c0db045101061008093016e0084086804703d6366c02780d508fe0102023c03f000a02dc023804f01b611f4024804104010126023804f000a02dc0b881ef018e05641b182e4808f001405b8171008e155c0f78e29102e056427c8163038a038c02480d304ea0432023c005016e080410e80e3008e00ae0158006808f0cfc06940398bb2178401c81f680830c140e5805880570084086802b0bb2178401cc12d007d00ae010810d0056034a010c4670c8a0082015c79f0f22255c286854b03d607d4239833b005200ac163864301ad00ae19f80071cce196405481cb185a045c2a785071a962bb43c8895703a2073c06a80db01d2139c027810d046e021c01f402181d2018200fc021008216f40ad8ab31b8604e401586eb1b821a6c733804d041e07140da81b7019a04041dd8039139e29347a380af003e096405380ab0bad00e66e0869b041e033428c83bb036600d636284fe8067399c041402b808216f409c84cd0dd1008601a8021005616f45598dc30272399c047804c8057008401a802b099a16e47a181391b96023c1f18e671ca2009401981c5014500ce04580731cce0094728807d0066011c01c80a1036100e625d812f031a02b401c40478116399c01284bb00fa06a40a680ef00bd00ce047808b178a13da015c0210dce138c0dc8a4e804300d4031802b0042011c37386a101c100860158035006600841368072804300d404680210749017e2178038808f00d40318d4f005700d40cb84e302721bfc28983dd07be00d40cb813909c600cc02f8047099a3cf40e28025019616fc35083c50a3212ec07084df0486023413681770306325463881350056335a023c0250192146471a8025032e071426f804702b9032608988650c82042a019c0350b7a2acc09c80c900650676697835b1a9903be0ea80ee82d723cc0cc401b80362c1c09940ef83ae0764077414b83f2119c22e814e827f271c00dc03f003611bc0a7403b8ab6157401d80628087010c003413d8a12391a09accb519a2198c66b413383fa053c22e81048223160401f410383320262064c301037902be09e80c9009f04d4363804f0266067405780c71c52205c1b185b3185a06ec22b824d05e603e4088810309ca31ea09ac0af009e067411140af815e04d419f824c826b001c09a8325049904d609f804f0f3e1e444ab81331cde052a095c1a704e5040e0b5812b1a4e300c01f8d93026901c6103814f026a11fc0a9406980da04aa021c06d00d21b1c3788f29034a010c07a406980da050c363806d0de2190c77d805901fa384c03481e5018206540818071007d07960368e1301fa3bec02c80690d8e079410b801d00e1079621c81e503d101a63638161029e0ed410b8069043d085e0368565045a152c286821702da03a47b48fb6842f01b42b2822d0a96143410b8220845b19443cc83b90a7a0ae40fb422180da06940384217963a1e443c9819f9d66116c0748d0d10aa1b5c21d4097800a01b46dc809500e3129407a8631033e009c038868280db085c02882190172087411080970f3e1e444ab822d0de61b1c036422d842e014410c80b9043a088404b879f0f22255c07383631e3e01fc19280f484433b546fa822102dd08760d08e4d03ee0d8c6fa8006842f07bc1048557043a13e42c080b901ce031c1b18e5500321ccc73e8da702de085c1aa422384ce031e40b8e290b661bcc06386f48417082c35680f48443000c028836315da01fc19980e6843b37cc002421b98fa39fc1c5815f01d90006000823e8147000405142178002107210ac00104790426000810882ab00040aa419980020662105c0010459013e000804e815f000405740938002024a104c0011185029600080a483f300040fc4207800208720fec00103f906fe00081be840b000410d405980020162100c001166507ee000885683ef000416741f5800234020f8c00111590796000855883c7000426a41e1800210920efc0010929076e0008442839b000426841c3800210b2078c00101e1045e00081168383000424241bb80020bea0d8c00113cd06a60008206834b000445841a3800229da0cec0010fbd0656000882083230004102418580020d220c1c001041105c6000889482db00045ad416580022bda0b0c001143505660008b2c82a700045b0414f80022d7a0a5c001126904fe0008942826b000449e413380022422095c0011289049e0008af8824b00045b44123800226ea08ec00114390446000893e821b0004597410580022d9a07fc00116d903b600089b881cb00044df40e3800226a2070c00106a5034e0008ae4818700044cc40c18002288205cc001144502de0008a10813700045004099800225a204bc00116ed025600080d280e3) (ReplayFast.packedGroup 6 0xcc000400b9c52147c6fc84bb0d5a0094063800b03ba0eec01a400d801a013c000802b002a000c00d8e291d521ab4061401b800e145c2ab82c9029202d401f87b11c52205c7c48c730d5a188c22b87d3024d0056000802b002a005e0c081a11c52000c3478eed02f90056000800d009e001475481ef102e03b403a862306b2048a006c0010dc60012000c02b0cb2005c04a8015000a0004006803b0062003c0728181000e14540028499012a35dc3e187cb1b4e1c8c08380ff0a3230dc1ca8e3302ae06ac02e811f1d6900360008017000a0054003800f00560034072818100ca03fc01d8eec801b00ac00b800f002a001c0028001009e00341b2801b003f0104014401b808e1d0c3b48022801b035406f8d9b017d000600b8015000e003c015800d0f5e1edc3d88e690e461da400d81990002010406e81a280370014003800f0091003600b80050036190c32280bf054a005c00d8645017e190c0b98005078a0054003800f012a00ac32c804f00e20b2405d800d0986146400f80e500de24a4014855b029a02d460882650ed609bc01681190835007e002818f097614641dc80350015003600b8173009e0b2432c807100360054003800f005603fc009802f003e0034337402f809e003c06c80e4803f196c311801702e6013c05d82c90cb201c43218645017e00ac00a800f000e03fc28380050772007c0358454803f035400386b702363e4c389401b802e001400a8007001e00ac32c801f0f961c8c00d804f00e20b243368049033200bc0524049886a381c0ab80ff0e4a004a00dc01f0f961c8c3e18da7002e0014007809500560134347804901ca041c00d80ff01e60ee4583848d00aa12ec28c8085046e1bbc0b4404d803e1f047598e69002e05cc0078057020a04cc0269000803704cc00f87c11d66005c0b9800f020a3c8427290011cd200ac00a80070d6e068400d80010625006e00b8005002a08bc0aa82a7011a19b42ec801b09bd013606a8015000e005c015800105f21b9c02686230afe0a9c3354057800a03cc11289c680ab03cc4e38541009a123458383b9001e02540b380851c0e03fa00fc017000a00ac00a80070cb2007c038813301e6271c2a0804d1aee1a3c112404d833207b40b5401f802e0054003800f0056007c2f18029009a1b9c3478d7700820662026c015000e007c2f180290bb2005c002800f012a00ac32c86230cd60b24027808d009203946bb868f014a006c0b182250ba21d2426d4049800a0254018c09d014900be00a8007001b178c006401f802e0054003800f00561964447866d0332077c19d80a48037062c0954015802e005419e80a4802b006c00b865909ee005200dc01700360cfc052401b9daa005c00780e500360414322800501fe007c22b849902e600bc0468603006203ec1d58f210ee2369c083868f042100c61fb854f07122acc1aa87810eda1ddc20b80b30c4602c2017c017001e039407f815f020a19140028525005e15bc11c8057111a2e72017c017001e0554072802f01fe057c00285250d7631e402a8184803f005c00780e501fe057c2a7802b0302006c002801f00620124017c0050be2196401740498a4a28d41f4805d071204f2018c155001e196407280ff02be001429286bb06360eec63c817500aa00be55d84db04a1007e0158017001e039407f8181000a02346e7838904b5006e00285250d76003c04a80f3091a0ee43a48f57046e07cc29c81550ade063c2a680bd01ca00c407f815f18f1005e015801f06d607bc00b854b0282174c0108e4d15da013c01f8e6f12ae1e44125879f0ada352c076816d026e07c40038457003614041dc84bb010a1aec27f8cb704a5005e0f7802b003e0dac0c48659003a053c0178c03009e041400b81a303be073442880071576228c68386530caa03dc1128ca3025204ec09f8d16802f00ac00f818906d607bc0a78c03020a00bc027801703ee001c7ab803f00ee004a00bc02b003e07bc0a7802f009e0cec00b4047846210341608643088e0412020c33b002500ee3478dd0803f07bc060854b005619640b0824b0f3a1c5c00f804f0352078c15f822700ba035401d802909ee266c0878a47174a001c0a880568077030432c801f03c60584125879d0e2e013c15f805d03c206a43c98751021201040038cd10966054430183d70712106c31186eb00763072020c1610182196400f81e3009e089c0f081a904961e5c3d981090056010401f84b30e4e32bc60b82b7035a32a2020c09b0182058412587950d7a010419d8098808310d470381570e4a130200fc0c102c20424015801f013206442a580410052266c74c800702be3b54260404184961e5435e809b03021da43c987510f223acc2a5818b034e010401f808d008e04741fb8ad103ce0354057827f1a9e3f642604047807e062c1218f57160e123403d800700ce32bc6488e07111e02cc330802d0835010612587950ed2312c19e8006803f0304084854b0056007c02386431576001c4cd80410051011e0b0803f04961e5c3d9802b011200a401f816104961e543b4834701d6001a020c33b0135007e060816104961e543b487930ea21e4475981090a9600ac293808b0082047432280c502620eac26c8047000e266c014818b003e40641f7401f87121ddc12780b30c46007c0cd40478c8a0584060824b0f22))) (q (q (ReplayFast.packedGroup 5 0x19641158042801b05cc0b0400b8006001c00584390002155c0068029102e3bec00a86230c8a117416385e30cd21ebc7598ad119c604440ed400d8016000400680158aae072440b8efb00d2188c0a380b8801b155c001800b0872000432c86450d8e38a440b8dd31df616cc31181c50382083432b85cf001a02a435784d7007e0cec078400d862e36da005c1ef028600040a985571df6058400280ed01e205fc693803e800b0004714868f1df6016400180070a46033c1248f890152013c22b85070592014a000c00d0286005400c80010a96003400280070a1a15ac3ca87691d261a3c01e400584560032000c00b008200540608001012e013c0068e1302e602ec00280df087207344518c23013e314a00ac015001a002c00b81af000e214400f4017800a03a40c4800d001638240d78006802b0034002800b0402152c0d780070f3e1e443c9819f1c260562008c1a919d500360028439000201a4036807f01be00340288219037e1f5405c400d800201fc0018007001600344288029067603d2006c00100163aa405c400580220004006800b000a00fc09284890a4e3e22008c001001a01fc0368069000a00fc0288219017206a406d818906d631445768e09060a05bc0038071040a100c0ff8010801b0034002803f002a1e8429c80170036025408a401b832a045200cc093016d005e005827100521e84203853d04c203546d48007069a149c0e5885102e20804704817b1e021b04090812d10c10056006800b020a02fc086811d035e39bc6b88006801b006c002c00b001a0f140008143000a01a403f80b901b60dac2e487331b4e00640a1800303de38a473381530d1e12ac054400d8016000400685110a16001c0d78050801b0f140028001002a04140068050802b0f140028001002a01fc006810c802b152c1e28005000215ac3c889571cde02e408e800d8ca207ea005c001001a0054011807f01ce001400580168047003400a8bc50009006e5e2803e802b00340008219001e0664049818101fa009c373878d01fd00360068003001a0004115806901ce02e401b8050801b001c006801503ee013c06d801b01c615c4100401b800e07dc02780db031239bc704873501ca1af40248feb007d00560068007000202dc05c80c10132009c7428f44801b00042ab800d039202e2006c001001a050c03f400d80020dac0a1820b1c5100060158001001a005400d802305661964054854f000e1adc016803f0bc207bc714868f043500b62ab80f0804700ac006800104ce013c011836b05ca031c0f781f080470654063401b8006000200ac001002a000c0034015802a1b2c73e84de802b) (ReplayFast.packedGroup 4 0x37d455d800906c6194c32a8e4d01a20244061400f801600040078123064a049a007c00b0006041400c8571043a076a002c3250001000e0058005001e000c00280190002050c104806d046a03d440b87ef0caa0242001c00500021b1c00181930a4600440a182091c52205c7c486f1032e071432a8cc1028a05e2008c0050016003e02d8124800b196400086c70006155c0f78e29102e188c0cb81c50de2003c0c98523019e3e24054800500ea330401f8d85097e0042002c00f0cb2006400580050239003e00086c70de2205c0e281970c4638a434781ef0aae19640018019001603c401f8d85001e0bcc35680a9002204740b681230c7612aa008c0f9042600440f8400f800600642ab80f1007e19646c280010d8e1bc440b81c5032e188c71481ef004a05e421b800f0caa032c05481650023000c00385e10d1e11bc00882bd009d004632a8491048e0672007c1270017003c02780df001610e400c8010801f0054036801708ce003c01081ef02c21914005824b0f2a1da4098843900021b1c2a5801b064e016410a401b80da003c003801b0206011401483230135006e192809a802f005c00ccefb0001005e0058017000e000406081f7064a004a00bc00b0002005c19380a4802f002c06080010d7e005421c81ef029e052c0f440158002)) (q (ReplayFast.packedGroup 3 0x157c005811d000a06440818e110a1e1e4c3948da7000e39f426083551966374400681c303c2020420a8269160e12341af8ccf174e32a2003c003003200040608005020638443c98da70d1e1ab408384c08003000c0008013000a0022000c00900020ccc0078011009e00043638f2900d2000c003879f00721e444ab8369039e139c10140118002002400c80db0666001c3cf879112ae01640e840098006002400381f7009e061c0018009000e07dc02780e50026000436380db1ed61cdc38a8003003a003c7948051055e01e401f804b029d00260078009000600740008abb0ca61954068809100250026365800f0002) (ReplayFast.packedGroup 0 0x400c809b0006006400080c10a96))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29424 : (runProg 6 (evenMask 217) (s29424,get4 s29424 0) p29424).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [40] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6263 := (m.poolC false [15, 30] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 30] [46] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h87 h92 h93 h126 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s29424 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4081 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z824 u78 78),(R (R Z5237 u26 26) u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1924 109),(R Z6885 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2673⟩,⟨⟨Z178,(R Z4448 u26 26),Z178,Z178⟩,⟨(R (R Z1094 u87 87) u93 93),Z5394,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2076,(R (R Z7237 u64 64) u128 128),Z2076,Z2076⟩,Z2889⟩,⟨⟨(R Z351 u87 87),Z4747,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u92 Z1348 92),(R (R Z5614 u26 26) u32 32),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2242,Z7501,Z2242,Z2242⟩,Z3327⟩,⟨⟨(R u43 Z522 43),Z4949,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5802,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2506 113),Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4214 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5272 u32 32),Z926,Z926⟩,⟨Z1972,Z6954,Z1972,Z1972⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z225 65),Z4496,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1151 23),(R (R Z5440 u22 22) u26 26),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2092,(R Z7317 u16 16),Z2092,Z2092⟩,(R u126 Z2984 126)⟩,⟨⟨Z380,(R Z4810 u22 22),Z380,Z380⟩,⟨(R u92 Z1440 92),(R Z5639 u26 26),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2274 107),Z7580,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3436⟩,⟨⟨Z565,(R Z4985 u26 26),Z565,Z565⟩,⟨Z1778,(R Z6241 u16 16),Z1778,Z1778⟩,(R u49 Z2524 49),Z3773⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4276 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z988 u87 87),Z5307,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2020,(R (R Z7035 u64 64) u128 128),Z2020,Z2020⟩,Z2783⟩,⟨⟨Z277,(R Z4573 u32 32),Z277,Z277⟩,⟨(R u23 Z1173 23),(R Z5473 u22 22),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7372 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u127 (R u107 Z3037 107) 127)⟩,⟨⟨Z402,(R Z4862 u32 32),Z402,Z402⟩,⟨(R u92 Z1456 92),Z5687,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u109 Z2326 109),(R (R Z7681 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3536⟩,⟨⟨(R u109 Z657 109),(R Z5017 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1828 107),Z6725,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2576 49),Z3858⟩⟩,⟨⟨⟨Z147,(R Z4348 u22 22),Z147,Z147⟩,⟨(R u92 Z1024 92),(R Z5353 u32 32),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2054,Z7160,Z2054,Z2054⟩,Z2853⟩,⟨⟨(R u23 Z314 23),Z4656,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1247,(R Z5500 u22 22),Z1247,Z1247⟩,⟨(R u43 Z2219 43),Z7400,(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u14 Z477 14),Z4921,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R u29 Z1477 29),(R Z5764 u32 32),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7841 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3654⟩,⟨⟨Z764,Z5201,Z764,Z764⟩,⟨Z1877,(R (R Z6792 u64 64) u128 128),Z1877,Z1877⟩,Z2645,(R Z4012 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z828,(R Z5241 u26 26),Z828,Z828⟩,⟨Z1939,Z6906,Z1939,Z1939⟩,Z2677⟩,⟨⟨Z184,(R Z4452 u26 26),Z184,Z184⟩,⟨Z1128,Z5405,Z1128,Z1128⟩,⟨Z2080,Z7272,Z2080,Z2080⟩,(R u113 Z2928 113)⟩,⟨⟨Z356,(R Z4774 u32 32),Z356,Z356⟩,⟨Z1360,(R Z5620 u26 26),Z1360,Z1360⟩,⟨(R u43 Z2246 43),Z7514,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3351⟩,⟨⟨(R u43 Z531 43),(R Z4957 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1731,Z5839,Z1731,Z1731⟩,(R u113 Z2510 113),Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4228,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5281,Z932,Z932⟩,⟨Z1985,Z6974,Z1985,Z1985⟩,(R (R Z2759 u22 22) u62 62)⟩,⟨⟨(R u65 Z232 65),(R Z4554 u32 32),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1155 23),(R Z5447 u22 22),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2096,(R Z7326 u16 16),Z2096,Z2096⟩,(R u126 Z2989 126)⟩,⟨⟨Z387,(R Z4830 u26 26),Z387,Z387⟩,⟨(R u92 Z1444 92),(R Z5647 u26 26),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u107 Z2278 107),(R (R Z7587 u64 64) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3452⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4992 u32 32),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1782,(R Z6261 u16 16),Z1782,Z1782⟩,(R u49 Z2532 49),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4300,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R Z5318 u22 22),Z993,Z993⟩,⟨Z2038,(R Z7056 u16 16),Z2038,Z2038⟩,(R u127 Z2815 127)⟩,⟨⟨Z292,(R Z4577 u32 32),Z292,Z292⟩,⟨(R u23 Z1211 23),(R Z5477 u22 22),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2177,(R Z7378 u16 16),Z2177,Z2177⟩,(R u107 Z3045 107)⟩,⟨⟨(R u1 Z414 1),Z4868,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1460 92),Z5695,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u45 Z2331 45),(R (R Z7711 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3572⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z5036,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1844,Z6756,Z1844,Z1844⟩,(R u113 Z2603 113),Z3862⟩⟩,⟨⟨⟨Z158,(R Z4421 u26 26),Z158,Z158⟩,⟨(R u92 Z1030 92),Z5358,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2058,(R Z7176 u16 16),Z2058,Z2058⟩,Z2863⟩,⟨⟨(R u23 Z320 23),Z4696,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R Z1252 u87 87),(R Z5590 u26 26),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2225 43),Z7412,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R (R u126 (R (R Z3207 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z499,(R Z4927 u32 32),Z499,Z499⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5770 u32 32),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,(R Z2457 u16 16),Z3672⟩,⟨⟨(R Z775 u111 111),Z5205,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1884,Z6803,Z1884,Z1884⟩,Z2651,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4192,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z5248 u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R Z6920 u16 16),Z1956,Z1956⟩,Z2681⟩,⟨⟨Z188,(R Z4460 u26 26),Z188,Z188⟩,⟨(R Z1142 u94 94),(R (R Z5431 u22 22) u26 26),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2084,(R Z7301 u16 16),Z2084,Z2084⟩,Z2949⟩,⟨⟨Z363,Z4787,Z363,Z363⟩,⟨(R Z1384 u28 28),(R Z5627 u26 26),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2250 43),(R (R Z7545 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3393⟩,⟨⟨(R u107 Z547 107),(R Z4961 u22 22),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1755,Z5857,Z1755,Z1755⟩,(R u113 Z2514 113),Z3758⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4244,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z941 23),Z5289,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1992,Z7010,Z1992,Z1992⟩,(R u126 Z2771 126)⟩,⟨⟨Z244,(R Z4562 u32 32),Z244,Z244⟩,⟨(R u23 Z1159 23),(R Z5451 u22 22),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2100,(R Z7338 u16 16),Z2100,Z2100⟩,Z2999⟩,⟨⟨Z393,(R Z4834 u26 26),Z393,Z393⟩,⟨(R u92 Z1448 92),(R Z5666 u32 32),(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u45 Z2307 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3460⟩,⟨⟨(R u92 Z594 92),Z4996,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u43 Z1793 43),Z6461,(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u113 Z2552 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4329 u22 22) u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1001,(R Z5340 u26 26),Z1001,Z1001⟩,⟨(R Z2046 u111 111),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R u127 Z2821 127)⟩,⟨⟨(R Z298 u78 78),Z4592,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1239,(R Z5484 u22 22),Z1239,Z1239⟩,⟨Z2203,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2203,Z2203⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4877,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1464 92),(R Z5754 u32 32),(R u92 Z1464 92),(R u92 Z1464 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7726 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3613⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5047,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1858,(R Z6771 u16 16),Z1858,Z1858⟩,(R u113 Z2614 113),Z3875⟩⟩,⟨⟨⟨Z162,(R (R Z4429 u26 26) u32 32),Z162,Z162⟩,⟨(R u92 Z1035 92),(R Z5374 u32 32),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2062,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2062,Z2062⟩,Z2867⟩,⟨⟨Z333,Z4735,Z333,Z333⟩,⟨(R u29 Z1267 29),(R Z5594 u26 26),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u107 Z2230 107),(R (R Z7433 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z506 u78 78),(R Z4937 u22 22),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u127 Z1608 127),(R Z5776 u32 32),(R u127 Z1608 127),(R u127 Z1608 127)⟩,Z2476,Z3682⟩,⟨⟨Z810,(R Z5213 u22 22),Z810,Z810⟩,⟨Z1888,(R (R Z6828 u64 64) u128 128),Z1888,Z1888⟩,Z2662,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4203 u26 26),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z906 u22 22),(R Z5268 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1965,(R Z6927 u16 16),Z1965,Z1965⟩,(R u113 Z2713 113)⟩,⟨⟨Z193,(R Z4476 u32 32),Z193,Z193⟩,⟨(R Z1146 u94 94),(R (R Z5436 u22 22) u26 26),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2088,(R Z7309 u16 16),Z2088,Z2088⟩,Z2975⟩,⟨⟨(R Z375 u16 16),(R Z4801 u22 22),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1394 92),(R Z5633 u26 26),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2270 107),Z7558,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3405⟩,⟨⟨(R u107 Z556 107),(R (R Z4981 u26 26) u32 32),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1771,(R (R Z6098 u64 64) u128 128),Z1771,Z1771⟩,(R u113 Z2518 113),Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4268,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z983 u87 87),Z5299,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1996,Z7016,Z1996,Z1996⟩,Z2776⟩,⟨⟨(R u14 Z258 14),(R Z4567 u32 32),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1167 23),(R (R Z5467 u22 22) u32 32),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7348 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3028 107)⟩,⟨⟨Z398,Z4845,Z398,Z398⟩,⟨(R u92 Z1452 92),Z5674,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u109 Z2315 109),Z7662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465⟩,⟨⟨(R u92 Z605 92),(R Z5013 u32 32),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u107 Z1815 107),(R (R Z6490 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2556 113),Z3842⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4336 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1017 92),(R Z5346 u26 26),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2050,(R (R Z7127 u64 64) u128 128),Z2050,Z2050⟩,Z2840⟩,⟨⟨(R u23 Z306 23),Z4628,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨Z1243,(R Z5494 u22 22),Z1243,Z1243⟩,⟨(R u43 Z2212 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u92 Z3093 92)⟩,⟨⟨(R u14 Z460 14),Z4889,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u30 (R u29 Z1470 29) 30),(R Z5758 u32 32),(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R u109 Z2360 109),(R (R Z7826 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3642⟩,⟨⟨Z753,Z5196,Z753,Z753⟩,⟨Z1863,Z6779,Z1863,Z1863⟩,Z2628,(R Z3992 u22 22)⟩⟩,⟨⟨⟨Z173,(R Z4436 u26 26),Z173,Z173⟩,⟨(R (R Z1089 u87 87) u93 93),(R Z5378 u32 32),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2066,(R (R Z7214 u64 64) u128 128),Z2066,Z2066⟩,Z2873⟩,⟨⟨(R Z347 u87 87),(R Z4741 u32 32),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1304,(R (R Z5610 u26 26) u32 32),Z1304,Z1304⟩,⟨(R u107 Z2238 107),(R (R Z7482 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩,⟨⟨(R Z511 u78 78),Z4944,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1657 92),Z5789,(R u92 Z1657 92),(R u92 Z1657 92)⟩,(R (R Z2484 u111 111) u128 128),Z3688⟩,⟨⟨Z820,(R Z5217 u22 22),Z820,Z820⟩,⟨(R u45 Z1898 45),Z6864,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2667,(R Z4070 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4082 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z825 u78 78),(R Z5238 u26 26),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1925 109),Z6893,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2674⟩,⟨⟨Z179,(R Z4449 u26 26),Z179,Z179⟩,⟨Z1124,Z5400,Z1124,Z1124⟩,⟨Z2077,(R (R Z7247 u64 64) u128 128),Z2077,Z2077⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z352 u87 87),Z4768,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u92 Z1349 92),(R Z5617 u26 26),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u43 Z2243 43),Z7506,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3328⟩,⟨⟨(R u43 Z525 43),(R (R Z4953 u22 22) u26 26),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5803,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2507 113),Z3715⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4216 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z927,(R Z5273 u32 32),Z927,Z927⟩,⟨Z1979,(R (R Z6958 u64 64) u128 128),Z1979,Z1979⟩,Z2734⟩,⟨⟨(R u65 Z226 65),Z4498,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1152 23),(R (R Z5444 u22 22) u32 32),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2093,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2093,Z2093⟩,(R u126 Z2985 126)⟩,⟨⟨Z381,(R Z4826 u26 26),Z381,Z381⟩,⟨(R u92 Z1441 92),(R Z5640 u26 26),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u107 Z2275 107),Z7582,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3437⟩,⟨⟨Z567,(R Z4986 u26 26),Z567,Z567⟩,⟨Z1779,(R Z6245 u16 16),Z1779,Z1779⟩,(R u49 Z2526 49),Z3774⟩⟩,⟨⟨⟨Z87,Z4280,Z87,Z87⟩,⟨Z989,(R (R Z5314 u22 22) u26 26),Z989,Z989⟩,⟨Z2021,Z7045,Z2021,Z2021⟩,Z2787⟩,⟨⟨Z285,(R Z4574 u32 32),Z285,Z285⟩,⟨Z1201,(R Z5474 u22 22),Z1201,Z1201⟩,⟨Z2155,(R Z7374 u16 16),Z2155,Z2155⟩,(R u107 Z3041 107)⟩,⟨⟨Z403,(R Z4863 u32 32),Z403,Z403⟩,⟨(R u92 Z1457 92),Z5689,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),Z7706,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,Z3539⟩,⟨⟨(R u109 Z659 109),(R Z5018 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1833,Z6726,Z1833,Z1833⟩,(R u49 Z2577 49),Z3859⟩⟩,⟨⟨⟨Z150,(R Z4350 u22 22),Z150,Z150⟩,⟨Z1025,Z5354,Z1025,Z1025⟩,⟨Z2055,(R (R Z7162 u64 64) u128 128),Z2055,Z2055⟩,Z2859⟩,⟨⟨(R u23 Z316 23),Z4676,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨(R Z1248 u87 87),(R Z5503 u22 22),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 Z2222 43),Z7406,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u126 Z3201 126)⟩,⟨⟨Z488,(R Z4922 u22 22),Z488,Z488⟩,⟨Z1572,(R Z5765 u32 32),Z1572,Z1572⟩,(R u45 (R u43 Z2395 43) 45),Z3656⟩,⟨⟨(R Z772 u111 111),Z5202,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1878,Z6794,Z1878,Z1878⟩,Z2646,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z829 u78 78),(R Z5242 u26 26),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1943,Z6911,Z1943,Z1943⟩,Z2678⟩,⟨⟨Z185,(R Z4454 u26 26),Z185,Z185⟩,⟨Z1131,Z5408,Z1131,Z1131⟩,⟨Z2081,Z7278,Z2081,Z2081⟩,(R u113 Z2934 113)⟩,⟨⟨Z357,Z4778,Z357,Z357⟩,⟨Z1371,(R Z5621 u26 26),Z1371,Z1371⟩,⟨(R u43 Z2247 43),Z7516,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3352⟩,⟨⟨(R u43 Z532 43),(R Z4958 u22 22),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1742,Z5840,Z1742,Z1742⟩,(R u113 Z2511 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4232,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z933,Z5282,Z933,Z933⟩,⟨Z1988,Z6977,Z1988,Z1988⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z233 65),(R Z4556 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1156 23),(R Z5448 u22 22),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2097,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2097,Z2097⟩,(R u126 Z2990 126)⟩,⟨⟨Z388,(R Z4831 u26 26),Z388,Z388⟩,⟨(R u92 Z1445 92),(R Z5663 u32 32),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2299 45),Z7607,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3454⟩,⟨⟨(R Z589 u28 28),Z4993,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1784,(R Z6263 u16 16),Z1784,Z1784⟩,(R u113 Z2549 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4304,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,(R Z5321 u22 22),Z995,Z995⟩,⟨Z2041,(R Z7060 u16 16),Z2041,Z2041⟩,Z2816⟩,⟨⟨(R Z294 u78 78),(R Z4578 u32 32),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1220,(R Z5478 u22 22),Z1220,Z1220⟩,⟨Z2178,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z3052⟩,⟨⟨(R Z429 u13 13),Z4869,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u92 Z1461 92),Z5698,(R u92 Z1461 92),(R u92 Z1461 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7717 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3575⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨Z1847,Z6757,Z1847,Z1847⟩,(R u113 Z2604 113),Z3863⟩⟩,⟨⟨⟨Z159,(R Z4422 u26 26),Z159,Z159⟩,⟨Z1031,Z5359,Z1031,Z1031⟩,⟨Z2059,(R Z7177 u16 16),Z2059,Z2059⟩,(R Z2864 u64 64)⟩,⟨⟨Z328,Z4700,Z328,Z328⟩,⟨Z1253,(R Z5591 u26 26),Z1253,Z1253⟩,⟨(R u107 Z2226 107),Z7415,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R u126 (R (R Z3208 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z500,Z4931,Z500,Z500⟩,⟨(R u23 Z1589 23),(R Z5771 u32 32),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R (R Z2458 u16 16) u64 64),Z3674⟩,⟨⟨(R Z776 u111 111),(R (R Z5209 u22 22) u26 26),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1885,(R (R Z6805 u64 64) u128 128),Z1885,Z1885⟩,Z2659,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4196 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5252,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,(R Z6921 u16 16),Z1959,Z1959⟩,(R u49 Z2682 49)⟩,⟨⟨Z189,(R Z4473 u32 32),Z189,Z189⟩,⟨(R Z1143 u94 94),(R (R (R Z5433 u22 22) u26 26) u32 32),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2085,(R Z7302 u16 16),Z2085,Z2085⟩,Z2960⟩,⟨⟨Z365,(R Z4789 u32 32),Z365,Z365⟩,⟨(R Z1385 u28 28),(R Z5628 u26 26),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2251 43),Z7547,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3394⟩,⟨⟨(R u107 Z548 107),(R Z4962 u22 22),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1756,Z5997,Z1756,Z1756⟩,(R u113 Z2515 113),Z3759⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4262 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z953 23),Z5292,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1993,Z7011,Z1993,Z1993⟩,Z2773⟩,⟨⟨Z247,(R Z4564 u32 32),Z247,Z247⟩,⟨(R u23 Z1160 23),(R (R Z5464 u22 22) u32 32),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2101,(R Z7340 u16 16),Z2101,Z2101⟩,(R u43 Z3002 43)⟩,⟨⟨Z394,(R Z4835 u26 26),Z394,Z394⟩,⟨(R u92 Z1449 92),(R Z5667 u32 32),(R u92 Z1449 92),(R u92 Z1449 92)⟩,⟨(R u45 Z2309 45),Z7624,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩,⟨⟨(R u92 Z597 92),Z4998,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u43 Z1801 43),Z6463,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2553 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4330 u22 22) u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1002,(R (R Z5342 u26 26) u32 32),Z1002,Z1002⟩,⟨(R Z2047 u111 111),(R (R Z7094 u64 64) u128 128),(R Z2047 u111 111),(R Z2047 u111 111)⟩,(R u127 Z2827 127)⟩,⟨⟨(R Z299 u78 78),Z4600,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1240,(R Z5485 u22 22),Z1240,Z1240⟩,⟨Z2204,(R Z7389 u16 16),Z2204,Z2204⟩,(R Z3076 u28 28)⟩,⟨⟨(R u65 Z446 65),Z4879,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1465 92),(R Z5755 u32 32),(R u92 Z1465 92),(R u92 Z1465 92)⟩,⟨(R u109 Z2356 109),(R (R Z7732 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3620⟩,⟨⟨(R Z749 u16 16),Z5048,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1859,(R Z6773 u16 16),Z1859,Z1859⟩,(R u113 Z2616 113),Z3881⟩⟩,⟨⟨⟨Z164,(R (R Z4430 u26 26) u32 32),Z164,Z164⟩,⟨Z1038,(R Z5375 u32 32),Z1038,Z1038⟩,⟨Z2063,Z7204,Z2063,Z2063⟩,Z2869⟩,⟨⟨Z335,(R Z4736 u22 22),Z335,Z335⟩,⟨Z1284,(R Z5595 u26 26),Z1284,Z1284⟩,⟨(R u107 Z2232 107),Z7436,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z507 u78 78),Z4940,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u127 Z1617 127),(R Z5779 u32 32),(R u127 Z1617 127),(R u127 Z1617 127)⟩,Z2479,Z3683⟩,⟨⟨Z811,(R Z5214 u22 22),Z811,Z811⟩,⟨Z1889,Z6834,Z1889,Z1889⟩,Z2664,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4204 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z908 u22 22) u26 26),(R Z5269 u32 32),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1966,(R Z6929 u16 16),Z1966,Z1966⟩,(R u113 Z2714 113)⟩,⟨⟨Z194,Z4484,Z194,Z194⟩,⟨(R Z1147 u94 94),(R (R Z5437 u22 22) u26 26),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2089,(R Z7312 u16 16),Z2089,Z2089⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z377 u16 16),(R (R Z4803 u22 22) u32 32),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u92 Z1395 92),(R Z5634 u26 26),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2271 107),(R (R Z7560 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3432⟩,⟨⟨(R u107 Z557 107),(R Z4982 u26 26),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1772,(R (R Z6165 u64 64) u128 128),Z1772,Z1772⟩,(R u113 Z2519 113),Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4273 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z984 u87 87),Z5300,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2008,(R (R Z7021 u64 64) u128 128),Z2008,Z2008⟩,(R u126 Z2777 126)⟩,⟨⟨(R u14 Z262 14),(R Z4568 u32 32),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1168 23),(R (R Z5468 u22 22) u32 32),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u127 (R u107 Z3031 107) 127)⟩,⟨⟨Z399,(R Z4859 u32 32),Z399,Z399⟩,⟨(R u92 Z1453 92),Z5676,(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u109 Z2317 109),(R (R Z7666 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3467⟩,⟨⟨(R u92 Z608 92),(R Z5014 u32 32),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u107 Z1818 107),Z6677,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2557 113),Z3848⟩⟩,⟨⟨⟨Z139,(R Z4338 u22 22),Z139,Z139⟩,⟨Z1019,(R Z5347 u26 26),Z1019,Z1019⟩,⟨Z2051,Z7146,Z2051,Z2051⟩,Z2841⟩,⟨⟨(R u23 Z308 23),Z4632,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1244,(R Z5495 u22 22),Z1244,Z1244⟩,⟨(R u43 Z2213 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u92 Z3098 92)⟩,⟨⟨(R u14 Z466 14),Z4890,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z5761 u32 32),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z7834,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3651⟩,⟨⟨Z755,(R Z5198 u32 32),Z755,Z755⟩,⟨Z1866,Z6781,Z1866,Z1866⟩,Z2633,(R Z3998 u26 26)⟩⟩,⟨⟨⟨Z174,(R Z4438 u26 26),Z174,Z174⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5379 u32 32),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2067,Z7219,Z2067,Z2067⟩,Z2876⟩,⟨⟨Z348,Z4743,Z348,Z348⟩,⟨(R Z1306 u93 93),(R (R Z5611 u26 26) u32 32),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u107 Z2239 107),Z7490,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3317⟩,⟨⟨Z512,Z4946,Z512,Z512⟩,⟨Z1659,Z5792,Z1659,Z1659⟩,(R (R Z2485 u111 111) u128 128),Z3707⟩,⟨⟨Z821,(R Z5218 u22 22),Z821,Z821⟩,⟨(R u45 Z1899 45),(R (R Z6873 u64 64) u128 128),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2670,(R Z4072 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4083 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z826 u78 78),(R Z5239 u26 26),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1930 109),Z6895,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2675⟩,⟨⟨Z180,(R Z4450 u26 26),Z180,Z180⟩,⟨Z1125,Z5403,Z1125,Z1125⟩,⟨Z2078,Z7266,Z2078,Z2078⟩,(R Z2891 u128 128)⟩,⟨⟨Z353,(R Z4771 u26 26),Z353,Z353⟩,⟨Z1353,(R Z5618 u26 26),Z1353,Z1353⟩,⟨(R u43 Z2244 43),Z7507,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3337⟩,⟨⟨(R u43 Z528 43),(R Z4954 u22 22),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5819,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2508 113),Z3716⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4220,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z930,(R Z5274 u32 32),Z930,Z930⟩,⟨Z1981,Z6960,Z1981,Z1981⟩,Z2746⟩,⟨⟨(R u65 Z227 65),Z4500,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1153 23),(R Z5445 u22 22),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2094,(R Z7321 u16 16),Z2094,Z2094⟩,Z2986⟩,⟨⟨Z382,(R (R Z4828 u26 26) u32 32),Z382,Z382⟩,⟨(R u92 Z1442 92),(R Z5643 u26 26),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2276 107),Z7583,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3439⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z4987 u26 26),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1780,(R Z6246 u16 16),Z1780,Z1780⟩,(R u49 Z2529 49),Z3800⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4292,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z990,(R Z5315 u22 22),Z990,Z990⟩,⟨Z2028,Z7047,Z2028,Z2028⟩,(R u23 Z2797 23)⟩,⟨⟨Z286,(R Z4575 u32 32),Z286,Z286⟩,⟨(R u23 Z1207 23),(R Z5475 u22 22),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2175,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2175,Z2175⟩,(R u127 (R u107 Z3042 107) 127)⟩,⟨⟨Z404,(R Z4864 u32 32),Z404,Z404⟩,⟨(R u92 Z1458 92),Z5693,(R u92 Z1458 92),(R u92 Z1458 92)⟩,⟨Z2329,Z7707,Z2329,Z2329⟩,Z3540⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z5031,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1837,(R (R Z6730 u64 64) u128 128),Z1837,Z1837⟩,(R u49 Z2578 49),Z3860⟩⟩,⟨⟨⟨Z152,(R Z4352 u22 22),Z152,Z152⟩,⟨(R u92 Z1026 92),Z5355,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2056,Z7164,Z2056,Z2056⟩,(R Z2861 u64 64)⟩,⟨⟨(R u23 Z317 23),Z4680,(R u23 Z317 23),(R u23 Z317 23)⟩,⟨(R Z1250 u87 87),(R (R Z5588 u26 26) u32 32),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2223 43),Z7408,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩,⟨⟨Z489,(R Z4924 u26 26),Z489,Z489⟩,⟨(R u29 (R u23 Z1583 23) 29),(R Z5768 u32 32),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,Z2435,Z3660⟩,⟨⟨(R Z773 u111 111),Z5203,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1879,Z6795,Z1879,Z1879⟩,Z2647,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4108,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5243 u26 26),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1949,(R (R Z6916 u64 64) u128 128),Z1949,Z1949⟩,Z2679⟩,⟨⟨Z186,(R Z4456 u26 26),Z186,Z186⟩,⟨Z1134,Z5409,Z1134,Z1134⟩,⟨Z2082,(R Z7296 u16 16),Z2082,Z2082⟩,(R Z2942 u125 125)⟩,⟨⟨Z359,(R Z4784 u22 22),Z359,Z359⟩,⟨Z1374,(R Z5622 u26 26),Z1374,Z1374⟩,⟨(R u43 Z2248 43),Z7517,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3357⟩,⟨⟨(R u107 Z542 107),(R Z4959 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1748,Z5853,Z1748,Z1748⟩,(R u113 Z2512 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4236,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z5286,Z934,Z934⟩,⟨Z1990,(R (R Z6981 u64 64) u128 128),Z1990,Z1990⟩,(R u126 Z2768 126)⟩,⟨⟨(R u65 Z237 65),(R Z4558 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1157 23),(R Z5449 u22 22),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2098,(R Z7335 u16 16),Z2098,Z2098⟩,(R u126 Z2991 126)⟩,⟨⟨Z390,(R Z4832 u26 26),Z390,Z390⟩,⟨(R u92 Z1446 92),(R Z5664 u32 32),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨(R u45 Z2300 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3455⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4994,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u43 Z1789 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2550 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4318 u22 22) u26 26),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z996,(R Z5322 u22 22),Z996,Z996⟩,⟨(R Z2043 u111 111),(R Z7062 u16 16),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u127 Z2818 127)⟩,⟨⟨(R Z295 u78 78),(R Z4579 u32 32),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1227 u22 22) u32 32),(R Z5481 u22 22),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨Z2201,(R Z7383 u16 16),Z2201,Z2201⟩,(R Z3073 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1462 92),Z5702,(R u92 Z1462 92),(R u92 Z1462 92)⟩,⟨(R u45 Z2334 45),Z7718,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3578⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5043,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1850,Z6758,Z1850,Z1850⟩,(R u113 Z2605 113),Z3866⟩⟩,⟨⟨⟨Z160,(R Z4423 u26 26),Z160,Z160⟩,⟨(R u92 Z1032 92),Z5360,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2060,(R Z7181 u16 16),Z2060,Z2060⟩,(R Z2865 u64 64)⟩,⟨⟨Z330,Z4712,Z330,Z330⟩,⟨Z1254,(R Z5592 u26 26),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z7426,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z501,Z4933,Z501,Z501⟩,⟨Z1604,(R Z5774 u32 32),Z1604,Z1604⟩,(R (R Z2459 u16 16) u64 64),Z3675⟩,⟨⟨Z808,(R Z5210 u22 22),Z808,Z808⟩,⟨Z1886,Z6821,Z1886,Z1886⟩,Z2660,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4201 u26 26),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5254,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R Z6924 u16 16),Z1962,Z1962⟩,(R u49 Z2687 49)⟩,⟨⟨Z191,(R Z4474 u32 32),Z191,Z191⟩,⟨Z1144,(R (R Z5434 u22 22) u26 26),Z1144,Z1144⟩,⟨Z2086,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2086,Z2086⟩,(R (R Z2971 u26 26) u62 62)⟩,⟨⟨Z366,Z4794,Z366,Z366⟩,⟨(R u92 Z1391 92),(R Z5629 u26 26),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2252 43),Z7552,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3395⟩,⟨⟨(R u107 Z551 107),(R Z4963 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1768,(R Z6037 u16 16),Z1768,Z1768⟩,(R u113 Z2516 113),Z3760⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4264 u26 26),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z954 23),Z5295,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1994,Z7013,Z1994,Z1994⟩,(R u126 Z2774 126)⟩,⟨⟨(R u14 Z249 14),(R Z4565 u32 32),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1161 23),(R (R Z5465 u22 22) u32 32),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u43 Z3007 43)⟩,⟨⟨Z395,(R Z4839 u32 32),Z395,Z395⟩,⟨(R u92 Z1450 92),(R Z5668 u32 32),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z7635,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3463⟩,⟨⟨(R u92 Z599 92),Z4999,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u43 Z1802 43),Z6469,(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2554 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4331 u22 22) u32 32),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1005,(R Z5344 u26 26),Z1005,Z1005⟩,⟨(R Z2048 u111 111),Z7099,(R Z2048 u111 111),(R Z2048 u111 111)⟩,(R u127 Z2830 127)⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨Z1241,(R Z5489 u22 22),Z1241,Z1241⟩,⟨Z2205,(R Z7390 u16 16),Z2205,Z2205⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z455,Z4883,Z455,Z455⟩,⟨(R u30 (R u29 Z1467 29) 30),(R Z5756 u32 32),(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R u109 Z2357 109),Z7818,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3632⟩,⟨⟨Z751,(R Z5193 u22 22),Z751,Z751⟩,⟨Z1861,(R Z6774 u16 16),Z1861,Z1861⟩,(R u113 Z2617 113),Z3984⟩⟩,⟨⟨⟨Z165,(R (R Z4431 u26 26) u32 32),Z165,Z165⟩,⟨Z1042,(R Z5376 u32 32),Z1042,Z1042⟩,⟨Z2064,Z7207,Z2064,Z2064⟩,Z2870⟩,⟨⟨Z341,(R Z4738 u26 26),Z341,Z341⟩,⟨(R Z1301 u93 93),(R (R Z5608 u26 26) u32 32),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2233 107),(R (R Z7443 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩,⟨⟨(R Z508 u78 78),(R Z4942 u32 32),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5780 u32 32),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨⟨Z812,(R Z5215 u22 22),Z812,Z812⟩,⟨Z1890,Z6857,Z1890,Z1890⟩,Z2665,(R Z4062 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4206,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z920,(R Z5270 u32 32),Z920,Z920⟩,⟨Z1967,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z195 1),Z4488,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1149 23),(R (R Z5438 u22 22) u26 26),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2090,(R Z7314 u16 16),Z2090,Z2090⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z378 u16 16),(R Z4804 u22 22),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1398,(R Z5635 u26 26),Z1398,Z1398⟩,⟨(R u107 Z2272 107),Z7567,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3433⟩,⟨⟨(R u107 Z558 107),(R Z4983 u26 26),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1774,Z6222,Z1774,Z1774⟩,(R u113 Z2521 113),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4274 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z985 u87 87),Z5303,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2017,Z7022,Z2017,Z2017⟩,(R u126 Z2778 126)⟩,⟨⟨(R u14 Z265 14),(R Z4570 u32 32),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u23 Z1170 23),(R (R Z5469 u22 22) u32 32),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7370 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z400,(R Z4860 u32 32),Z400,Z400⟩,⟨(R u92 Z1454 92),Z5681,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u109 Z2322 109),(R (R Z7677 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩,⟨⟨(R u92 Z611 92),(R Z5015 u32 32),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u107 Z1819 107),Z6713,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2558 113),Z3849⟩⟩,⟨⟨⟨Z141,(R Z4340 u22 22),Z141,Z141⟩,⟨(R u92 Z1020 92),(R Z5348 u26 26),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2052,Z7147,Z2052,Z2052⟩,Z2844⟩,⟨⟨Z309,Z4640,Z309,Z309⟩,⟨Z1245,(R Z5496 u22 22),Z1245,Z1245⟩,⟨(R u43 Z2214 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u14 Z470 14),Z4894,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨(R u30 (R u29 Z1473 29) 30),(R Z5762 u32 32),(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z7835,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3652⟩,⟨⟨Z756,Z5199,Z756,Z756⟩,⟨Z1867,Z6788,Z1867,Z1867⟩,Z2637,Z4004⟩⟩,⟨⟨⟨Z176,(R Z4444 u26 26),Z176,Z176⟩,⟨(R Z1091 u87 87),Z5387,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2068,Z7230,Z2068,Z2068⟩,Z2878⟩,⟨⟨(R Z349 u87 87),Z4745,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 Z1337 92),(R (R Z5612 u26 26) u32 32),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2240 107),Z7493,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3319⟩,⟨⟨(R u43 Z516 43),Z4947,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u92 Z1668 92),Z5796,(R u92 Z1668 92),(R u92 Z1668 92)⟩,(R (R Z2486 u111 111) u128 128),Z3708⟩,⟨⟨Z822,(R Z5219 u22 22),Z822,Z822⟩,⟨(R u45 Z1910 45),Z6875,(R u45 Z1910 45),(R u45 Z1910 45)⟩,Z2671,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z827 u78 78),(R Z5240 u26 26),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1931 109),(R Z6901 u16 16),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2676⟩,⟨⟨Z183,(R Z4451 u26 26),Z183,Z183⟩,⟨Z1127,Z5404,Z1127,Z1127⟩,⟨Z2079,Z7267,Z2079,Z2079⟩,(R Z2892 u128 128)⟩,⟨⟨Z354,Z4772,Z354,Z354⟩,⟨(R Z1358 u94 94),(R Z5619 u26 26),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2245 43),(R (R Z7511 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3339⟩,⟨⟨(R u43 Z530 43),(R (R Z4956 u22 22) u32 32),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5825,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2509 113),Z3719⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4224,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z931,Z5279,Z931,Z931⟩,⟨Z1982,Z6963,Z1982,Z1982⟩,(R (R Z2756 u22 22) u62 62)⟩,⟨⟨(R u65 Z231 65),Z4504,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1154 23),(R Z5446 u22 22),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2095,(R Z7324 u16 16),Z2095,Z2095⟩,Z2988⟩,⟨⟨Z383,(R Z4829 u26 26),Z383,Z383⟩,⟨(R u92 Z1443 92),(R Z5644 u26 26),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u107 Z2277 107),Z7584,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3451⟩,⟨⟨(R Z587 u16 16),(R Z4988 u26 26),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1781,(R Z6247 u16 16),Z1781,Z1781⟩,(R u49 Z2530 49),Z3810⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4296,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z992,(R (R Z5317 u22 22) u32 32),Z992,Z992⟩,⟨Z2032,(R Z7054 u16 16),Z2032,Z2032⟩,(R u23 Z2803 23)⟩,⟨⟨Z289,(R Z4576 u32 32),Z289,Z289⟩,⟨(R u23 Z1208 23),(R Z5476 u22 22),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2176,(R Z7377 u16 16),Z2176,Z2176⟩,(R u127 (R u107 Z3044 107) 127)⟩,⟨⟨Z405,(R Z4865 u32 32),Z405,Z405⟩,⟨(R u92 Z1459 92),Z5694,(R u92 Z1459 92),(R u92 Z1459 92)⟩,⟨(R u45 Z2330 45),Z7708,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3551⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z5032,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨Z1843,(R Z6732 u16 16),Z1843,Z1843⟩,(R u113 Z2602 113),Z3861⟩⟩,⟨⟨⟨Z157,(R Z4360 u22 22),Z157,Z157⟩,⟨(R u92 Z1029 92),Z5357,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2057,(R Z7175 u16 16),Z2057,Z2057⟩,(R Z2862 u64 64)⟩,⟨⟨(R u23 Z319 23),Z4684,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R Z1251 u87 87),(R Z5589 u26 26),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2224 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R u126 (R (R Z3206 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z495,Z4925,Z495,Z495⟩,⟨(R u29 Z1584 29),(R Z5769 u32 32),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R Z2456 u64 64),Z3671⟩,⟨⟨(R Z774 u111 111),Z5204,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1880,Z6801,Z1880,Z1880⟩,Z2648,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4112,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5244 u26 26),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1950,(R Z6917 u16 16),Z1950,Z1950⟩,Z2680⟩,⟨⟨Z187,(R Z4458 u26 26),Z187,Z187⟩,⟨Z1140,Z5412,Z1140,Z1140⟩,⟨Z2083,(R Z7299 u16 16),Z2083,Z2083⟩,Z2946⟩,⟨⟨Z360,(R Z4786 u26 26),Z360,Z360⟩,⟨(R Z1383 u28 28),(R Z5626 u26 26),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2249 43),(R (R Z7521 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3392⟩,⟨⟨(R u107 Z545 107),(R Z4960 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1753,Z5854,Z1753,Z1753⟩,(R u113 Z2513 113),Z3756⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4240,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5288,Z936,Z936⟩,⟨Z1991,Z6984,Z1991,Z1991⟩,(R u126 Z2769 126)⟩,⟨⟨(R u65 Z239 65),(R Z4560 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1158 23),(R Z5450 u22 22),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2099,(R Z7337 u16 16),Z2099,Z2099⟩,Z2996⟩,⟨⟨Z392,(R Z4833 u26 26),Z392,Z392⟩,⟨(R u92 Z1447 92),(R Z5665 u32 32),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 Z2306 45),Z7618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3458⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4995,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u43 Z1792 43),(R (R Z6398 u64 64) u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2551 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4322 u22 22),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z999,(R Z5324 u22 22),Z999,Z999⟩,⟨(R Z2044 u111 111),(R Z7065 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2819⟩,⟨⟨(R Z297 u78 78),(R Z4580 u32 32),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1238,(R Z5483 u22 22),Z1238,Z1238⟩,⟨Z2202,(R Z7384 u16 16),Z2202,Z2202⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4876,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1463 92),(R Z5753 u32 32),(R u92 Z1463 92),(R u92 Z1463 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R Z7722 u64 64) u128 128),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3579⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5044,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1853,(R Z6767 u16 16),Z1853,Z1853⟩,(R u113 Z2613 113),Z3868⟩⟩,⟨⟨⟨Z161,(R Z4424 u26 26),Z161,Z161⟩,⟨(R u92 Z1033 92),(R Z5373 u32 32),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2061,(R Z7183 u16 16),Z2061,Z2061⟩,(R Z2866 u64 64)⟩,⟨⟨Z331,Z4734,Z331,Z331⟩,⟨(R u29 Z1266 29),(R Z5593 u26 26),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u107 Z2229 107),Z7429,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u127 Z3255 127)⟩,⟨⟨Z505,Z4934,Z505,Z505⟩,⟨(R u127 Z1605 127),(R Z5775 u32 32),(R u127 Z1605 127),(R u127 Z1605 127)⟩,(R (R Z2460 u16 16) u64 64),Z3680⟩,⟨⟨Z809,(R (R Z5212 u22 22) u32 32),Z809,Z809⟩,⟨Z1887,Z6824,Z1887,Z1887⟩,Z2661,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4202 u26 26),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z905 u22 22) u26 26),Z5255,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1964,(R Z6926 u16 16),Z1964,Z1964⟩,(R u113 Z2708 113)⟩,⟨⟨Z192,(R Z4475 u32 32),Z192,Z192⟩,⟨(R Z1145 u94 94),(R (R Z5435 u22 22) u26 26),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2087,(R Z7308 u16 16),Z2087,Z2087⟩,(R u126 Z2973 126)⟩,⟨⟨Z372,(R (R Z4800 u22 22) u26 26),Z372,Z372⟩,⟨(R u92 Z1392 92),(R Z5632 u26 26),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u107 Z2269 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3399⟩,⟨⟨(R u107 Z554 107),(R Z4979 u26 26),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1770,Z6078,Z1770,Z1770⟩,(R u113 Z2517 113),Z3761⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4266,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z970,Z5298,Z970,Z970⟩,⟨Z1995,(R (R Z7015 u64 64) u128 128),Z1995,Z1995⟩,(R u126 Z2775 126)⟩,⟨⟨(R u14 Z256 14),(R Z4566 u32 32),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1164 23),(R (R Z5466 u22 22) u32 32),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7345 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z396,Z4843,Z396,Z396⟩,⟨(R u92 Z1451 92),(R Z5669 u32 32),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2314 109),Z7661,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464⟩,⟨⟨(R u92 Z603 92),(R Z5012 u32 32),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1807,Z6470,Z1807,Z1807⟩,(R u113 Z2555 113),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4332 u22 22) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1008,(R Z5345 u26 26),Z1008,Z1008⟩,⟨Z2049,Z7110,Z2049,Z2049⟩,(R Z2836 u87 87)⟩,⟨⟨(R u23 Z303 23),Z4612,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨Z1242,(R Z5491 u22 22),Z1242,Z1242⟩,⟨Z2206,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2206,Z2206⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z459,Z4885,Z459,Z459⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z5757 u32 32),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7822 u64 64) u128 128),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3641⟩,⟨⟨Z752,(R Z5195 u26 26),Z752,Z752⟩,⟨Z1862,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1862,Z1862⟩,Z2626,(R Z3990 u22 22)⟩⟩,⟨⟨⟨Z172,(R (R Z4432 u26 26) u32 32),Z172,Z172⟩,⟨(R u29 (R u23 Z1057 23) 29),(R Z5377 u32 32),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2065,Z7210,Z2065,Z2065⟩,Z2872⟩,⟨⟨Z344,Z4739,Z344,Z344⟩,⟨(R Z1302 u93 93),(R (R Z5609 u26 26) u32 32),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2234 107),Z7480,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨⟨(R Z510 u78 78),Z4943,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 Z1656 92),(R Z5783 u32 32),(R u92 Z1656 92),(R u92 Z1656 92)⟩,(R Z2483 u111 111),Z3686⟩,⟨⟨Z813,(R Z5216 u22 22),Z813,Z813⟩,⟨(R u45 Z1892 45),Z6863,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2666,(R Z4064 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4208,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,(R Z5271 u32 32),Z921,Z921⟩,⟨Z1969,Z6951,Z1969,Z1969⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z221 65),Z4492,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u23 Z1150 23),(R (R Z5439 u22 22) u26 26),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2091,(R Z7315 u16 16),Z2091,Z2091⟩,(R u126 Z2983 126)⟩,⟨⟨(R Z379 u16 16),(R Z4807 u22 22),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1399,(R Z5638 u26 26),Z1399,Z1399⟩,⟨(R u107 Z2273 107),(R (R Z7577 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3434⟩,⟨⟨Z559,(R Z4984 u26 26),Z559,Z559⟩,⟨Z1775,(R (R Z6230 u64 64) u128 128),Z1775,Z1775⟩,(R u49 Z2523 49),Z3765⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4275 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z986,Z5304,Z986,Z986⟩,⟨Z2018,(R (R Z7030 u64 64) u128 128),Z2018,Z2018⟩,(R u126 Z2780 126)⟩,⟨⟨Z276,(R Z4572 u32 32),Z276,Z276⟩,⟨(R u23 Z1172 23),(R (R Z5470 u22 22) u32 32),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7371 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z401,(R Z4861 u32 32),Z401,Z401⟩,⟨(R u92 Z1455 92),Z5683,(R u92 Z1455 92),(R u92 Z1455 92)⟩,⟨(R u109 Z2324 109),Z7679,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3496⟩,⟨⟨Z613,(R Z5016 u32 32),Z613,Z613⟩,⟨(R u107 Z1827 107),(R Z6715 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2575,Z3854⟩⟩,⟨⟨⟨Z146,(R Z4346 u22 22),Z146,Z146⟩,⟨(R u92 Z1023 92),(R Z5349 u26 26),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2053,(R (R Z7151 u64 64) u128 128),Z2053,Z2053⟩,Z2852⟩,⟨⟨(R u23 Z310 23),Z4652,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1246,(R Z5499 u22 22),Z1246,Z1246⟩,⟨(R u43 Z2216 43),Z7399,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u14 Z472 14),Z4895,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z5763 u32 32),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7836 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3653⟩,⟨⟨Z758,Z5200,Z758,Z758⟩,⟨Z1876,Z6790,Z1876,Z1876⟩,Z2639,(R Z4010 u32 32)⟩⟩,⟨⟨⟨Z177,(R Z4446 u26 26),Z177,Z177⟩,⟨(R Z1093 u93 93),Z5391,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2069,Z7233,Z2069,Z2069⟩,(R Z2888 u128 128)⟩,⟨⟨(R Z350 u87 87),Z4746,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u92 Z1347 92),(R (R Z5613 u26 26) u32 32),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7500 u64 64) u128 128),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,Z3325⟩,⟨⟨(R u43 Z519 43),Z4948,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1675 u94 94) u128 128),Z5798,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,(R u49 Z2505 49),Z3710⟩,⟨⟨Z823,(R Z5235 u26 26),Z823,Z823⟩,⟨(R u109 Z1918 109),(R (R Z6877 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2672,Z4076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29424 ok29424)
