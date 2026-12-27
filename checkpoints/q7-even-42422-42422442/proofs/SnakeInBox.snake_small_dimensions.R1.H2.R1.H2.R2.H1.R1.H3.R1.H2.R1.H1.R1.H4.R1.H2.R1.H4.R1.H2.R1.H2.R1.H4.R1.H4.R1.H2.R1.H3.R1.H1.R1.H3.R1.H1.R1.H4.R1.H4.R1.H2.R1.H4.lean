import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s19439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8855337954478412857360) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 1004403883919212594) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 9002839868166017318962) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2023543)) (node (node (lf 92919001391241) (lf 918828887084204060) (lf 92919001391241) (lf 92919001391241)) (node (lf 1417385) (lf 8781289767206029213708) (lf 1417385) (lf 1417385)) (lf 2023647) (lf 3547567)) (node (node (lf 9731956877) (lf 9372080983420424912926) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 1098966279941685268) (lf 1531963) (lf 1531963)) (lf 1990851) (lf 3260741)) (node (node (lf 101715094446217) (lf 950360685572194312) (lf 101715094446217) (lf 101715094446217)) (node (lf 13893181639) (lf 936853186835775550) (lf 13893181639) (lf 13893181639)) (lf 68726792233005) (lf 94568939094044))) (node (node (node (lf 872488965) (lf 918817891967795224) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 1098994320709419076) (lf 12416524453) (lf 12416524453)) (node (lf 53331750395921) (lf 8781587032269226901566) (lf 53331750395921) (lf 53331750395921)) (lf 16443580601)) (node (node (lf 11476770955) (lf 954865381221548060) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 1071944681640542220) (lf 1482805) (lf 1482805)) (lf 1843417) (lf 3375377)) (node (node (lf 10403094675) (lf 9298086849239174463532) (lf 10403094675) (lf 10403094675)) (node (lf 12483723436) (lf 9002839851673342902292) (lf 12483723436) (lf 12483723436)) (lf 15638241445) (lf 3539297)) (node (node (lf 156132597465100) (lf 950352989393338382) (lf 156132597465100) (lf 156132597465100)) (node (lf 128107132035271) (lf 9002758795676143108132) (lf 128107132035271) (lf 128107132035271)) (lf 17114734831) (lf 1008913529518686238))) (node (node (node (lf 13221601413) (lf 8264952076524132401176) (lf 13221601413) (lf 13221601413)) (node (lf 12550758539) (lf 738678308946083848) (lf 12550758539) (lf 12550758539)) (lf 123709085556881) (lf 208915598835820)) (node (node (lf 112711552835723) (lf 1135019264605519900) (lf 112711552835723) (lf 112711552835723)) (node (lf 12148170901) (lf 9002812825677532119052) (lf 12148170901) (lf 12148170901)) (lf 794701) (lf 3260709)) (node (node (lf 117108257235077) (lf 8265060189303468556360) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325087) (lf 801732003874881574) (lf 12819325087) (lf 12819325087)) (lf 16577781927) (lf 3457393)) (node (node (lf 123705863905425) (lf 116012436684880) (lf 123705863905425) (lf 123705863905425)) (node (lf 13893214411) (lf 8707691955289546227748) (lf 13893214411) (lf 13893214411)) (lf 16175194321) (lf 1135023665269669972))) (node (node (node (lf 1122313) (lf 810734797835190300) (lf 1122313) (lf 1122313)) (node (lf 1417357) (lf 7674593206973476683784) (lf 1417357) (lf 1417357)) (lf 972894631594852500) (lf 2072817)) (node (node (lf 113809185431687) (lf 6346436652957855711262) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228276263) (lf 6567779558648170446862) (lf 4228276263) (lf 4228276263)) (lf 843877) (lf 3277107)) (node (node (lf 10671546515) (lf 9372081008709192351820) (lf 10671546515) (lf 10671546515)) (node (lf 46734412161093) (lf 1098971778305130538) (lf 46734412161093) (lf 46734412161093)) (lf 8855486620552901755048) (lf 3408255)) (node (node (lf 88253503491431971867082756) (lf 1098994318561935396) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 7674674288259443916838) (lf 130305886822541) (lf 130305886822541)) (lf 68727329300565) (lf 810727101253779472)))) (node (node (node (node (lf 1138821) (lf 8265069165716397735952) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1062972119552196658) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750412365) (lf 9002947954557074407474) (lf 53331750412365) (lf 53331750412365)) (lf 2023655)) (node (node (lf 6198790635083801870468) (lf 1135001672419213340) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1974417) (lf 6789068428839538032652) (lf 1974417) (lf 1974417)) (lf 2023575) (lf 3293449)) (node (node (lf 88520417976457) (lf 9297933724652820332584) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819325099) (lf 7674584206371291693076) (lf 12819325099) (lf 12819325099)) (lf 7852597349) (lf 3539273)) (node (node (lf 119309428007049) (lf 950340894631034892) (lf 119309428007049) (lf 119309428007049)) (node (lf 8486430125394151096454) (lf 1044942876427747396) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507057873069) (lf 113262784528412))) (node (node (node (lf 1409392645) (lf 1134990677302804504) (lf 1409392645) (lf 1409392645)) (node (lf 128104447385737) (lf 1099008066416705644) (lf 128104447385737) (lf 128104447385737)) (lf 62127843385361) (lf 1777849)) (node (node (lf 13624500363) (lf 1144016568389681180) (lf 13624500363) (lf 13624500363)) (node (lf 29140480991253) (lf 6789140486433576091660) (lf 29140480991253) (lf 29140480991253)) (lf 1777817) (lf 3195157)) (node (node (lf 1220629) (lf 9297996781644673400884) (lf 1220629) (lf 1220629)) (node (lf 138550948823212) (lf 747687708834709540) (lf 138550948823212) (lf 138550948823212)) (lf 16443547845) (lf 3178857)) (node (node (lf 157234323775502) (lf 950360686377500692) (lf 157234323775502) (lf 157234323775502)) (node (lf 128107668906181) (lf 8560054952304818077732) (lf 128107668906181) (lf 128107668906181)) (lf 17114718439) (lf 1144021518340046878))) (node (node (node (lf 7231862348606289805445) (lf 7527172385566955733016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741897609229) (lf 828750301493657608) (lf 24741897609229) (lf 24741897609229)) (lf 8855446076609772716176) (lf 2072813)) (node (node (lf 918813498284261508) (lf 1135020364117164060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416622757) (lf 8707691942095406694412) (lf 12416622757) (lf 12416622757)) (lf 696349) (lf 3211559)) (node (node (lf 954846693886673028) (lf 8855365006862502707272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 139650796044446) (lf 1044926383753330726) (lf 139650796044446) (lf 139650796044446)) (lf 13282160193960349040712) (lf 3195253)) (node (node (lf 1008894837821472912) (lf 130856044986478) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893197963) (lf 9002866882067200196644) (lf 13893197963) (lf 13893197963)) (lf 16175177937) (lf 1135030262339436640))) (node (node (node (lf 40134926082057) (lf 1080950779503951900) (lf 40134926082057) (lf 40134926082057)) (node (lf 130303739076749) (lf 8707664918298619166728) (lf 130303739076749) (lf 130303739076749)) (lf 729111) (lf 139654890127584)) (node (node (lf 10671480971) (lf 8264952079822667284510) (lf 10671480971) (lf 10671480971)) (node (lf 3825639465) (lf 9002812826777043746830) (lf 3825639465) (lf 3825639465)) (lf 942183) (lf 3391803)) (node (node (lf 31337759301653) (lf 9372081009808703979598) (lf 31337759301653) (lf 31337759301653)) (node (lf 117111747322053) (lf 1044932980823097394) (lf 117111747322053) (lf 117111747322053)) (lf 7449960491) (lf 3539327)) (node (node (lf 88255274414894044026257412) (lf 950360687853895722) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1062962225558880396) (lf 8707664936990316838954) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 112434676543674628493180980) (lf 1008885487810871312)))) (node (node (node (node (lf 1138823) (lf 8855446040869469945872) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1004417078461595704) (lf 57728185999369) (lf 57728185999369)) (node (lf 62127843434569) (lf 9002866893062316474424) (lf 62127843434569) (lf 62127843434569)) (lf 16577896681)) (node (node (lf 7379454317793767399558) (lf 918833285130780700) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 92487031319405306755432466) (lf 747685508469276684) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 5973385241) (lf 3244301)) (node (node (lf 14026940557) (lf 7822320299542938452008) (lf 14026940557) (lf 14026940557)) (node (lf 12550824091) (lf 6789203541226405904404) (lf 12550824091) (lf 12550824091)) (lf 7315693637) (lf 3539279)) (node (node (lf 7969822186296669536392) (lf 1004396184787566604) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 44535120437257) (lf 1062977066146562152) (lf 44535120437257) (lf 44535120437257)) (lf 9298240007368016167116) (lf 123158389325852))) (node (node (node (lf 4630683653) (lf 9297870665461944008728) (lf 4630683653) (lf 4630683653)) (node (lf 8560118005452542083208) (lf 6789032397843495747592) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 114912858317001) (lf 16980599027)) (node (node (lf 24740957921293) (lf 1008916274136809500) (lf 24740957921293) (lf 24740957921293)) (node (lf 64325255864357) (lf 6789149493632830849036) (lf 64325255864357) (lf 64325255864357)) (lf 1728715) (lf 3522841)) (node (node (lf 46732801155093) (lf 9371954894725486215220) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228341791) (lf 855774099891798052) (lf 4228341791) (lf 4228341791)) (lf 7449944167) (lf 3178861)) (node (node (lf 8191075032088930599054) (lf 122606553661476) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 7674647265562168016932) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281) (lf 1135014320964337722))) (node (node (node (lf 2617368583) (lf 8265096191712208519192) (lf 2617368583) (lf 2617368583)) (node (lf 11611234469) (lf 1062937482117349384) (lf 11611234469) (lf 11611234469)) (lf 1728659) (lf 210015244697662)) (node (node (lf 918828891648401540) (lf 1135023662652096540) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148056213) (lf 8781587004781436207116) (lf 12148056213) (lf 12148056213)) (lf 1843423) (lf 3162411)) (node (node (lf 954862087250813060) (lf 9372081006510169096264) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 2621502) (lf 801734202898137130) (lf 2621502) (lf 2621502)) (lf 13282160193960348811304) (lf 3252619)) (node (node (lf 352291) (lf 950357388916310052) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 8707908128071660404772) (lf 44535388872717) (lf 44535388872717)) (lf 1990771) (lf 1135039060579942512))) (node (node (node (lf 79791760605869319544422404) (lf 918826688060915740) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1958059) (lf 7674701293364533772296) (lf 1958059) (lf 1958059)) (lf 1777875) (lf 3227907)) (node (node (lf 13892837519) (lf 8265042151815214858270) (lf 13892837519) (lf 13892837519)) (node (lf 3825541145) (lf 747685509006147604) (lf 3825541145) (lf 3825541145)) (lf 1925349) (lf 3440961)) (node (node (lf 10330573028832560988168) (lf 9372081013107238862932) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 117111747289221) (lf 855785095008075832) (lf 117111747289221) (lf 117111747289221)) (lf 16040943787) (lf 878304192119652376)) (node (node (lf 8412490009117514285188) (lf 950373881993625642) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1504262754050629702) (lf 8560118005998136262698) (lf 1504262754050629702) (lf 1504262754050629702)) (lf 16443662517) (lf 7600770206279531741200)))) (node (node (node (node (lf 1597579) (lf 711652306021744664) (lf 1597579) (lf 1597579)) (node (lf 11342766217) (lf 1098994319904112696) (lf 11342766217) (lf 11342766217)) (node (lf 53331750395977) (lf 8707800052675719594040) (lf 53331750395977) (lf 53331750395977)) (lf 16577798329)) (node (node (lf 2885787659) (lf 1080962874132037660) (lf 2885787659) (lf 2885787659)) (node (lf 1089973376486105250) (lf 882793497290637324) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 15101272277) (lf 3211535)) (node (node (lf 14027071633) (lf 9297996777246626889772) (lf 14027071633) (lf 14027071633)) (node (lf 9224227823600260169882) (lf 7231952420594004721684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 6778560549) (lf 3375457)) (node (node (lf 10671579275) (lf 950373879980359692) (lf 10671579275) (lf 10671579275)) (node (lf 99135164195684672269221896) (lf 6272640672762163413028) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9298240007367613317292) (lf 138551552344092))) (node (node (node (lf 11074084997) (lf 9297933715856727310360) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532266470469812234) (lf 7674485120582419595272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 114912858284177) (lf 17114816699)) (node (node (lf 81000833945388945089052676) (lf 927853678659469340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740197) (lf 8560054939110678544396) (lf 101716973740197) (lf 101716973740197)) (lf 1663131) (lf 3522847)) (node (node (lf 99516071190675) (lf 9371954898024021098554) (lf 99516071190675) (lf 99516071190675)) (node (lf 8523341855) (lf 1062939682751217700) (lf 8523341855) (lf 8523341855)) (lf 16577798375) (lf 3342701)) (node (node (lf 8191210140077751713934) (lf 122607895838776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560226109437932765320) (lf 9002812838871671652388) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1657386792662171728) (lf 1008919579315667022))) (node (node (node (lf 13355786375) (lf 9371954879332323426328) (lf 13355786375) (lf 13355786375)) (node (lf 11611234445) (lf 6567779555349635563528) (lf 11611234445) (lf 11611234445)) (lf 134704738771141) (lf 9408965512754617893054)) (node (node (lf 9961593089371192508422) (lf 1144037459110920220) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 9002839869819446395028) (lf 765699907113009166) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843297) (lf 3309867)) (node (node (lf 253975) (lf 9371900864724097204300) (lf 253975) (lf 253975)) (node (lf 1614019) (lf 936842191719497770) (lf 1614019) (lf 1614019)) (lf 15638241449) (lf 3391869)) (node (node (lf 1400995) (lf 950373881590972452) (lf 1400995) (lf 1400995)) (node (lf 112713566560397) (lf 9003083054849314373668) (lf 112713566560397) (lf 112713566560397)) (lf 16846315699) (lf 7822104113566684741648))) (node (node (node (lf 92919001325703) (lf 1144006672784883740) (lf 92919001325703) (lf 92919001325703)) (node (lf 1564815) (lf 8781587002582412951560) (lf 1564815) (lf 1564815)) (lf 1728711) (lf 3318163)) (node (node (lf 44531361898505) (lf 8265096195010743402526) (lf 44531361898505) (lf 44531361898505)) (node (lf 12416622761) (lf 882793497827508244) (lf 12416622761) (lf 12416622761)) (lf 1892547) (lf 3547567)) (node (node (lf 101715094462613) (lf 9372081028500401651824) (lf 101715094462613) (lf 101715094462613)) (node (lf 8412670170696942895236) (lf 1062950677867495480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 68726792478765) (lf 1008913529116033048)) (node (node (lf 10847144904496058220550) (lf 1071972721200316458) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967695) (lf 9003074050948594499626) (lf 131405666967695) (lf 131405666967695)) (lf 16443547829) (lf 8855193839290336739344))))) (node (node (node (node (node (lf 155653) (lf 7600977371862391160848) (lf 155653) (lf 155653)) (node (lf 57727112241189) (lf 950367285460631602) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 7674701316454277955634) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1040503)) (node (node (lf 110511187435657) (lf 954857684640038940) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417361) (lf 720657313635139596) (lf 1417361) (lf 1417361)) (lf 1826967) (lf 3178761)) (node (node (lf 9731956873) (lf 6641602578033813061672) (lf 9731956873) (lf 9731956873)) (node (lf 34638576115755) (lf 6272631656766815633428) (lf 34638576115755) (lf 34638576115755)) (lf 8929278100447367282850) (lf 3293509)) (node (node (lf 119307280490633) (lf 950373879711924232) (lf 119307280490633) (lf 119307280490633)) (node (lf 15503794375) (lf 1071961175657136190) (lf 15503794375) (lf 15503794375)) (lf 110016824881924623630630988) (lf 107213926793244))) (node (node (node (lf 1409359877) (lf 954846689523630104) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 1062965524495695952) (lf 11342749833) (lf 11342749833)) (node (lf 62127843418129) (lf 9002947961154144174142) (lf 62127843418129) (lf 62127843418129)) (lf 16443449529)) (node (node (lf 13624254603) (lf 1008908577555300380) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 1098966279404814348) (lf 31339638579237) (lf 31339638579237)) (lf 15101272217) (lf 3440913)) (node (node (lf 12013707411) (lf 9298167914032467279916) (lf 12013707411) (lf 12013707411)) (node (lf 138550948823212) (lf 8707745989688981749780) (lf 138550948823212) (lf 138550948823212)) (lf 16443613413) (lf 3162467)) (node (node (lf 1302559) (lf 950349691261059092) (lf 1302559) (lf 1302559)) (node (lf 128106595147913) (lf 6567806592340562624548) (lf 128106595147913) (lf 128106595147913)) (lf 140203773485263) (lf 1080971123556745246))) (node (node (node (lf 11074183301) (lf 8855247886883911794712) (lf 11074183301) (lf 11074183301)) (node (lf 15772115115) (lf 747685508200841224) (lf 15772115115) (lf 15772115115)) (lf 8855446076609906966728) (lf 2072827)) (node (node (lf 112709673787525) (lf 1144026463994478620) (lf 112709673787525) (lf 112709673787525)) (node (lf 16443154611) (lf 7231952416195958210572) (lf 16443154611) (lf 16443154611)) (lf 1024097) (lf 3309861)) (node (node (lf 117110136316053) (lf 8855355999663247949896) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325179) (lf 828753601639153702) (lf 17114325179) (lf 17114325179)) (lf 15503777959) (lf 3482023)) (node (node (lf 88521290481808) (lf 127557510103144) (lf 88521290481808) (lf 88521290481808)) (node (lf 15772262603) (lf 8781478931584518651940) (lf 15772262603) (lf 15772262603)) (lf 16175177961) (lf 1135023667417153620))) (node (node (node (lf 22541666230281) (lf 918821190502694940) (lf 22541666230281) (lf 22541666230281)) (node (lf 1941677) (lf 6789167505832317108232) (lf 1941677) (lf 1941677)) (lf 1098997070630109332) (lf 2072801)) (node (node (lf 10671497359) (lf 6641602572536254922782) (lf 10671497359) (lf 10671497359)) (node (lf 11437512784544570687510) (lf 6789140487533087719438) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 876645) (lf 3359031)) (node (node (lf 10671546503) (lf 8265096221399022469198) (lf 10671546503) (lf 10671546503)) (node (lf 97926681079912863791333380) (lf 828760198708920370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 3441023)) (node (node (lf 88255274414894044227608610) (lf 1099000915631702052) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1062963875027697860) (lf 8707691956389057855526) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 68727329169461) (lf 918813493921284112)))) (node (node (node (node (lf 1204357) (lf 8855364976076177129488) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 1098994319501459506) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843434573) (lf 9003074055346641010738) (lf 62127843434573) (lf 62127843434573)) (lf 17114783987)) (node (node (lf 7379382255801213173892) (lf 1144008871808172060) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611218065) (lf 8707529812508821061644) (lf 11611218065) (lf 11611218065)) (lf 9076798002143725928598) (lf 3326217)) (node (node (lf 9731940489) (lf 9371720700947792756776) (lf 9731940489) (lf 9731940489)) (node (lf 12819325083) (lf 8707601874500905631764) (lf 12819325083) (lf 12819325083)) (lf 7047258181) (lf 3359055)) (node (node (lf 6789122479188201341064) (lf 116009215295500) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1646665) (lf 1062957274937262148) (lf 1646665) (lf 1646665)) (lf 139104127639725) (lf 116559171977244))) (node (node (node (lf 2483134469) (lf 1143997876691763224) (lf 2483134469) (lf 2483134469)) (node (lf 12416524425) (lf 720652915320127496) (lf 12416524425) (lf 12416524425)) (lf 62128917192721) (lf 15638143161)) (node (node (lf 7453250302387237781643) (lf 918844280247222300) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64324987412517) (lf 7674584201973245181964) (lf 64324987412517) (lf 64324987412517)) (lf 1827027) (lf 3277077)) (node (node (lf 46732801122323) (lf 7822320306140008218676) (lf 46732801122323) (lf 46732801122323)) (node (lf 16912908460) (lf 765702107344224292) (lf 16912908460) (lf 16912908460)) (lf 16443547813) (lf 3211625)) (node (node (lf 1288063580368977934) (lf 950367283447365652) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 119310502109321) (lf 9002776810074652622884) (lf 119310502109321) (lf 119310502109321)) (lf 17114718415) (lf 918841537642201128))) (node (node (node (lf 1105927) (lf 7822320290746845429784) (lf 1105927) (lf 1105927)) (node (lf 59926403964965) (lf 882793497022201864) (lf 59926403964965) (lf 59926403964965)) (lf 1745107) (lf 16980549869)) (node (node (lf 7527046280383705464964) (lf 1144027563506122780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416622741) (lf 8781478918390379118604) (lf 12416622741) (lf 12416622741)) (lf 1024077) (lf 3227943)) (node (node (lf 954862087250813074) (lf 8265096218100487585864) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 21475344440) (lf 1062940782262845478) (lf 21475344440) (lf 21475344440)) (lf 13282160193960349040680) (lf 3277173)) (node (node (lf 123156108083344) (lf 134155385176180) (lf 123156108083344) (lf 123156108083344)) (node (lf 8634004080183119200394) (lf 8707800041680603316260) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974505) (lf 1135030264486920288))) (node (node (node (lf 79790579942186610048679940) (lf 1134993975837704220) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1400999) (lf 9002812823478508863496) (lf 1400999) (lf 1400999)) (lf 974919) (lf 3162371)) (node (node (lf 13892706443) (lf 9297969747952281223198) (lf 13892706443) (lf 13892706443)) (node (lf 3825639449) (lf 7674674275065304383502) (lf 3825639449) (lf 3825639449)) (lf 942147) (lf 3350935)) (node (node (lf 31337759285257) (lf 8855446078252865290324) (lf 31337759285257) (lf 31337759285257)) (node (lf 112713432342661) (lf 1062947379332612146) (lf 112713432342661) (lf 112713432342661)) (lf 16040960235) (lf 878285499884830736)) (node (node (lf 125906229436549) (lf 1004403883382341674) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062963875027648652) (lf 9002812842170206535722) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 13724936101521842143284) (lf 1080943082922541072)))) (node (node (node (node (lf 1204359) (lf 9298167898639304491024) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1044951124375568440) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192783) (lf 7674728341350577111096) (lf 62128917192783) (lf 62128917192783)) (lf 16577896633)) (node (node (lf 7379454317793767399556) (lf 927840484519739420) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102816485367955) (lf 765699906978791436) (lf 102816485367955) (lf 102816485367955)) (lf 6510288969) (lf 3293453)) (node (node (lf 10805715081) (lf 7822338313941447966760) (lf 10805715081) (lf 10805715081)) (node (lf 16845856947) (lf 7674647256766074994708) (lf 16845856947) (lf 16845856947)) (lf 7315693605) (lf 3244369)) (node (node (lf 7969822190145161576584) (lf 950357387305697292) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57730333745221) (lf 1099005863165591656) (lf 57730333745221) (lf 57730333745221)) (lf 9298240007368016167084) (lf 131952334995484))) (node (node (node (lf 4630814725) (lf 6346436649659320827928) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 7674476113383164837896) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 123709085573325) (lf 16980599019)) (node (node (lf 42333143965709) (lf 1080973869248479260) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864341) (lf 6567806579146423091212) (lf 64325255864341) (lf 64325255864341)) (lf 2056403) (lf 3391773)) (node (node (lf 83418980840614172431630340) (lf 9372080995515052818484) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8523341883) (lf 882795697656070180) (lf 8523341883) (lf 8523341883)) (lf 7047274535) (lf 3195245)) (node (node (lf 8191210140627843104918) (lf 116009618112550) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 8560090981101837107236) (lf 128107668906121) (lf 128107668906121)) (lf 62129856946257) (lf 1144021520219095098))) (node (node (node (lf 9597689991) (lf 8855392002071987912728) (lf 9597689991) (lf 9597689991)) (node (lf 1417387) (lf 1071944681372106760) (lf 1417387) (lf 1417387)) (lf 1744981) (lf 210015244632126)) (node (node (lf 1171471) (lf 1144030862041055260) (lf 1171471) (lf 1171471)) (node (lf 16443154597) (lf 9003074034455920082956) (lf 16443154597) (lf 16443154597)) (lf 1827023) (lf 3195179)) (node (node (lf 1237015) (lf 8265069198701746569292) (lf 1237015) (lf 1237015)) (node (lf 21475344440) (lf 828755800662409258) (lf 21475344440) (lf 21475344440)) (lf 13282160193960214593576) (lf 3449251)) (node (node (lf 417827) (lf 1004400584444756004) (lf 417827) (lf 417827)) (node (lf 59928820162573) (lf 9003056033251550101540) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219) (lf 1144046259834699888))) (node (node (node (lf 79791760605869320014209030) (lf 1008898681950502940) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1564839) (lf 7674728314962298044424) (lf 1564839) (lf 1564839)) (lf 1827033) (lf 3252619)) (node (node (lf 1187857) (lf 8855337962174994251806) (lf 1187857) (lf 1187857)) (node (lf 3825639465) (lf 765699907515662356) (lf 3825639465) (lf 3825639465)) (lf 1990885) (lf 3473729)) (node (node (lf 10330573028832560971784) (lf 9298240000213807661152) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 8412670172896167502018) (lf 882806692772347960) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15772246187) (lf 918841536568459288)) (node (node (lf 8412526037914533249156) (lf 1044951123436044330) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1504262754050629646) (lf 8707691958588081111082) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 16980549845) (lf 8264852992934283558928)))) (node (node (node (node (lf 1597587) (lf 774702701744455704) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 1099000916973879352) (lf 15637749927) (lf 15637749927)) (node (lf 62127843418185) (lf 9002947957855609290808) (lf 62127843418185) (lf 62127843418185)) (lf 2007273)) (node (node (lf 2885804043) (lf 1135006070465789980) (lf 2885804043) (lf 2885804043)) (node (lf 1089970077883973778) (lf 936836692819181580) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 14564368585) (lf 3244303)) (node (node (lf 1204243) (lf 7527172396562072010796) (lf 1204243) (lf 1204243)) (node (lf 12550840493) (lf 7674674278363839266836) (lf 12550840493) (lf 12550840493)) (lf 15906709733) (lf 3473761)) (node (node (lf 12550660251) (lf 1062965519932293132) (lf 12550660251) (lf 12550660251)) (node (lf 99135754527527676485877768) (lf 6567788577942053109796) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1957999) (lf 139648916504604))) (node (node (node (lf 13221568645) (lf 7379508360984463310872) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380117200906) (lf 720657313366704136) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 123709085573265) (lf 16846315707)) (node (node (lf 81000834017446539126980612) (lf 954875276826345500) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740181) (lf 9002776796880513089548) (lf 101716973740181) (lf 101716973740181)) (lf 2056347) (lf 3178789)) (node (node (lf 117108257235091) (lf 9372080998813587701818) (lf 117108257235091) (lf 117108257235091)) (node (lf 8523341883) (lf 1071946882005975076) (lf 8523341883) (lf 8523341883)) (lf 15638257863) (lf 3162479)) (node (node (lf 88521357598865) (lf 122608298491966) (lf 88521357598865) (lf 88521357598865)) (node (lf 8560262138234951729288) (lf 7010591500505180471332) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1657386792662138960) (lf 1135020368882270286))) (node (node (node (lf 11208417415) (lf 9372080980121890029592) (lf 11208417415) (lf 11208417415)) (node (lf 1417381) (lf 6789140484234552836104) (lf 1417381) (lf 1417381)) (lf 119311307415701) (lf 2089213)) (node (node (lf 87420906365067) (lf 1135039055815114780) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228325427) (lf 801728704132038670) (lf 4228325427) (lf 4228325427)) (lf 193520556769360) (lf 3326251)) (node (node (lf 10268893331) (lf 8855446073854818779212) (lf 10268893331) (lf 10268893331)) (node (lf 1630403) (lf 1044928582776586282) (lf 1630403) (lf 1630403)) (lf 16175145161) (lf 3416479)) (node (node (lf 1466531) (lf 1004417077119418404) (lf 1466531) (lf 1466531)) (node (lf 130305886871693) (lf 6789167522324991524902) (lf 130305886871693) (lf 130305886871693)) (lf 9224480056519836713138) (lf 9297843639466133225488))) (node (node (node (lf 84122371432581) (lf 810742494416699420) (lf 84122371432581) (lf 84122371432581)) (node (lf 1958079) (lf 9002947931467330224136) (lf 1958079) (lf 1958079)) (lf 2023635) (lf 3326211)) (node (node (lf 44531361882121) (lf 9371900839435329765406) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622745) (lf 1044923084413141012) (lf 12416622745) (lf 12416622745)) (lf 1990891) (lf 3178821)) (node (node (lf 101715094462601) (lf 116009215262728) (lf 101715094462601) (lf 101715094462601)) (node (lf 8412670172895966150788) (lf 1071957877122252856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727060930637) (lf 1080971123154092056)) (node (node (lf 1035920284480454790) (lf 1098994318964588586) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532717255) (lf 7010591508201761865778) (lf 131405532717255) (lf 131405532717255)) (lf 16443416757) (lf 7527172381168909221904))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8265060158517142978576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 1044951123972915250) (lf 31338833174537) (lf 31338833174537)) (node (lf 1712209) (lf 8707746006181656166450) (lf 1712209) (lf 1712209)) (lf 2023667)) (node (node (lf 110512261177481) (lf 1008900880973791260) (lf 110512261177481) (lf 110512261177481)) (node (lf 1974445) (lf 6051198665889813790732) (lf 1974445) (lf 1974445)) (lf 2023623) (lf 3211529)) (node (node (lf 10805715087) (lf 7822194198753371848744) (lf 10805715087) (lf 10805715087)) (node (lf 172627486793778) (lf 6567779561946705330196) (lf 172627486793778) (lf 172627486793778)) (lf 1876069) (lf 3342661)) (node (node (lf 119309428007061) (lf 1004417075240370184) (lf 119309428007061) (lf 119309428007061)) (node (lf 13490512007) (lf 1098982773421408318) (lf 13490512007) (lf 13490512007)) (lf 110016382146554406048989228) (lf 98966985670684))) (node (node (node (lf 2483101701) (lf 1008889885857382424) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 1062972121565462608) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192777) (lf 9003074065242245660740) (lf 62128917192777) (lf 62128917192777)) (lf 1908953)) (node (node (lf 10403045515) (lf 1080966172666970140) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579221) (lf 6125057699778824273932) (lf 31339638579221) (lf 31339638579221)) (lf 1777865) (lf 3457297)) (node (node (lf 12013723795) (lf 9298239971626505338924) (lf 12013723795) (lf 12013723795)) (node (lf 16912957620) (lf 9002947938064399990804) (lf 16912957620) (lf 16912957620)) (lf 15906676933) (lf 3195235)) (node (node (lf 157232243326990) (lf 950350790772703252) (lf 157232243326990) (lf 157232243326990)) (node (lf 128107132035269) (lf 6789167521225479897124) (lf 128107132035269) (lf 128107132035269)) (lf 17114718443) (lf 1134996726899245086))) (node (node (node (lf 13221666949) (lf 9297969744653746339864) (lf 13221666949) (lf 13221666949)) (node (lf 8633913990596238000266) (lf 765699906710355976) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 8855446076609906966672) (lf 16980599029)) (node (node (lf 112711552868493) (lf 1008919572671741980) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 7674674273965792755724) (lf 134702322573477) (lf 134702322573477)) (lf 794653) (lf 3326245)) (node (node (lf 117110136283269) (lf 9298077857433082495048) (lf 117110136283269) (lf 117110136283269)) (node (lf 140200551866527) (lf 882796797167697958) (lf 140200551866527) (lf 140200551866527)) (lf 1908841) (lf 3506545)) (node (node (lf 123156108132504) (lf 129756533358700) (lf 123156108132504) (lf 123156108132504)) (node (lf 13758980235) (lf 9002839860469435924516) (lf 13758980235) (lf 13758980235)) (lf 16175177961) (lf 1144030866671910996))) (node (node (node (lf 40133852274697) (lf 954849988058529820) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218125) (lf 7674611221371986198536) (lf 15906218125) (lf 15906218125)) (lf 9002984002601856041108) (lf 16980517089)) (node (node (lf 113810124972175) (lf 9297933719155262193694) (lf 113810124972175) (lf 113810124972175)) (node (lf 1515577) (lf 9002749776382260445198) (lf 1515577) (lf 1515577)) (lf 827459) (lf 3522871)) (node (node (lf 711652314142883974) (lf 8855446074954330406990) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 97926681115941660810297348) (lf 882803394237464626) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939) (lf 3473791)) (node (node (lf 88255274378863047984037892) (lf 950352991003951142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 936861435992506508) (lf 9002839861568947552294) (lf 936861435992506508) (lf 936861435992506508)) (lf 13724936101522781798452) (lf 927820693310242832)))) (node (node (node (node (lf 1335429) (lf 8265096187314162008080) (lf 1335429) (lf 1335429)) (node (lf 57728185999397) (lf 1099000916571226162) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535523155985) (lf 9003083062545895768114) (lf 44535523155985) (lf 44535523155985)) (lf 17114783975)) (node (node (lf 7379454313395251101828) (lf 837768490630152220) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 131952939434128) (lf 9002677717688710758412) (lf 131952939434128) (lf 131952939434128)) (lf 6510288981) (lf 3178765)) (node (node (lf 10805715085) (lf 7527082322370501181480) (lf 10805715085) (lf 10805715085)) (node (lf 16845889723) (lf 9002749779680795328532) (lf 16845889723) (lf 16845889723)) (lf 7047258149) (lf 3457359)) (node (node (lf 7969714099905612644488) (lf 1004392886252634124) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729259987013) (lf 1098986071956291652) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590573) (lf 116561319460892))) (node (node (node (lf 4630618117) (lf 6641539518842936737816) (lf 4630618117) (lf 4630618117)) (node (lf 15637881001) (lf 6051162634893771505672) (lf 15637881001) (lf 15637881001)) (lf 101553901350691461298487368) (lf 1108019664322756792)) (node (node (lf 1155085) (lf 927851479636181020) (lf 1155085) (lf 1155085)) (node (lf 64324987412501) (lf 8560027917512914272268) (lf 64324987412501) (lf 64324987412501)) (lf 1827019) (lf 3293461)) (node (node (lf 29139004497941) (lf 8265096207105371308084) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 801730904363253796) (lf 1564735) (lf 1564735)) (lf 15369543845) (lf 3309929)) (node (node (lf 88521357615247) (lf 1062965520469164052) (lf 88521357615247) (lf 88521357615247)) (node (lf 128106595131529) (lf 6789203550022498926628) (lf 128106595131529) (lf 128106595131529)) (lf 9372026984762366017742) (lf 1008913530458210348))) (node (node (node (lf 1006706695) (lf 7822338305145354944536) (lf 1006706695) (lf 1006706695)) (node (lf 59926403964941) (lf 936836692550746120) (lf 59926403964941) (lf 59926403964941)) (lf 1728707) (lf 2089087)) (node (node (lf 918828891648401546) (lf 1008922871206674460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443187381) (lf 9002839847275296391180) (lf 16443187381) (lf 16443187381)) (lf 630813) (lf 3309863)) (node (node (lf 7822230218758660702340) (lf 8855446071655795523656) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 21475344440) (lf 1071947981517602854) (lf 21475344440) (lf 21475344440)) (lf 108807456308923179341512744) (lf 3309941)) (node (node (lf 303139) (lf 950352990869733412) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 8781587017975575740452) (lf 1679437) (lf 1679437)) (lf 16175145169) (lf 1144037461594194016))) (node (node (node (lf 79791760533807327459983364) (lf 1144001175226662940) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1564843) (lf 7674674271766769500168) (lf 1564843) (lf 1564843)) (lf 974871) (lf 3187075)) (node (node (lf 10671480967) (lf 9371783745845017919518) (lf 10671480967) (lf 10671480967)) (node (lf 466985) (lf 8781587005880947834894) (lf 466985) (lf 466985)) (lf 106994141370981130044981282) (lf 3375425)) (node (node (lf 10330428896601853558792) (lf 9298167936022699835476) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 117111478853765) (lf 1071954578587369522) (lf 117111478853765) (lf 117111478853765)) (lf 16846282987) (lf 107212047613968)) (node (node (lf 6641602578041397330052) (lf 950363986388828202) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695823) (lf 7231952432688632627242) (lf 1695823) (lf 1695823)) (lf 16980549875) (lf 1134986279256293392)))) (node (node (node (node (lf 1597575) (lf 9371954874934276915216) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 1062965522885083192) (lf 101716168335525) (lf 101716168335525)) (node (lf 53331750412305) (lf 8707746009480191049784) (lf 53331750412305) (lf 53331750412305)) (lf 2023657)) (node (node (lf 1138699) (lf 954862082686615580) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 801728703997820940) (lf 133603213615283) (lf 133603213615283)) (lf 6510288921) (lf 3326221)) (node (node (lf 114909770817673) (lf 8265096200508301541416) (lf 114909770817673) (lf 114909770817673)) (node (lf 12550758555) (lf 8707664924895688933396) (lf 12550758555) (lf 12550758555)) (lf 7852564549) (lf 3359063)) (node (node (lf 7969822190145161560200) (lf 950360685840629772) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 57729259970569) (lf 1071986464424575084) (lf 57729259970569) (lf 57729259970569)) (lf 9298240007368015970476) (lf 131954482479132))) (node (node (node (lf 9463472261) (lf 6641584554839210524696) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 8707493781512778776584) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 114912858316945) (lf 16980598971)) (node (node (lf 42334217707533) (lf 1135017065582231580) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 6789167508031340363788) (lf 64324987297813) (lf 64324987297813)) (lf 1728667) (lf 3359007)) (node (node (lf 83418980840616371454885892) (lf 9298113878533520130106) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 516127) (lf 936838893184614436) (lf 516127) (lf 516127)) (lf 7449927719) (lf 3244397)) (node (node (lf 8191210140627843104910) (lf 116009886548010) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443769540) (lf 8707664933691781955620) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856913489) (lf 1144026468625399884))) (node (node (node (lf 10134560903) (lf 9298113859841822457880) (lf 10134560903) (lf 10134560903)) (node (lf 11611234445) (lf 1098966279136378888) (lf 11611234445) (lf 11611234445)) (lf 7852433429) (lf 1720444884563640382)) (node (node (lf 43432789811215) (lf 1080987063388209180) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154581) (lf 738678309348737038) (lf 16443154581) (lf 16443154581)) (lf 2089183) (lf 3244331)) (node (node (lf 2080579607) (lf 8855365009061525962828) (lf 2080579607) (lf 2080579607)) (node (lf 2621496) (lf 855777398426681386) (lf 2621496) (lf 2621496)) (lf 15638257833) (lf 3187075)) (node (node (lf 1351843) (lf 950360687451242532) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 8781713118765142343716) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515) (lf 1144052854756982908))) (node (node (node (lf 79791760605869320014209028) (lf 1080956277062172700) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1368207) (lf 8560226073697495678984) (lf 1368207) (lf 1368207)) (lf 1777863) (lf 3285391)) (node (node (lf 9346855575561) (lf 8265069173412979130398) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639449) (lf 801728704534691860) (lf 3825639449) (lf 3825639449)) (lf 1876163) (lf 3506497)) (node (node (lf 88520954929301) (lf 9372026976508780085344) (lf 88520954929301) (lf 88520954929301)) (node (lf 7822338331541218279556) (lf 936849888300892216) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9224444023324234301610) (lf 927848735823216664)) (node (node (lf 8412526040113556504708) (lf 1062965521945559082) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912858300615) (lf 9002839863767970807850) (lf 114912858300615) (lf 114912858300615)) (lf 16980549813) (lf 7600815242275805528080)))) (node (node (node (node (lf 7158066364012550996100) (lf 810731499300290584) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 950373883738456132) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388905489) (lf 8707908139066776682552) (lf 44535388905489) (lf 44535388905489)) (lf 2007225)) (node (node (lf 9597722763) (lf 1144013269854748700) (lf 9597722763) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 1044923083876270092) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777877) (lf 3293455)) (node (node (lf 3422724115) (lf 7822320301741961707564) (lf 3422724115) (lf 3422724115)) (node (lf 16980074677) (lf 8707691946493453205524) (lf 16980074677) (lf 16980074677)) (lf 16443580645) (lf 3490145)) (node (node (lf 12550627467) (lf 1062972117002059788) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485861384) (lf 6789149506826970382372) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 69826572574799) (lf 139651063988252))) (node (node (node (lf 10000375941) (lf 7527082313574408159256) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 7674512142180183867400) (lf 12550774955) (lf 12550774955)) (lf 123709085556937) (lf 16846250171)) (node (node (lf 81000834017453136196747268) (lf 1008918473160097820) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702591025331) (lf 6789203536828359393292) (lf 134702591025331) (lf 134702591025331)) (lf 1126021966727823514) (lf 3195173)) (node (node (lf 117110136283283) (lf 7600977402648716738632) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 1098968479770247204) (lf 69823216705567) (lf 69823216705567)) (lf 15638257831) (lf 3285391)) (node (node (lf 123705863954585) (lf 116011631378500) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769480) (lf 7231952429390097743908) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175194345) (lf 1144027568137027662))) (node (node (node (lf 13356032135) (lf 756691601501437980) (lf 13356032135) (lf 13356032135)) (node (lf 11611185293) (lf 7674584199774221926408) (lf 11611185293) (lf 11611185293)) (lf 134704470204565) (lf 2089201)) (node (node (lf 9731956875) (lf 1144046255204073500) (lf 9731956875) (lf 9731956875)) (node (lf 3825623079) (lf 828750301896310798) (lf 3825623079) (lf 3825623079)) (lf 15101206689) (lf 3162419)) (node (node (lf 10671562903) (lf 9298167931624653324364) (lf 10671562903) (lf 10671562903)) (node (lf 1663171) (lf 1062942981286101034) (lf 1663171) (lf 1663171)) (lf 16175145129) (lf 3359103)) (node (node (lf 1351717) (lf 1062972118612672548) (lf 1351717) (lf 1351717)) (node (lf 130306155323589) (lf 6789203551122010554406) (lf 130306155323589) (lf 130306155323589)) (lf 2007157) (lf 711647907975233552))) (node (node (node (lf 110510650499205) (lf 837764092583575580) (lf 110510650499205) (lf 110510650499205)) (node (lf 1958031) (lf 9003074032256896827400) (lf 1958031) (lf 1958031)) (lf 1728663) (lf 3350935)) (node (node (lf 1225023080250851336) (lf 9298167906335885885470) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12416524441) (lf 1062937482922655764) (lf 12416524441) (lf 12416524441)) (lf 1925315) (lf 3195205)) (node (node (lf 88520954912905) (lf 950352988990685192) (lf 88520954912905) (lf 88520954912905)) (node (lf 1630279) (lf 1098979474886524984) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 1144021517937393688)) (node (node (lf 1384489) (lf 1099000916034355242) (lf 1384489) (lf 1384489)) (node (lf 8191291231262545068174) (lf 7231952437086679138354) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664330421) (lf 7822320286348798918672))))) (node (node (node (node (node (lf 1106053) (lf 8855355968876922372112) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1062965522482430002) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535523156041) (lf 9002893911361545863218) (lf 44535523156041) (lf 44535523156041)) (lf 2089207)) (node (node (lf 110512261243017) (lf 1080958476085461020) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384593) (lf 6567707499954620760076) (lf 1384593) (lf 1384593)) (lf 1630359) (lf 3227913)) (node (node (lf 14026940559) (lf 8264916056523206393896) (lf 14026940559) (lf 14026940559)) (node (lf 12819325107) (lf 6789140490831622602772) (lf 12819325107) (lf 12819325107)) (lf 7315726437) (lf 3424585)) (node (node (lf 101715631349897) (lf 1071972718918615048) (lf 101715631349897) (lf 101715631349897)) (node (lf 13893165191) (lf 936856485370658884) (lf 13893165191) (lf 13893165191)) (lf 110016824868412175078228012) (lf 112163272884252))) (node (node (node (lf 4630585349) (lf 1080947480969052184) (lf 4630585349) (lf 4630585349)) (node (lf 101716168319113) (lf 1099008065611399276) (lf 101716168319113) (lf 101716168319113)) (lf 53331750363153) (lf 1908921)) (node (node (lf 11476885643) (lf 1135009369000722460) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 6567779557548658819084) (lf 64325255864371) (lf 64325255864371)) (lf 14564270233) (lf 3522833)) (node (node (lf 12013756563) (lf 9372080991117006307372) (lf 12013756563) (lf 12013756563)) (node (lf 16912957612) (lf 9003074038853966594068) (lf 16912957612) (lf 16912957612)) (lf 15906676901) (lf 3309923)) (node (node (lf 157234323775510) (lf 950352989795991572) (lf 157234323775510) (lf 157234323775510)) (node (lf 114912455598217) (lf 7674611236765148987428) (lf 114912455598217) (lf 114912455598217)) (lf 140203773452495) (lf 1135014319085289502))) (node (node (node (lf 13221798021) (lf 9297996766251510611992) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 801728703729385480) (lf 1417261) (lf 1417261)) (lf 8855446076609906933904) (lf 2072821)) (node (node (lf 774698310208405636) (lf 1080977167783411740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 8560117989505461846028) (lf 134702322573461) (lf 134702322573461)) (lf 1024085) (lf 3162407)) (node (node (lf 810731505810817156) (lf 8265069196502723313736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 17114325151) (lf 936839992696242214) (lf 17114325151) (lf 17114325151)) (lf 62129453998121) (lf 3539313)) (node (node (lf 123156108132496) (lf 129757338665068) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772278987) (lf 7674701308757696561188) (lf 15772278987) (lf 15772278987)) (lf 1974509) (lf 1080987068958376032))) (node (node (node (lf 40134926016521) (lf 1008893184392282140) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611185293) (lf 7674647250169005228040) (lf 11611185293) (lf 11611185293)) (lf 974937) (lf 1974497)) (node (node (lf 13892722831) (lf 9371720695450234617886) (lf 13892722831) (lf 13892722831)) (node (lf 466997) (lf 6789167509130851991566) (lf 466997) (lf 466997)) (lf 876647) (lf 3359035)) (node (node (lf 1253401) (lf 9298167932724164952142) (lf 1253401) (lf 1253401)) (node (lf 97926681115943859833552900) (lf 936846589766008882) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742763) (lf 3506559)) (node (node (lf 88255274414891845003001860) (lf 950357389318963242) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1062963875027697804) (lf 6789203553321033809962) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 13724904574675183108148) (lf 954842291477118992)))) (node (node (node (node (lf 1597573) (lf 9298113855443775946768) (lf 1597573) (lf 1597573)) (node (lf 57727112224777) (lf 950367285863284792) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750412361) (lf 7674701319752812838968) (lf 53331750412361) (lf 53331750412361)) (lf 2023669)) (node (node (lf 7379454317793297612932) (lf 900818886352863260) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3959857203) (lf 738678309214519308) (lf 3959857203) (lf 3959857203)) (lf 5973385289) (lf 3195149)) (node (node (lf 114909770817677) (lf 7822230227550390878248) (lf 114909770817677) (lf 114909770817677)) (node (lf 12550824107) (lf 6789167512429386874900) (lf 12550824107) (lf 12550824107)) (lf 7852630117) (lf 3490127)) (node (node (lf 7969822190145161576596) (lf 950352989259120652) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 57729796874309) (lf 1098992669026058320) (lf 57729796874309) (lf 57729796874309)) (lf 139104127393965) (lf 123156241842204))) (node (node (node (lf 2483200005) (lf 8264852997332330070040) (lf 2483200005) (lf 2483200005)) (node (lf 15637749897) (lf 6272523563778688778248) (lf 15637749897) (lf 15637749897)) (lf 101553901283135817486237712) (lf 17114833147)) (node (node (lf 42332338626571) (lf 954873077803057180) (lf 42332338626571) (lf 42332338626571)) (node (lf 31339638464533) (lf 9002749775282748817420) (lf 31339638464533) (lf 31339638464533)) (lf 1826971) (lf 3424537)) (node (node (lf 46731190542357) (lf 8855392017465150701620) (lf 46731190542357) (lf 46731190542357)) (node (lf 516155) (lf 828752502127525924) (lf 516155) (lf 516155)) (lf 9003074085041038983332) (lf 3342697)) (node (node (lf 105014166282395) (lf 116009483894820) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107668971721) (lf 7231925407792333471780) (lf 128107668971721) (lf 128107668971721)) (lf 1974385) (lf 1008913531397734458))) (node (node (node (lf 2617319431) (lf 7822347312344609701912) (lf 2617319431) (lf 2617319431)) (node (lf 59926403915789) (lf 1044923083607834632) (lf 59926403915789) (lf 59926403915789)) (lf 1990867) (lf 210015244697710)) (node (node (lf 918828891447050372) (lf 1080980466318344220) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973625493) (lf 8707800028486463782924) (lf 101716973625493) (lf 101716973625493)) (lf 1024029) (lf 3326247)) (node (node (lf 954862087049461892) (lf 9371954905720602493000) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 21475344440) (lf 1098969579281874982) (lf 21475344440) (lf 21475344440)) (lf 13282128667113555558440) (lf 3342709)) (node (node (lf 319523) (lf 1004396186398179364) (lf 319523) (lf 319523)) (node (lf 59928820162629) (lf 9002947946860493013028) (lf 59928820162629) (lf 59928820162629)) (lf 1974481) (lf 1144037463741677664))) (node (node (node (lf 79791760605864921497911300) (lf 774711497837576220) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400975) (lf 8707691939896383438856) (lf 1400975) (lf 1400975)) (lf 1540295949652901910) (lf 3195139)) (node (node (lf 13892706439) (lf 7600959365160463040542) (lf 13892706439) (lf 13892706439)) (node (lf 466969) (lf 738678309751390228) (lf 466969) (lf 466969)) (lf 1892581) (lf 3408193)) (node (node (lf 10330573028832560988180) (lf 9371954912317672259668) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 125908377247941) (lf 1098976176351641650) (lf 125908377247941) (lf 125908377247941)) (lf 16040943819) (lf 107212584484888)) (node (node (lf 8412526040113757855906) (lf 950367284923760682) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 61028331806735) (lf 7674674290458467172394) (lf 61028331806735) (lf 61028331806735)) (lf 16443662549) (lf 1143993478645252112)))) (node (node (node (node (lf 1204363) (lf 9372080975723843518480) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1062972119954849848) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 9002893914660080746552) (lf 62127843434513) (lf 62127843434513)) (lf 2023609)) (node (node (lf 1006739467) (lf 1008905279020367900) (lf 1006739467) (lf 1006739467)) (node (lf 837768498751226002) (lf 828750301762093068) (lf 837768498751226002) (lf 837768498751226002)) (lf 5973286937) (lf 3162383)) (node (node (lf 14026940553) (lf 9371954888128416448552) (lf 14026940553) (lf 14026940553)) (node (lf 105015911276715) (lf 9002812830075578630164) (lf 105015911276715) (lf 105015911276715)) (lf 7852564517) (lf 3318163)) (node (node (lf 10671579283) (lf 950367282910494732) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874249) (lf 1099008062188847212) (lf 57729796874249) (lf 57729796874249)) (lf 9298226494919463764140) (lf 138549404860444))) (node (node (node (lf 10000343173) (lf 7822176175558769311768) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 720654014831771656) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 123709085573321) (lf 17114816755)) (node (node (lf 42334217805837) (lf 1144024264971190300) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622771) (lf 7674611223571009454092) (lf 12416622771) (lf 12416622771)) (lf 2056395) (lf 3490079)) (node (node (lf 83418980840616371656237060) (lf 9298167921729048674362) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1040447) (lf 1044925284241702948) (lf 1040447) (lf 1040447)) (lf 16040927463) (lf 3309933)) (node (node (lf 8191210140627843072142) (lf 122606956314666) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 7969930299079227113608) (lf 8781451909986754379812) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722695761) (lf 954876383787122766))) (node (node (node (lf 11208302727) (lf 9371900836136794882072) (lf 11208302727) (lf 11208302727)) (node (lf 11611234469) (lf 6272631650169745866760) (lf 11611234469) (lf 11611234469)) (lf 64327135043605) (lf 17114718399)) (node (node (lf 9961376916589078724614) (lf 1135030259721961500) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 134702322458773) (lf 747685508603494414) (lf 134702322458773) (lf 134702322458773)) (lf 1826975) (lf 3260715)) (node (node (lf 204823) (lf 8265096220299510841420) (lf 204823) (lf 204823)) (node (lf 565315) (lf 882798996190953514) (lf 565315) (lf 565315)) (lf 15638241481) (lf 3219847)) (node (node (lf 1368227) (lf 1004403882979688484) (lf 1368227) (lf 1368227)) (node (lf 114912724082829) (lf 9003074047650059616292) (lf 114912724082829) (lf 114912724082829)) (lf 16577880243) (lf 1144052856904466556))) (node (node (node (lf 84122371432583) (lf 1134999473395925020) (lf 84122371432583) (lf 84122371432583)) (node (lf 1958055) (lf 8707800026287440527368) (lf 1958055) (lf 1958055)) (lf 1777815) (lf 3293443)) (node (node (lf 44531361898509) (lf 8855364983772758523934) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825541145) (lf 828750302298963988) (lf 3825541145) (lf 3825541145)) (lf 1990887) (lf 3522881)) (node (node (lf 84122774184073) (lf 9372081019704308629600) (lf 84122774184073) (lf 84122774184073)) (node (lf 8412634141899923931268) (lf 1044936279357980728) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1941613) (lf 954870333587488792)) (node (node (lf 1368103) (lf 1062972119015325738) (lf 1368103) (lf 1368103)) (node (lf 131405666967755) (lf 8707800044979138199594) (lf 131405666967755) (lf 131405666967755)) (lf 16443547861) (lf 7822176171160722800656)))) (node (node (node (node (lf 1089541) (lf 837753097467166744) (lf 1089541) (lf 1089541)) (node (lf 128104447402121) (lf 1062965523690389572) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192781) (lf 9003074058645175894072) (lf 62128917192781) (lf 62128917192781)) (lf 16443580633)) (node (node (lf 10403029131) (lf 918836583665713180) (lf 10403029131) (lf 10403029131)) (node (lf 1089973376418857106) (lf 1062937482385784844) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 14564368537) (lf 3326223)) (node (node (lf 10134659219) (lf 7822338316140471222316) (lf 10134659219) (lf 10134659219)) (node (lf 16980074669) (lf 8781478922788425629716) (lf 16980074669) (lf 16980074669)) (lf 15638241477) (lf 3514795)) (node (node (lf 837756402512576650) (lf 1098994316951322636) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 128106595147973) (lf 8707610890496253411364) (lf 128106595147973) (lf 128106595147973)) (lf 13503521126143666995278) (lf 927848736225869854))) (node (node (node (lf 11074117765) (lf 7822230218754297856024) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 8707529810309797806088) (lf 129205167038635) (lf 129205167038635)) (lf 114912724066449) (lf 2072701)) (node (node (lf 112709673787531) (lf 1080976068271767580) (lf 112709673787531) (lf 112709673787531)) (node (lf 12148170917) (lf 8707664920497642422284) (lf 12148170917) (lf 12148170917)) (lf 794709) (lf 3227941)) (node (node (lf 99516071190661) (lf 7822338331533634011208) (lf 99516071190661) (lf 99516071190661)) (node (lf 8523341855) (lf 765703206855852070) (lf 8523341855) (lf 8523341855)) (lf 16040911047) (lf 3342703)) (node (node (lf 123705863954577) (lf 122608701145156) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560262142083443753096) (lf 7674674287159932289060) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1974511) (lf 1008922877850550356))) (node (node (node (lf 7305658333200028598407) (lf 774706000279355420) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906218149) (lf 8707601867903835865096) (lf 15906218149) (lf 15906218149)) (lf 1098997070630109380) (lf 2089185)) (node (node (lf 113809185431691) (lf 1144052852273938460) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228325415) (lf 882793497424855054) (lf 4228325415) (lf 4228325415)) (lf 1013431976446263456) (lf 3227955)) (node (node (lf 10268893319) (lf 9371954907919625748556) (lf 10268893319) (lf 10268893319)) (node (lf 1613893) (lf 1071950180540858410) (lf 1613893) (lf 1613893)) (lf 15638012073) (lf 3383707)) (node (node (lf 29140078370853) (lf 1071972720797663268) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724033677) (lf 9002812839971183280166) (lf 114912724033677) (lf 114912724033677)) (lf 68727329415253) (lf 774698303697944592))) (node (node (node (lf 92919001325701) (lf 900814488306286620) (lf 92919001325701) (lf 92919001325701)) (node (lf 1071961176328683662) (lf 6789041407241773760524) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 1827015) (lf 3514795)) (node (node (lf 1225023080250834952) (lf 9371954882630858309662) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 101716906541208) (lf 1071944682177413140) (lf 101716906541208) (lf 101716906541208)) (lf 1925283) (lf 3227973)) (node (node (lf 101715631349909) (lf 950357387037261832) (lf 101715631349909) (lf 101715631349909)) (node (lf 5302198343) (lf 882809991307231294) (lf 5302198343) (lf 5302198343)) (lf 62129722466349) (lf 107212987154460)) (node (node (lf 31338833174565) (lf 950360688390766642) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297806) (lf 8707691962986127622194) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9298262528114529304756) (lf 8265042144118633463824))))))
set_option maxRecDepth 524288 in
private def p19439 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29dc0bc824b18c505e63a58a7703d629740bc82bd14f6145c1bd8301039a0614519802b056e0c3c5328567013208e430f86d5056a1d4451e86bf03ca07f463282fe830b09841bd81db03d629744c18985030a007c019802f14e628f415d8c2b0bb2323e1888c61897a027c648418582f20af453d81db03d629744c18985191e318415082b5053628f42ec803d029e051c0c284bd013e117c648c3d9019d31860f58a5d02f20af453d851706f607340f48c630d761d54368874b14ee07ac52e837b060207346304c8f86220dea642cc590d750af60ed82bd0baa0a6a3a5c2b704c6192419547358e2e1c0a311c1eb14ba092463146138d961aea1edc6bb0eaa1b440f58a5d039a09ec642823482f30dec0f58a5d1306261400b800b024e05e4123830f06262994124824b146629dc067829387b612f20bcc1eb14ba048c51e802f06f60a4c18081cd130626140bc830f14ca187c15a8a7b0e6a29dc63086d50ea21afc0f281fd0c42188c53a86130406298239ac2630c960caa30fc1eb14ba07340f486bb0eaa1b4411a82330ad2026c53c827d14710dee0ed81eb14ba073415b861f05320a5c27985010ba21754005812314f628f428b802f056a07a435f86c10ea21cf439a874b06420c9412982630c7e299453b85e90ace114c22b858706f629ca336c21703f501762b380990cda0172645c12318cf00f40a3462b87b212f230fc2b7048e0c82308c5670b0d0dee1e6837a8baf09541224385870a00722c5c35708ae0d922c4c1db185505e60f58a5d0a2e29ec0f58a5d0a1a188453a405d80ba298435d81eb14ba00ac1318a770a2630a40ff820314da189c53a405d8df61aec0f58a5d005629c44c1898503ae05e453a853d1916299c2c482a10c2230a40fe8c8f14e6319c53b858b14f60ac415a8a6d147a07ec615805b00ba175c315848a8b1729cc0fe85d50b8a146c1ab85610c3e0e2c1db836506b6114c2c585fe98cf0d5c0f58a5d0d7600ac61481fd0e621bec2b38c6707aa178c2d7836314f60e2c28e8560991f0a840f58a5d191e29ec3108a6d055e28f4091804508ba053a647c51f054214f40eb81eb14ba260c4c282b5147a07ec615828500b6175c1cf85608c230a840f58a5d0a0a144c28b851914ee29ec53985d506b2162c2ff862108ba29b41578a3c8b1314f40eb81eb14ba07344c1898503d2078428285130a2e14640fe8a7714f629cc2ea83590a0616242b08611073e016c0fd4c8b82f229d435d81eb14ba00ac0e68c8b03d2145c53d82db0c4229b2645c17914ea07ac52e82a3055629b43108a7a82f31cc435d81eb14ba00ac0e6850d185207a40fe820d14da098c53b81790b6209dc53c41798ace0a840eb81eb14ba260c4c2858518ce0f345398c8b14ce0bfc254861314f60ad451e8c2b02f2185c27b848b191b01740fd461383ae1754309829b002604940fd85430915322e0f58a5d05520aac51e8a7b0adf01142b7474f8baa30aa33ec67d0e9d322604c8567046d1a3e3ab868e990f1b543398c46990b15a453c466b8cd60012337c66f0009320e3a487570e5532061ac83e106f531fe1ab851508ae0d9a63ec1d500860b440fa4c7b8936118a36ec7550db931e60b886818d021ac263bc5e9026a31d633c874c98e70d641bd4c718a6e1582637c70118db1cf43a54c6b8ba619d638086750e96179a634c4530bcd099e0ea803f04ce07b2633c56703a202641ea85850e6219b633686d1046d1ce633e87388d971d5436341f383aa011c29681f28bc7143c1ab802d07aa0d9c2f185868ce719cc3654c6582fe2932631c30f14c931862b3823498bf0b7c5304c5583aa175429581f500160a6a624c6c90e471d5c36941eb9892315462482130e46096c6278a7303aa07bc0f581ec8e47096c3918a6d05b60afc5334c5d84d6299262bc2df14e11b8633a86e09893298412d872314da315c53382df14e2075415f8c4898b70d64023852d06ed1ab61ac80470a5a0de2232c49d08c919e633c86ac98b31d543684c5784b61c8c16e8a6c98ab09cc5384737821a293205ec587017a1cdc349c7170d25314e34886ff8ea21bfa628c5d505391c8e11081d5189e29cc62881eb059207ba0f5c043147a00fc519801f00160d5c0ea84f30a0a1484293852b03d629d453b8a7b07aa115c1b386fb0dfe19b433986d10e461cd46298a6503a2159c04c824d0472161c180863f0651314e138826b14f229842b28531039e13b42e9829b14cd314611081d5059207b2627c1d5008e14b40f84c4d8ea21afa625c513005e07a2054c57301520912624c307052e0a6400584f303e9166624c84de8b2b16542788598988f074402881f8988b1d7c35a4c43809e14cc0fc4c4189a210cc1e083fc8753028412a80c6873f0ea41cf848a8c7b15b42d6463b8c7a18ec28143bf833200721dcc3bf08ea0ee22b7c35908ba14a41bd456d8ade15b425e4c3f894e06422a9c4a7032515462a984e10aa130f61e4840298770884599470f84422a3a33fc67f0e1d10c62698381078210c41fe4c398702100261bc651186b1adc38f8766832b15cc25e418b832a11dc0c540a7862a029c1224c338a6215a42cf458d82c2065c0dc458b8b1616342814c31833606ca617c335014705640d3409f813e028c25e4c2d89fe13c402181f49857048c14d4c29839a0792613c03d0191) (ReplayFast.packedGroup 6 0xdca1bcc35906f1176e22785da814f076405341ef83aa07ba0f8c1d503e107b60ea81ec83f7075c0fd44df89a2137a230c44b08c10f2e1ae83ca86eb0d641ba437786b20dda1fec4d307f90e261ad8388848b076412243ff89a60ffa200c4d30801100e26984028cb3135432c41eb83d6297202ec05d14cd0a760ed829c853f076c14f429b83b60a6a14bc1db052d0a660ed8298836f135c0db41b189ae06c231bc4d7186106ce26b81b2836b135c0da460b8c1618da054c1d90151163626b858c8373135c0dc4c9787820f9a64ac03501113246269838109151d3e26b874e92130e8c24545a18b422992419c15d12111d4e0ea88328c6718cc31885028e0f10d41f146f98ea61c1a358cc7b02e10e6635883990df21c2236fc7510dbd0cee19d8c90992711a42338c369923180c3284c8d86761d2a2fec49f0bf930e626b80f11871241e64483548d5f241c357439b86fe0e6a231c49d08c519de00287170ced17f62fe84fe98bf112c62f40a3867e028a483c753120d1a9e37c86a68d4729ec351470b8ebe1c2a0b9c035018d05b60b9846902d90f8626881bd07c132260b78c7b94f61bc2231c44b08c5117e225845e862f112c18b47418e861d02483c6f106a9187e22585fd18f5118e2f9846285db0bb41a7412f892204ba06dc15d09ae06ec0d88193031e036c09c807a89ff112c4834145866205541a784ff0c3d04f60a2813d003931961e084bc986f30dc0d3475b89c60d4238ac0830aa501ee03d807700391ba63ad86e88dc71d7c371446f8ebe1c542374c638c1618342814c5f893e118a37bc6f90ded31763b2870d8e861c32485c06502e104be097816e9213135c1a28c30920f050c23148e18a7a1582437c09f003920ce29081ee8da31b44051459990de2424485859911c2241c419437b88960dea470c90911c2242a483c1bd098a241a3aec7190ebe1d743694c5781c6072a2ccc90912161664419c83318970bbc35b45999212242c2cc88e191c230d63688c2e8b3321bc539859906411ae637c86b89857110426f4a7b8ea61aba53cc6090c0a140a53bca3d0da330d436846b7866e1adc36944e389c61d7253ac4d7068230c2539c4d707c30d041f04a71807a051c00b80ce8c6f113c31b85da9213196c32f89090986241a232c44b08c91ad64c1875f0d6a30ba532c4d50c720d1432c4a618896118a22fc36908bd28f60ac861e8e3f112c22f471d8e3e1c7251cc123052d024e0ab816e81230244003809294670bbc1a749858d6a1d7c4c1c6ed06a124162f785f7120716942d485028bf30bbc1aa45f18be217e428147598952063a171c2eb05c51d3e0cc80db03611d2e14783048dcb1be43724737869e1c7438f86f48e071d7c3ae46d38c060cdc32846d18c060cfc32846c78be617ec19546bf8ca21ade3ae875f0d671bb41a746238eb61d6230fc331034d176631f83268baf1c7c35b459985f612a40ae818f0286132448245438eb61aca2a0c335185e0d3c27fc6b509c71d7c37643e182ba30c21edc4d10b310dee24e8462862f0da423042c780de1b1c3aa86828527150c2a0848a846b075c2a18c8c846713ec27f81270539079601e80ce83c718fc19241e183b202842eb417985420caa068c101018d0176068805d060e0b1a02ec1eb14ba078c519802b02f203440e6805d06020c5c3118a6507b6078202ec05d0c3e07ac52e81e31466073451e823314ee093c62586bb0eaa1b440f2423380ba17620f1c17901a201740f58a5d03c60b1c1368a650466092c53b832105861b4c1608a7b0d8628f438b802f0e06293408680cd079a0f8463f8a72846703440f1826d14ca0b1c0bc81eb14ba09cc13c8a6106f628e20f1c30701a105e6068817914da07ac52e81ff04e62982068c4e303c6188c519805d03d629744c18985061e0c4c1888a65049629dc1498737019b033400480d083c701740f18235058207ac52e805d14e2078c35f8a7b0a2e08d415084e3060205e453681cd147a00bc18781e914ca1aec3aa86d104660cd417788e1106605742548190846705e453681eb14ba07340ff8a6104ea28e404d82328d7f0b0c11ac17914da076c0f58a5d0e9e0bb448141e394e205e45368c5f03fa1d2c53284e3060205e453681db03d629740e6821b14ea143413b8a790ad208d436a87510d7e078c150874f855e0ac451e874f14f51d2e18784e283cb07ac52e81cd03ca322453246d383d629740e682c3058229ec51e8517005e079a271c05d09c629dc2ecc649064d138e27181eb14ba0b1c02e817914da07340ff8a6104ea28e42ec826b14ca159c04d82370daa1d4435f8c4b147a187e16083208bb307ac52e824b18b9138e27181eb14ba144c1638a7102f229b40e681e30d761d5436881e514ca159c16f8a6104ea0af451c41e582f2079453644e383d629740bc8a6d0496079453242c782f229b40f58a5d055e0ac451e8a7b03b60b1a02ec4e314c2094c532827300b9138e1298a65048e05e453681eb14ba07fc02e827914720dec15082af056228f453d85d50b110dee02881cd06f607e427084e703c6321415e437b839a1b1c36487550eae1aec36981e309c60af202ec24703d629740e6826304c229dc02e8a32858f048c1638c50857b026c11b42bb894a157c31641e584d609b462b8a60830b0d5c1ea836682f30dec0f58a5d0e96)) (q (ReplayFast.packedGroup 6 0x35261ef8cac877f0f0421a83e686db1bdc1a8404986da1cfc1df8ce70091069e4c281a69a8f03546554d458866137a1b7c36f1641350e4b785fd126131fe1238c7e86e714941b944998ce61a421c2c49914c10d6e1ad83848d1f1a3c34247d98de20d4a1edc43b07b50b1e0e7804f058d0a4e14981fa80cf20dc03387d8993f011c64f46a38d4603f2681c123053903ae2d580ea99bf02a425e4755874a1d5252ec053011120064008b78933b14ac12e899c90032bf40b58a5081bf0e0406f4419883220023a0c7410de523b619b832f11d9202612284f103e91e9e1ad844d09151e2e2bf85b88ec309dc139865880bf057c02f46e9877a0edc28f8c728cff108c20f840b10110c163b086e9060901d63c5878d003901ce33f85ba800301cc000807481d703ac52e47a58f4a1e9c00e44b98682337a23ac43b09be11d423b83fd097206c20a8c15702a1252649e894899eb104c6814a09806e33d226ac4d51411325610c8c9482cb01540b24be980722fa20c2c02d0309333e24c846085af0b5c6674295852a182a6a0c59d0ca532ae4c281a89453103c655474f8336135c31a84bc80f706ec0ae81930e9e01ea504c44d06b612a4303848a93bb28244ee82ab14512c8624c871e961b2c1459082a3161934fe11181f099bb33742a9433d867a194423681a69a7708944e74cf3893a11821e4caf505562bba06fc0df07920ff2651c55519453206020852519010a462ba8502839f073c1484c9582163252670cce10a9527de01f8cf2939f14844cec03f03e111ce268848309ae11cc69d818e84ff040413f4991939e2644125899c939f092412789f6931b26344e7824d13b934de2e981d284531484114803903e1087e10f8d369a7b0a1c2cc4d218b8a0a324ddcd2113750306060801c82ff05fc0e24d3b838e04240c84d398a7a07ea69bc53d1a6b015c0fd4d338ace08da0b7c56902dd34c62b285849a5f0fbc6194d2d806e0232695c16700d534a607a804d00d5349e3098d1a9a4b18fc691c5170ba61792690c33709aa135c197833511d9345e0278d169a3f0e5c2a64d1d8ad208da68dc0511a2d346602881f89a2f14d40fc4d158a6607e2689c1f91a231534687c7170d9d3216642823682cb05dc0b24c53805a0d8c62980b89a1b00946144d0b805630a2684c06f0e0a1a2a683c4a3038230aa682c5d5053525264a48943081e255249ec41f1279340e2058411128124f620984251279252620484191291023e02a8177011d326e24e8c9a9a030eb428f803b06f1029609080a5003933fe24984da99fb1564316408f806e023a67dcb2d1682080c5b44cf9820204441fe4cf7800e004c0a44cf582fa0222679c52703e11a9e353872099e314ac0f74cef807e07b2600c24b15f92fa611181ec95672acc5f4824b04922afa5f4cbb5049a2a9a559cbe91746093c5594b17802e053a588c09f077e031a582cb11162e2ee41598b04962f0ac41578b169623300458882b5175933b629381ee99d700f40a74ce980861192673c043008e1182672c71f14c201140a34ce3888e111418bc49b062d0efe01e804108c106d666d81b7036a058c1df4ce18e2e1b1266fc19b0369337623b84870775336e0cb816103653366344872c99af0fe422240c9806a032266ac59d0ca907ae0b181ea8e87106c1bf8742991b323437487610675334e07181b687970f2c25e4cd1989a1a420b2c11f02c9333e02183af8a5607d21d0c3af0742122a666c53b0a72122a11fc23f0a051b96372876882df316411b4151825a05ba097ca7b025d052e0a8800b0295332e004808a800b1c140024cc9807e031a663c3f9088d1d7e3af854e82df0bac0b74cc581461c6264ac05719290d761ae84bc998700fc0fa4cc18ad6140a65fc4ed0e6a0d8a2d3c0d507e5168e2d385a30a0532f61c4848a9977027c06340ef870e03bc6204cb982be023265bc04d000932d604e80c6996718e432c4cb180f2057c6504caf8c0a176a656c04106e932ae1bf83f099530de429283e6994f06e4074c0e901da0072652c475090e0642651c5590a05328625482fd0321327e2968c728e371c3438d4c9d82ba064a1bbc04106ed31761f88c5d0c9d326e2f9871e8d031a040974c99807a031a63fc09f0195028e62280a298d7066c0dc4c55802e051a340c6810ed1310e1e283e48ebf19ec3954745878612f233fc67f0e891d5e09081b083d7058400e405d80ba0a8c0f547558a3e0dda3a8c0470a5a07d2242c55f077a1214316474987820ff23a1c59d07e11cfe01b803b08c11cf602c848a8e770dbc38f4733854e31aa15ec1cf0579061628881848cdb075c33642918412310a0e9c1d3052107e60e781f8846f074411b423983a208e211dc1d104750d8e1ab836286cb0d5c1b2436786ae0d9a0f4c1cd03d1079e0e681e68ce31d4433846878ea21a1a33dc7570cf519be3ab866e8e5f1d5c3a446fd8eae1bf2354c7570d511af63ab86bc8e4f1d5c39946a58e861a92373c75f0dcd1bae375873e8e2f1bac39747058dd61c1234ec7170d391a2638b86888d571cf4355466b8eaa19aa392c7550e751a5e3aa869689db1c9c276467b8e4a13b2002c67b000919c6338800498a3005c14e445f8936117a615c4d1185528e60ed8a38987b00c463f4c3183b63142533c2c518a929762698c3c83eb07540fa437386b2) (ReplayFast.packedGroup 6 0x9345224679848e213209ac4570ba6047439985e706ce1d3405b8679026934fe01c8d3e91772cac123824d1a99126e123849b117609341248d4d909a2ce266cc807016e1faa45dc49b048e2cac336c24f109a2d722aec3110465126e2ae849b193e091c293866d109b19246a6466d849a327c0108061048e2e2c336852b05a608e43a98cf110022e442cb81fd0426142c5a58533009e1b1e2a78cd900e119b61268afd193e2e2c45d8b968a4f091c293455d8936327c123855d0a4f31f416885050a4e1b1a2aec66d16a6126c64f8b57004201841238af3031605ac6c9855d109a2d826c9cc9f16ae2d746c9851105a61d4c67881fd042617fa336c49b193e2d5c0108247044208e416481ed09de1484293800716b62d741ca83d51ad219b459f4d999a1e153a6cbc6831b2b1b2c0e7484d88ae1f9c05a884c9b2701840c58b5d15e62d845a98b5702d60f5422b884c8d8f091c3a98021008607b40fe82130bfe09345c88b8b0b2e2d2c299804f0a9e1cac39686fd0d120d8c05a806e8bff2d745ad8b57167e31141ca85331019126e24d82470d8d165e5c883951715126e1238597093631f42968c9a8b2f126c168832a8abb149c169864b19e216542cb81fd0b5e13ec2ff855d08a62d6c285839506ca316e62d85509177115c3f380b1016a22ea6c8c2470199363e16983ae98ef115c018811d0ba60ab463b4d8d91863634262895e9b1b198c267896098f7020463d4d8b869e1bc453d809299d3011c6744d898396071c0ae8c6a9b0f07ac2454c7b89520bf40c94c4186aa14fe63d816c8733125c2fd84850e3e04a41af8398890b17ec1bd43ff85f212942424399873205b21b7c44b06de0ffc6328c410a7e18ea0d9c19b02ba06ec0d94d8589520bec0c84d8382ba0d0463540db8952036a27fc5fb09fd360666685609923038c25c47d994f61f621b5c4a5192101f61b5807d076d02960ae80a49623122c1d1819289cf142c58842bd8d96316462384e7057912ee0fc8d0f0a9512de1a380f10cb212dc25d8403090e06e26bfc15b0272315a6b0c1290709352e1518c0a990b159c32780991909076e0ed81d90631342e227829c997f1c14345806c98a70e54629473d82be1cf2643c5171a9521be0ad886e8a7314e4666839f093a0de23abc15d032601ec08187568ea708943a94833837620ca407c0230a120e5422b8365101b316c2a74239844208e2385c25b17d1193e289824f1a1511ae385870307e211ac3274305851e0c1419d47e7901e203426287e698df028c3764a3d8e8a140a1ffc43307fd02960de84a3014a358235bc2f50d6d203e51e8663101d029605281b2947b133c3f34985930a28f262bc2fb0eb11cee271833a867b1cec19e87188e6f0bd424a8736922324444c1484b8366315c0dc47fd86ae32fa2f0cc8705790a46226844f096212cc14840678a2a31ba031c0670bc201a403187fc80cf019c4254d7d8a3e0de26bdc3cf07220d8a637c4570b1631bc2f5467588ae19d42c5442f8b660fbc2174d79822203326bbc2a9055a2cf211cc25b059207ba11ac5670471016e29e823503f6016c2454d279a4e079a6abca8318ea2a52690c2631a4134c60088009011932e600880090111310e2d98d30876706241d980908db3145c15a802f03cd1a7606c869d0db1308628681e6921707fc0f3435b984213745c1409385de024a18bc4971215012604184a706d20c5c21f8049076e04ec1ad80bf1885063e0c78cb903151846125861098eb047422b85d3026631d42f445298266355c1b343778a520dda6bac121033d35ce25f84c11ae3131445d495d899a133c4ae4b7196e22d4c1818b62814b064c0c78053006e02926b7c4510896053a6b6c04d004203d40374d6b8a0e14cc1cb85b70a9935a628581cf06c61bf43644d678456061c04444ff893e13fa679ccf30bfd202615f8257061e324c14e801710112c1e58382ad1789359659e8aef08ae2cca6b1c121028d169e225844f0bfd11d60728474834b10542d38719034935860ae81bd036d357e0058007053613dc0fd40af86ae1b2436686fd0cde1a241b180af00dd324e0058009061e095c12284fb05393116010850707aa2c461ca836291db0cdc35ac75b0da5065e19a86b481b70bec06d819700f51cee64984da8b4f1c2c2d341a5834a136a2fbc5f7093a1cea2bac33511d911d60df847488d3112c58843c3878615d21f9c5f308bd0cf63818c450679069623480d5034a0fca67fc5ab186d1c86173834e86db0db43904a6d884e33fa1c1c3830769017602e8a6c9abb0b9c2a04c37868632ca488c7030ca51fde17386b68bc31fdc03289108bbf1144227829a867f0bbc2a042f1848202aa0b8c06302e105560aa833f0c0630da0b8c2f102e113b62ef85e109d906a662280d50351037e21c80de86bb11341ae4d5b8856136a6acc3e907d60f0422343ff87820ffa6abc6ab0e0131962698c6498b71bf4395471b8e36136a437c47d02be21ba530c045076d126e53084650936316a639c52518e53556012851303cd354e0918043029d354621284da9a9f0cc419c88a8877f03142c783be8283010c0f64049894e05040244749889618d432383110c561c7a39bc73709b51c4601e8148834b1c4435c81a4886b10d43a44d4d8b8e16526a5c02503cd0d8646888b506c22302654cca907c9))) (q (q (ReplayFast.packedGroup 6 0x91c42685130496093c4db8a930002291401a810b010e08ac14685af00aa05ec04680910096016402b818909162cfc30c849b040619b20bdc0350216091c0c780c680ab01540bd8088831f0e2c115810b048e0a342d789b7109a004404e8cb915b205ec0c483a30936063c22e43a387461864245418f840614cc0288d12810f092c1278a93000229140858035136e15dc42681dd048e1d342f3818f006600bc33c8af305aa0b0406680c716a2004400b83b108be0eac0a48177010e0b7422ec293167d0ec6698821911c1063e2f382a103ba1d34125824f15260004522810b006a144c12380c7031e2d6c1178d3107621cd4361890b043e2cfa0c7c5770bce092c0c78af305aa22ec1608b51049e2a4c0008a45006a091c08580c7054207743a68513041a079c36086c518da1c5c16e8d23167e15f410c8551071634c20c7c5e7054207743a6824b000229141278a930a2615dc123812910821aec36186c50d961cd438b818f093608345af838b08ba0e2c1258001148a144c2bb857f0b6e0d8c5ac83a70cf12d7e5af8219167e14cc0858035018e027468c8ad896bf042c01a808d0096015c68a8b3e831f144c125824f1526000452281dd0e9a179c15088410d861cd408580350aee08bc5af83b10952063a1d8c24b0002291428981dd0aee0e2c1d683b11a9a2d641e7836296bf00d4123809119720e2c1d680cb1a9a2d561e683629083079c485820d167e087c5ad462b8c8a32ea2f3c5770496093c5498001148a042c01a89b7109a091c063809f0c860caa1bbc0c71afa027a09ac05109750006125824f1526144c2bb81dd048e00941bb8d4d026a1d34105862b00022bcc01e884116b20e442f380cd018e0f141f14841807a044406680c7079a005c0a7814708a6127c1b3871f0e6a1b0c68281e705462d42315c1dd026a1d34105857706ee3534012824b049e2a4c28982470542355436187351af62d64088862b06c6139c1c58b5b0b9a210457982c116a20a3410d88e185ba2cfa420cc3d16c214741618b5105ba2cfc41ec21b11c118ae1238505879a033209ac24b0aee07741bb8d4d049e2a4c1238135045a172c146850502220e445ac4505804a144c14680f3020204442f38ad916b208046bd83cf167e1bfc13b8713085e2d7a09ac57703ba0ddc6a680250496093c54985130936083c1ca85050bce18ac1e681348c570e5410780250a26316c1b145e781e604040888ad916b201346848d7a8a0b15dc0ee83771a9a0e541258025049e2a4c12385af0afe16dc5ac8111051a085c6b48b3e88bb15342998531167e09dc5af4377848e15dc1258cad06ee1174282816b16a60b3445d82b50db21aec36086dd18da179c15b8b510ade0c0469283268bcf1b6435d86dd056a092c1278a93008226dc2bb884d048e0cac19083010c6a15bc6478b508adf047469b42cd859a191c195445d848e15dc426824b049e2a4c656837702ce010401289b70a2607742b781e70d8231b4315874d0bce2d8416a845c8bcf179c1608b5105ba2cfc16d827316a9179e0b3814b028e114c0918b510ba6179a315c04105960cac1908d6314e218d431543778496093c5498041004a144c2bb824710822bcc41e856f03ce1b0c344837700d515be02089b7109a091c150845d11760aac5a8812306560c840a7863508b6027c3a480ce88bb01042b7845d07b2053c09084bd1afb191419548418496093c54989b70a2615dc426824710820a8415482b516a22d846be8041191e0c826bec64506260c8a420c041004a091c42081e6995b083c1058b5b0c4e2d4a420c6c30d120ddc035883d81e601040668cb507be2b6407c8b5886ef013456c80d1813a0342000c1dd0e9a082c1578d550d861a2439a812900c2062c0b5802f0496093c54985130aee091c1bb88bb1b3619e4020883d00e2000402680f3196a2b6241ec24b049e2a4c2bb82470a2600bc157816b0416355436086c30e6a22ec6cd8679008220d43448c6d02520e2c41e83df16b20e5c5ad821b1afa2cfc1c2804f1082109c035483d8496093c5498513107a32b42c084530bd5366e6bd8c3d16b211661e68d7886ef1d340b582af041604a4030818b106a355436186890e6a00bc125824f1526144c2bb8d9b16b6147410d8b3f009e01c403583771a9a35ec5ac85cd108615f4323884486ef0e2c1bb804106f20f7c22c84df16b2109c4204d9b825201840c58835005e15141188d9b07160e541cb867916b20f7c1bb4d9b80e2013413a8ad89a9b19e4599474d965e092c5a94597848e33c416b852b075e330c0fe801f008e00e46a6874d0ea6084c1108d9b16ba2bf45c5859710022d2c0e8809906ae013c03886830cd604745338b6a9b3709345798b5716b62d4c59f8395188a05ac0278d938e0a1a2c0384d4d83fa091c5418a9f153228ac3a982130442144454e8a91152e0e54299804f02d601c4342868b18031bf438b83630afe153245dcb6104962e5a426c9b50496271233ccb8b04962d5a282cc0115e5126e5ad824b172104d609a82470936092c12385048cdb14cc25d4505819a213454f449b819a2a4a09ac247026a22ec124866c826b126c12386790e9a00e41118be91a7e363c62782a105a20afc1648505026a09345b08b57030b2bcc5a88b5308ae1ccc0c2413597162e5c57e8b6b16f200b409a474d94a2) (ReplayFast.packedGroup 6 0x2cb41618b3d02be09345478a41006a091c0fe849b075614cc2888051188e12ec364857f0dfa30f20c2c247023a290401a81d1018e32d404a8d3115aa07f424d80510a6619dc3668c4682d30b7424d40ff800205ec126808700ce0e541c7874d06be091c07f8247135e26c41268a8f071e0e5404e8a41006a0dda07fca8f013a2cd46b284650fce03fc2e786a5051a1bcc1a882df0935021e033838d07260e3c1ca835f02f609342bb8247010e165c0c28457030a1c2c515818b14922934133809d19860acc0c7816908ca1f9c0fb80ff19fa1a84300846e83ef127425085cf0fce24b449780ff0d4e356a0c7c465107d06163858a54810f019c1ca838b02f6093412382d3030a29540438aa2830b019c1ca838b02f60934123818514922a5c043c2230072021a0c2c457057e0a840188067071e0e541c5851102f609340c28a2b15362a5411181170e6602441b381670b02355a0c2c03f013a05dc523822302bf0234048815f0eb105de22b80310a22091c399850506cd027608581111499019e04e817b0ace0744123817703ee00fc133899d03e20a8416882bf059213bc0c28d35031e019c5b782dd16f9019e288835700ce2bd457b85d30a66081c3af418582ee02740fb826705920afc16882a1133a1174524818514a911760bb809d03ee099c16882a1133a1174162818e88bb02740bb81f7133a099c15f82c904e611745c28b6f05b62df222ec09d02ee07dc4ce826705420b4415f82c908ba14440c2837916e22d8c37d86dd0add1176580818515ed07de0bd809d02ee14441268577048e07dc2cb81ed0e1607bc5518007008628ac2778a8306f21bec36581cf03f62a420fbc2a105a20b4c5418067154506160338a3b15ea174c0c2418f95e2019c5a7417782f609340008247151e07dc594817708ba09dc59d818f079e35e459a418f8a22063c1b1445d804e290408580cc82ef000404e817b049a2a3c0fb8b29136226bc28883cd04ee2cec0c78363003e009c0188a4115de042c02b8c95011a05dc2538292831f14c42d88735031d0dee180823a83ef00040fb8a41058b082416241f786f614cc000817b049a2a3c04e85450a22159c123810b006a117459783a315aa033406383cd197207dc0c08aee83ef014404d81f706ae07443fe83630ba21bec365866b188e046c08e8cfb056e0a6a22ec24d151e00d42998247040e117462383ab996a2b521bdc533000205ec1268a8f013a1444123801f004e00c45208aef0216031c65a8cb915aa06043a6820707550276288817b049a000412381fd013a007c013849b0a660dec5478a41021632d41d58ad486f7126c29981fd0a220934111837b07573664623409d813a14cc274817b049a0004123849b075608841098b43152200fc6c78b4f030a0a8415982a719862bc45a084f30b110eae000809d0a6614c42c5409d8bce0eac0fe851102f60934123866d04262a4456b854f007e0274080872b01961bf45aa466d8002179c1d58ad50bff09d459445e783fa1174288817b049a00041238c470bce1cac39686fd0d120d8c1e6849b009a01bc07985ff0426033454745ff819a2a422f3c1fd0a22153a2c5cb290a4f09dc59d449b8936290c1098a40893708641118b2888bb14443648c010d9d0eae0fe82c502f60934000824706f6088c5478ad5074700d40858cb486f7091c5208a2b146e00fc06842c58a660e5401385111ad2073c2bf8d1080cf00c4288837900ce19d439a857d09d2063e3968548830b14440138211030a0d8c2c0857f0bca320c2a841858e021cd4636872d0bca15f42a8417b830a2d4c0c78b5702f600045958577048e0b242cb822116c20b240f6826703de001c005804300722a4c27784f30a422bcc52283d516b6115c2f382c5041207ec59f42c5921a117c4874185831e2d5c288817b071600045958577048e0b940c2837b16c20b140f681ef008600e42908af3148a33745ad82b3042205ac41a437b858a165a0c2c1fd031e2d5c288817b071600045958577048e0b142cb87530e16084c5b08b5b148a2cfc29985ff0a9e203c549872b15e600fc0c243798062162a162c3a305a200c4579418f858a063c5a942c580022cac02382470a5a0b240fa418f80022cac1238c4f031e084c59f418f80022cac02382470a5a07d416e82bf16a105ee0008b2b048e063c1098221167e2d4c0bd8b570a5a31f402382470a5a07d4162837b06f10b1616282dd16a105ee0008b2b031e08945ad8213167e14cc0bd8507044207f42bb8a45072a009c1af82470746165c5b0845d0086149c2a78a930e56061637e818487470b4416983a315e5063e0008b2b048e313c5ab851107562d6c2908753139e07c4549804305a60f545798b61031e30f21d5c0011656091c1d583b180860b440f643ab82f629140008b2b048e313c5ab8395004e144457983ab152631141d8800b031e33c40f78b6109e6115c24d85e7855a0a6c5a8449b99d224aa22ecaf3148a2d4c0c5816b056620ea0c7c2d3031d0ec66278b5703da363c0c7cb6108ae063a1d5cc4f16ae144401f899d03da0e8e5b084570b16063e15f82c916a21ccc5a94185804e0e541b284e708a60f340a7801703c905ee0008b2b048e08a45ad850700722fa469f82230a5614b45b08b57010e2a4c15f82d105920612043c10b009734c406340018aee)) (q (ReplayFast.packedGroup 6 0x1342b38135167a05a40c28b3b02be000c3418c590475057e10281828007000c035806f02d6057c5778b2905820b7459640038542000c0118aef058234dc59641898b6e0e5c1088550830b026c1f7869d047505a604d85670dc21b5c11d415f87160e5c59b851f0b7a20f209ac09b009a0a840e882c305aa2cb4577811d004604d436a823a826b1b7c33884eb03a504ce000817b049a011c547800516660104018874d136226bc12380c7013e063c189830d012b2cb416d8b3080ab14cc1038134808f00c4002817b049a011c54c8b7300aa2e1c04a82bf16ca0b6c16e8b7f04e62d1204acb73048e00fc6c78b8d0222025457c82b3137e26f43858a4b031605ac2e788430afa21143218cba812b00fc6c782d102bd0156123824d153234ec5c4803f1b1e2e3428785b700aa0b4406882670e162b7c1098a4b168a0e5c08d4055848e093454c8d3b171216dc01f8d8f171a2dcc2878af90566015413381f1057e13bc5b28095149634d416e8b44812b084404a4055848e093454c8d3b171207f41118213149601545a24047806205ec0008046812b174c1cb85510e521cac36e872f0ade179418085d8808f011c123852d03ea0afc627824d04260254099804b152e2a5416e8a9082672dd45b382dd168d02561238c4f04260894296804703ea0afc04a8b6916ee0b745a44095848e313c109852d1a7e011c0fa82bf054207f46c78c7d0b6e025424d8af1169e2d045a183970aa205ac011811d0e561aa422a8132812b07f402a8a4902d2291a02ac1f91ad5012e088804a806300140bd824d0002091c018805515321c3c62740558592330c133852d187500c604a8a8f166606140188b3500970f7c0664031830a01044d889af00622904115805500962ca402b8c9503120a4a025c22b074601042db85070ace07dc39483290716012a194c5330a9107de56a809b18b21c9411d81f71a5e2cea0fbc27b065e2cc2018c5b70a0e0e5c0188ad503ee09d4594832904fa2cea194c5310a9a07e66ca872883ef08242ff403180c2034c04d804d01f200c20c2c50701e6042c080811114822b5459a809b009a16dc018c18516760fbc619803101b106165208ad5072e046c0c1c2771651046e29982090a9a343c62340958236189c59b40678b6614d41f780d90b3e00c6375869e800b05ec1268001048e00c40338005012a046e16482210ea6099c54e4095804e14442b38a8f166e08b40c18b35079e0e446bd86fb0dfe316438985cb051a03cc0808ad5013610bc11d8b3b060209ec5988303165a0adc190400580ce0184018817b049a00041238095151e1d3459b800515de062c0b5811b1652086c13a8ad502ee2cd40c1c5cd02220a320bbc04d004e14441c88d7b01f232fa08dc11b15de05ac1268a8f004e14441af804f040a05dc59a83911b2635ea0bbcaef02d626c44d7824702220b745968177167a359423282b3107d05de28e80cd0baa0f5c67986450c5612f400583111861046e577824d151e009c2888357048e05dc161851d165a047408d86fb1af62cd42e68111019a0f341b1838b107a07e208dc11b15aa09d40fc4177849a2a3c1af82471aca060c1af8d65167a2bbc0b5851108ca05dc42a857d0b96214a0bbc70118da0a8431f85ea800b000404a874d02f609345478067048e05dc16082d5167a0a84123824d151e00f40688ad5009a00144d889af165a174c0c280c703ee027a0fcc2dd165107de16d8b31061a063e3218326830b00f4013851101e6044459a83911af61c043828c6d0d1601b40b38c69029105de01e80d115aa013400289b1004e14441af856702ee059c0a78453093e060c37d870518b21a2c0c2871f0c8a11a4079811100da0e4459a418595aa026c1bd83288307009c2888d7b06ce116459a411b83a2026c026866a800b009c288835703a2005c08d80c70202044456a8b35013601340028d7a82ef00f4013835703a2052c538814708a60f3400b811b06ce031c382810115aa026c65b409580ce00c40bd824d048e025454e8b7702ee31f416884f304ce084c5a4858905ba2da20bbc247007e363c5c98b77004e01841af8afb031605ac1598457013a2da415f818e813b115c288809c812b019c013851102f60934123852118fa05dc54b8a830ea605ac15082d3057e2a8c54a84571aae047404a4177848e34ea04ec11d18ea02562c0852880cf00c40bd824d0002091c0338095013a28ac69d8a4e813b091c1148039153a2ddc6c7870b02162e4c16882bf15f605dc5b44095800229040008031166e091c0bd824d151e08bc085828d006200042e58b3680cf060c4d789b1151e290459b822b006a042c1d9828d0ab6024404686190e7900c6288835f06ae05ec12685670002091c033838b072a0e3c04a8031013a060e164822104ce07b401c8a2a813b2a3c520809d045600d4025409583a206144d789b1151e290404e803d018e32d40088017012a34c456a808b03fa126c02881830a6607e436487230cf608ec18081f705aa18ac19441f7967a1c7c2e9814f05822cb20c2c2d105ae010c3858a2b013a057e063801701ff053c0a38087893e1c7a018c067072a0e2c0bd824d000200c45778a3b15ee2a0c11180390e16042c04682bf00ae2bd416e8af08063019c1c7839507160d5c0bd824d000200c40438a8f1482027401a80ff030a) (ReplayFast.packedGroup 6 0x6c3d486670f46167419b89108037197c00a4019802a197c00a83670032133c333801b0cc61f5a00dcc2f0d721da419a86030cc633543e84019802a0064331879880331e7419a81590da61d9c2eb80190c7e00541b384fd09f213d40d580d506b21db41e68667038216443ca85ad0b3a006a00cc6d30ed21bdc19a8a330edd005603a800f032e1e82007c075002a003c3bc837b11da1f3a007c0750032005400787af02ce072c62587cf0c0e299413e84b8802b0e6c0978015037a06fa097c39b037a0ddc00c800f06ce13f427c85af0cbe16b4097859d06b61f9c3b5876d066e180c17781570d0219521adc59d037a105c1c68771066e0d041ad409385de1abc049439b801e23b432f87b314e604be3be82ef02ae1e741aa812f07d90e361778194837f199c625877a803715ec5ca401980ea003c00d8019037e0e343318c9109961ec21c6c1bf001e01d41c641bf80ea06fc00d4019803206fe0df81bb18961de200cc019071b32443d740198c9a1284615839b066e1da437b8c4b0ee60bb400c401b80ea006c1c687cf0f6a0e4e2508392871b01d4007838d08dd04be09786f0803701d40078461003611be32f87ae80370dec303807506ce066c22c8a650cbe006c2cd87c70ef21eb420582ef0f161d041aa446180ea003c3e783030f6511760418c3e88ab362425c439b8da61ed211ec5470735006e11e83430c72140400d831b08a9116630385a088ab0a6c18c44378376057421b44538376057438a4437868e334a1ecc5fb08bd0aa61548b05054e0aac58343b380ea1e4426784c907650e4e0df8c2a86b31e1c683876c802b197c21b400f802a0e4c007401580ea0d64197801507b20dec22986b50f9d114e22986670f29114e3318667099e1f4221bc6670fa50f663bc86670ef5005603a8359002a1de41bb876f09921dda00ac5af00ea0d9c27e84f906f616b400a82d90f9d0c160dd8304803306f468383050f550056331837b002a1f5c267879c802b06f4180801b0a02135c14f84a902ba1e9c2ce8b8316da185c5bd82dd04e62d32007c0750f42198c00a8019001e006c3d284cf0efd0eae1998d40872705640d3c331034d01d626184c5097e01d21acc39306b10516177814486b30f641ac879900ea198c1d5435987b2132462583590f8a326c3eb43b386b20eca1ecc3d907da312c26187ce87db059c1bb8c4b0f890f662648c4b0f390ece3e58c9b0f7d01d61ac800f0036006400a807519361e621d5c4c9097e1e421c9c3ab0992197c1c983ab0992196c3cc43ab87561e3432d84cf0f850ebe17b835487570d6424e8461093a0d640b3800f0036051c2fd871e8727130c3c8437786b2003c00d8ccf164217ec0a3436786ce0ddc32f87bc86ef0ddc625877486cf0d9c3dc435d8c6a0d721c6c63906b90dde1c6879f06ee30d43de438d86ce1ee426884a302ba1e9c1ac838d0f6e183c590438d86ce1ee433184c70f750dee0ae84d486ef0d9c32f87b886cf13143c4435d89ae066c1ae42a9960a2c3415282a917890d7e5548ab504962b22196c25b01b1019e2b28066865314241ca8378860b057463d41f991160cdc19482d3030a2214648887d06761d8c3b38a7b0e3a0c1440d849503f212fc0498d5110f6220c094861f10fd0c16648887d0f021e0c18280db10f50ca60c283138cc2221a0fcc60303f20cea181c1bf19210b8e3a085b885b31d6c19d4195866e065435942d38cc60612149c12d188107e637281f6827b04f467141f782ae0a3c17141d385ce0d520c4c0450ea906160c281891245063e0ae81bb14e9061632f8667124e063c0c28982833f17ec1c24185924a1c0c0ca8921014623940cf80f1097206120cfc1bd189620e20cac7031a81063e32f8337124d06262628888830b0cec48c418394e60c9a052c35506a20b9419680a482f703c425c41718cbe222a0b4c613039d057e2cd84371871053667383ae826b065418c413397ca2e741558bdc82372d241068b2881b30b4c6784095804e139a023c15705de1f6418b4031806e0532002c15702e1000e03286a3062d000612380030656000c000817b049a011c5478005166600c43a68247136226bc1908635012a035e0208c60812b0c441858094800700040bd824d008e2a3c0028b3300621d34123804b166a04cc085810114822b540018b370a0e0e5c2db811b1652062439487251a5e149a001c56700962cd4079810b1482040456a809b0082000c180832702be26c44d780d7019e190c04f40d78082042c520810115aa0134180809b01e626c44d783cd07b202fc09a868b0d3e036406b83ed07de068c59d85bd0a6e060a09ac63f0602026c02689b1135e159c09a8b3b0b7a14dc0b486850d32036406b83ed0346060e0c18d7515de05ac011806a830712f4317863c82d3159c31f8135167619f4180809b009a26c44d781d102d2190c32384bd0306008c57782c1165a0c0c13d8b3083072cf402682a103062bbc1608d7502422cb40d185d301ae17a434d84530d0e34ac0a44183809a04a40b582d900d6049c341819f0d2e068c06b416989ca143c59e82c305aa2cb4577811d004619ba09ac6eb0e7216cc1f7813482bf18fc026804106b226c44d78211040a057c59b8b291676147c29e81d70b660fbc31980d9013e1a6434f80cf0e4e1bac1e681358b3e13842c140038136)))) (q (q (q (ReplayFast.packedGroup 6 0x27d419e832b064e1aec16582b706021b744d3837b13cd0236019808d131e34f412780ab0b8e27d2055c033011a263c02589e900d6189c4f98471049e27d42ca8c2b0882044c082832b13e225f44d082a1072e35b404b804d023901ae019804b13d218fc33282d30302263c046828d045625f4116806b13e502362388111021a137a035c0330cca0b0c28b804b13d20a3410b821900d6279201ac44b0a3100ce02589e90066085c4f2822d13e600d44be82c30a2e0094065821900d705a40f340338066032c2cc8181131e00d44be80250586145c02589e9043e079c35d86c30d8a1b2c34487170156279431389f304ea0fbc4d0804d00d60a342d7808c80d703cc088806b00dd02ae0e7821a806b032c01982c30a2e012c4f4822b0b3206044c7810b006a0a341d185bf134227e4055821f09fa349c4f24181849e19244fa40cb819603ae025862713d1032e019864913ea0b0c02589e90962112c4f98203041e27944be8031134e02ac01a803b131e27bc1f4824f08ae0f5448f40ab809627a402b80ea8083113422881d700ae007425a84b1192a022408180aa8063112c22882cb030200c2019c2c3009627a431389f307de070c4fa8033008227c42db80cb0406083c4f2897d00ae00ec075c39b1369032e28b838e808300cc0e189f508f2173c3348041131e093c14f4041808204441ef80cb01d6111214fc04b13d2189c4f9866905aa0b0c25a84b3089e11442cc82f906460a6c4f383190a820aac1a288e28067070c4fa804b13d2189c4f983ef0586145c0e689ef00660d5c2e7866905aa0a7c26c857f071f338419e435793de0d5c4fa89f30962112c23c847113e20ed41f1838f079e251448d8363127e15e439a84ec8387012c4f4862713e60fbc16185170386171c334859505aa0f3421689ef09b227c41c7880d06c5136602589e907de0b0c28b84e50e6a1b0c39686d90a9e269c1c5839509b225f2272cc3d012a0d8c4d3897d07161366115811703020242216c5c705aa16540e183ef0586145c259847b0a4a0f742c989f10ad627e432c85b50a961cac35e81e70db20aac4d3850513cd0fbe299853113ca09dc4fc433d809627a436c864f134e263c16584ba85ab12cc23d82030ec22792166c39506790b0e4fd804b059a27a2160c10d03950a7e4f7803313e6012c4f48599185208ac10b86bb12fa36544f24273830e26d210fc2a1056a12ec4d3421b8c4e27ca10cc2a1055613d2106c44f089a146c66041c3889600cc01589ef1902263a066c119136902362a685cf00d70e5c4f8404b853e2794025806b0582279c13982db13d901ae4da89a7005e01ac13084f9053e279417284b508fa11c408680cd079a09d44d0827704e627e40dc81c3038e064426c8057006a0864046828d071610f42d789f10b960fbc4f9842d041a3084626871280d713e414f89e5131e00ac035897d0416086c4f98c210d861a2410f89a702d6095c161421f93e625f410f82c384ea268210fc44b08a235b412b839502ce27bc0228148843701ac4be820b131e00ac02584f9053e2794225821b04ea26840268097023a095c0b3816b134e33dc69c411d839a1a0c34286bd03ce321c27289fb0cd60b0c16a89e7023a269a035c29f13ca01ac106821f13e501ae14f89e5043209dc4c781d70962112c4da811309d2269c29189f30a7a3404690829113de0fa44fa851d07aa01ac4894523853e279413b89f90432148c4fa82630b8e0a32291c02b09f2308436287170a621434291451987160e541cb89ef1a9227c2035c45713f5012e025897d0a32269c01784f9053e279413b89f9043e27cc286820d184214c4362871700d60b7c293c9f50a4716c42a5404b8a32269c27c829f13ca0b9423e847100c2082c0b58191106a012c10d806b85ca11ec238862c809713e4238851905ca11f40308191134e05ac1058835005e0a7c4f282df13ea355436186890a46263c13a89a1009a01c403580f913e2098410d804b13e60e544f7452389f2082c16f89f51aaa1b0c3448519134e05ac291451989f2112c22884bb131e00ac0a7814b006e01140b3897d13de082c28c81e70d861a24291c25713420a7c28ac27513c912ee01e8d6e85bf192c25d429f85be0b744f3844f08a20c1c14f4505889e114418382c1053913a62258451006e13a21bac4b1089632a41ba4501803e13f6012802f12fa269c275c4eb13690b7e16f89ec89f30a8415184f58bbe279a275c44b08a213a60be814887db03e41f644e781ee01421f6c3cf07d9138e1588d4a89c3173c22444d587aa287225dc5230b4d12de1e98a1e884f109c215894289370c1c15444238936108c20f87fe89371fec215894088df0d4c2718652885f15a468b8c49046d019e01080fb00dd0146028806687db0fb41c886ff0e2610ba033c09700cd0d961ca836488c3170466b433d804e35a2198c3310679095e0108d2882b3095c0ac44098a2a31da1f6c5111af50e6e0898d66871b144c308437b855a15ba1bcc51506f10afe15f8c9286cf13144ae435b84ba34ea134c26913ed0b3e02182cf03d90d661ac8cd10c9d0d6601583d301ee02ea0dfc55d0ad90566164815883571024405415983de07b42788009048904be6048b25054a306a03aca89151a0a9c543401b8a26343200cc5ab096d00560408ca0801f003c00c801506ce) (ReplayFast.packedGroup 6 0x30da08dc18302362d0a0c1c18316ee07fc59b41838406081c59741818b622a720b5cafd15fe16c457d4169893a1c7a0a8c43f0b1e0faa0a4c58f1ab1040e25084de80e30cbc3a580710e41039e1e08706814f029c66f408d849e0d62033cb2916620b84596404186be09341278ba4805f027c0f24029837a057462b401f8a2200b41b1400d8916052407381050916041c0808103003e00340228375077a00bc3138192801b112c0838103020212c41f3800d04be1ab462782250779003613a8105020625ec01481050202041c25883e704de008c04c83cd01e601040068375071626cc0278105020e03cc4e089af02d20804033400d805209bc0118099079a003404689b3009e27044d78169138608041cb806781761a3c0334041879a05a4014809901761a3462c8d1d1391007e07381050916041c08081030896327c0a8800d003e05ac4bd89c1135e0f4c4e2826f0082008c13a808d013226cc4e48201085d05e6412841f104d05ae2258c9f02d1007e082848b01ce112c64f801f02d326bc124826f0045007e137801e82a3112c3748374803f03cc08181050896327c0118107003e02644bd89af138a008428980bb0d221a3434a8c4d18b21ce40f48235071a0a8418081e2803f02642258c9f18e60dcc020800d003e0e2c13a808d01761a44346868718b226cc68e898713be013c100806e81cf0414083848b01ce270208ec2090239039e24582890292040408384b107ca040c1db810509be25ec4de839107a2250c4a080e7127905260808105131504de2f685da823b008416340eb80022a7c5ae82491671033629082250ac1032e25283b681932fdc5678249179502de672814a8157002462a409d8a721582048c287039502260a8846703ed01c637386ec80d71144685406380c6197c0cb88ed11cd018e169863f037a060a025c341194d00d601a84d5144500ae4d68a2708ae287a014c02b0052268a020c44b08f211c4639837300760ef201ac3d1096d00ce16e89a4805f112c2288148804b112c228847d08e2053c0c84023804a273412d8025139a008c06c8025139a008c109822113ca27a416e8a6713cd008e01289cd08f611c44fd8023005e0884112862c805f00944e6804308f611c416781f10a4218b2011c025139a00cc4f4802313e6148411c4023934e00944e6803313d2088462789ef08ae00bc4be8023089611e423e84710a8a0e541dd891d006a059c0c68041131e00fc13481ed13ea0a8415c809d13cd0106225891d096202b4020893f07ca0fa408c85c90519010605b88ae806b11e4238802f0a8a0eec4be89ef072a12c42258063136a043408c898f13e20f941e8893e806700bc4be89a7004600944e6844b08fa11c4172816b032200cc0fe8213044a27944f9804f0a66142440789ef0d5a0e2c3634033805e25f40b58025139a075425984b1089611e423d8c4f13de115c41b8205042227944f9852104ea14f413b8761006627e4201885710a61674427402f804a273412d802f004a273423d84711a7e08a4018c52b0c5900be01289cd005e0b245f4402f804a096c4e64025804a01ac4d34025804a27ec025861d13d100960208031048e00bc07589f30a1a0ad40f486bb0d96009402589e900e227bc04489e5045603ac4f98533040600d468c89a0806b009401d804b006a27a2044c0250076012c4f4821d00ae09cc04440718062091c01780eb13e6143415a81e90d861cd436086ab004a012c4f48457187a0de41c5822b079a112c3f380911a62059c09b80b30192263a035c025006e13aa01ac27314b900ce2e285bd0521009602589e90c4e00cc4be802513e6143410780cb0d861b14344871700d603cc038838b072e00d403289f1131e095c0b489a113ea02ac2a585330a2902ae2d785b1088e0fe44fc407193e625f4012820f01961b1438b850d00e227e4298854e80e327cc03580f312fa009410780cb0d861a2401984b508fa02ac4d0804d00e226d40b381c904f606e2055c9f312fa009410780cb0d761b2c055406b92fa009410780cb0d861a2434980330062091c08e89f102f227e403585c112fa0e2c01a898f019a0f3405d80971342041c66340cd87160334224417992fa0094286820f01961b0c34486c50e2e04744f886bb0d9614c40bc81690a4d05e6037804d0156268208ec39700d701bc026804f0a2a2682019c97d004a00c402589e9023a00cc0fe822d042e032c4f989e50d861b1402786890e2e01ac4f883971ad6019c4fa8265131d05a6225838b072a27bc1ee8372823b00942d785c713ea144c2e589f3041e032c36287170b7e173c4fc89f10a62347a019c04100d600ca065c031048e012c08e89e8806725f40128031048e012c4f480330196047661485170a1a27ec31089f2819727c425884790d761b0c3658689015626841fe804d01f21fd43fc841100dd02ae13e827513f2345c4f2408d8a6e0832035c4dd136901061418030806725f4025804113d100c602589e9006200cc4be8041841e086a019c501006207f401982c30a2e012c4f481cd08e201ac14685c70b9619942e789f309be0fbc101818706ae279401d804080d711c4089811709bd00c602589e900d60094017897d0062269a035c04b13d201ac31389f3011a02ac146822b042e25f44f281cf0d921af40bc8c2081570b0c02589e90b8e)) (q (ReplayFast.packedGroup 6 0xcdc11281950caa22d40af88c8867b000c62588de8647198c41442cb800209bc25c418d837a0632107c20f14610636251818d05963272107c20f14c50bc65168a35049628ba176c24f158903e607c8a8101f62bb207cc0f901ea2b4216ec1ab102104de013813685b3000c3c742d5929225344ad840712c906d60928296811324f40da40118022332a01dc3ad007615841ba808f01110b4e23e81908037092c00d42bd84ba332200dc2bd0d76006a167c0030fd5031e12380c680b301641464273809e09ca163c003104d0a7e0ae81b8852b000c43a429380062352147c429084508f604b80f504790a3626b8d8683d707ac0dc4273804201ba132c567049a178205cc02101ea346c24c80b8846708cc12cc421084d06ae0d58806846708cc20f841884af045c224423d8a0e0f546294233900e10943fd421d816a22fa0edc32f066e22a20e6c247051906d667a89470836254a0d1c41b1009068611984bc833b000457e418f951e2a8c07582ab061e2a520b6c12319d505a6131826104e501f603e819282c7104410e415187f6122a0a1c287038d03160628150827b092c642413b804e0fb209bc50b06c9023604b808c826b041c23040e58c72095a071c2590399007e1ea801e817f181409b40af804202ba059c4a716210226277853880fb120c43740738b3a01cc3a140078c7604d42814003800e0224001807d032e197c267866309fe24043fb88ea814b07041ed407d832e001c33180030166001c03e865f014902ce00180070112197c2fd8385025202940b184cf1061029626789008113001c00184c9032e197c47688fa80cb30445dd82ab17f5001e001800709920294262865b00ca196c61a8088814b131432d80a501660cd42fe86d1067e2162059c5fd08c604a447f8163105d029632d819c81133574498407d8fee0a7a03dc1290909019647487f711fd001e2628197000d003e14a823d186d001e00184cf11f9000e0038663000e01ec264806500fa000c007832480fb197c00184cf0f861f0449a89710e760292032c4c900f6001c0018065099e197c03e808901ba211c35b8163034624a2044c93b10b60bbc0ab832f06961bb437886e314f602242668317126625841ec895080fb197c40b8c4b0fb501962648007099e2154625865f12e1003e0a18028800723b41f0865f017e003c001807d06ee066c32f84d7099e1f54499812d05ea0d5414986ef00ca150c4a881a1009602cc4b040038cce01f41bb819b0cbe000c05fc4cf10b5000e1778157099e25e400184cd12c1000e3ea85fb0942117c4a880650852000c1cc80d306fe0dbc4b4407d8cbe133c40b404b894210f41b4845f0bde186c1c18264801f197c0c7400791da13240258007098a02fc32d800f127201c46a1400f898a196c49c885908c604a40b48497129e0fcc0b64007898a012c03e82cf098a001a004c60b0479001e32e800709fe0c92003c07b0396038c30383470032003c267893712e61f244b3832f036a105c0038009170204f419240e380f6133c409404b8992038c0ed84c508c6039409d815d193601141ae865b03361f340254265889617dc10cc63b1479076e0ed84c5043108ae3048a790c761d1210cc459059d076e03d822b0cd1038e07180bf8cb602fa071c4cf01c5068e2fd8d6080f723b403d4163866e0bbc35f834f08da119c644407b80f6058c32f84cd1b19063e267897082c701ec0b184c502db13344af41638cb601ec1b3407d898a1324267896c80f70e4c14484c900fa058c21b80bf0bfa0c141f981bb08c604ec0c780f3034628e426284a91a8624e44ba8917129e01ec2a3828f0c4e2da20b1c4370cd101f6264807d02c6196c05f846307e60b1c26281291272253c24b8169865e08a20b1c65b017e03962f98463093a0c74672811f04f501f603e8283064d01f6264807c81c713144b6407d80fa19a205fc4c512dd01f613d848701ca003c0b0816302a60d0405f80e3033618e413281db00fa00740b484c512d6252c428896305de104424b8219050e24520b4c371120a05a2034c06902d90b3e2678976859311dc13d42c7898a21620e9c6f703a501ee40a87cd0f9e01ec47f42c3832e1fca15fc33506a103c60788d8285731cec176429f989620b213dc19b0682212a139c433192d09a62c6829a836f04140e541b5868e06dc66d800f036906de1a3801901e212240db426594ca0d142448c6a84af0d140cd831882b70f5c25e40138026056c65e423d8b56003c481423994ca08b613e845484570d1422a860704fa2992072c0e5086908a61778d8a844b0cdc023407d887e066c42580bf08ee121c03e81ea843308640348c790e1106760ce88f8843f0cec469421d86fe16743018c5c833b30d44b740dd865e0b6205fc0bf078a067406e82f080631484018421b843635c44ab421b8cbe23b44ac4219892e01a411e418d894606f40ae818c841f0934537404180822fcc1af82491781005e00b8cea841b2b4c1568abe819f0e5408e4017802e002c067420385662cf20fbc013000e053a0fac00116f106d607481b483e300f401f82a8829b127c0a641e983ae35d20f3c00116b905363a8814d0e3d061e0c382bf03e9078e00b800b018d075e0048b16839b02840f241c9854e27420e1c17d006e051a0c3c4f109e631441224039807207b20c1c5a90c1a) (ReplayFast.packedGroup 6 0x12602480051109012602481950626107c212888110fe0fcc0b840498092067c445404980c61e0c3c0804902aa217c62580db103505560c281551035061602481950bfa05c2024c87b00c61e0439b881b030a1234249818d10fe01242608880830b193403184c3030a136c662885e830b06ec0fc406380c606120b8c4bf0319018e0b880631896206a0c2c7df110a068c445875d097e130c53684c1031a061443f83f31101068e442819f8cb606562618184831b000c4414183852615fc00188bc82f3104c20f8003117105a6001878482c7076411f415f850602120abc11909ba13820a9c991131903a60748af6828b0aac59740a3814608cc3ff81a3102104a6001889c81470964051894d083a256a06ac0d51b01040e08188d4823713cc14d4103918e21a40d287ea81fb104c21587e481d30ac457740dd889617cc64d839f0c59035630a89088183112c63240bf801e06fa014c0030051006e100801a814b022416a40a381e60a3a049c5fd0299022e007832a810b003c1904083801e0c92040c631017d01ee00782de80e7003c25d4069801e1c2a030c00f04cd015e23d822a809706ec3ab401388a2004a007c00f0cb6003c002804b00060c7445180dd11b1012e007804b0bfa000c18e8057097e228202bc04b001e196c2fe8003063a076c03083508097012c001800f063a015c40f8c4b1151015e001800f063a076c1a886ed00c21c0c23181290676015a030c6ed0e0612fc10f4057800620ac24a80928097196c007c005001e015c025400f801e001426188ed00062362023c00310cd00660028668801f015c00780050095003e32e800f0006015c002819710cd003e030800f0006015c30380051146209441983450471003e001805700c201a40028293114615f41778003000a181c3c78019118a29942cd8791001e22c4208804680d30014451831b110901860308057000600144128003000a13fc039406180ae0014001806110e60bdc1d786f114f6132c45e8073000a12141ec812900d222c2030c003000a0cbc0308073898e2332030c2f90006001430385fb057622c424b807b0451015e02b800309fe130c25f88d080af130c0018829092a055c1778907025212fc02b405982f2208202bc48511a1003e252860714ca066c1a28639030616942f8800f0aae18b415b82710631012e00188d6808f0b8c1aa402985de0b9c40e40118006236a002c667000a000c32f834e800b198c32f801100e600a4002804700060c8c46f886b08ea0e4c46488c100960c0c453404b881616740018333075611ac3b286ed0e1a1d0c45a808510ee0bdc1a94047800a011c181839300060d5c1c984750006132c45c8003113e0ccc0a2816310e20214455404780e6000c436800300e600a462588188023012c32f8663064a01cc0148005008e000c00888df010221aa008c00301aa23b43ce879b098e00444694047800600a4023404b8cc6197c00180730052001402b804b00b2035403088df01031fb4177815e80c30ddc00188ed0f360046008835680b3067c09480570006001403081db06a20bbc29f404b80ae0014030800311da234c24882ef02ae1ac41aa401189421cfc225819b09a217dc025822b0022016404540738cbe01ca023c047105501ce19f8057800600a4476882a8053198c0148325000a018402b80810106197c68380030146226c46f88c1018221dc45a833905e6106c2a3834d00e61bc446486f9014a23441b0848f0739028e683800306060d7c05184cb10c5028e0e08d070672028c21d81028147132c0018891117221c42ce82f308dd015e014832500ae197c051833d0183000c1a340a380060afc37683590146237a02bc65f018206f406a800300ae01e647687ee80af0014014832b00c205a402b800300f1015e20b8056818300a4192800507c2030406ac00311da21b2060c00300c203043f087f70fdd030625184df080a3514001805700f323b4465405781aa03f43508335035100a601483e111da197c00180c0805323b4251800509a2054c0de815d0cbe0bec6bf8029006e0b44001879d0f3603a40d884b50332007402b873d00f2185408d887882a7197c00185751152261443641458572227a09fc0030fb904e66bb8b6f056a2cb2077ca49152e03d456e40d384ea08c2002c65f06ba001447680031a0e20ac1c9833f10d9001632f8003000a23b444e80d31aba21b2069c8ed032a18fc002832506ba000c32f889d0fde0b9c0cd83550de229ec06983e11055034e17380030f3a1e6c26884c702ae234c18b804b116d011e3fb881c800b0d7432f81950006199c1b188ed008e0014060c19710d90016001831b111615f43f7818d10560d2c0ab82ef0c460d5432086f10bba29ec18b88b7087a0f644698491000a0d92023c0030fde1e743cd863f064e22a4023886d1a9e05140d3882b1a8e32ac0a984ff1196034c6c28433078203bc218813f02720304654404780061fbc0c6882b03b6011c45b83d904490d961ff887886c7000c1a7435f80060d5a1aec65f032a0d6600188ed06af132c461434f91da23721a5c6ef0bf10cf6265800311861fdc4484225898e234a0cac663032a000c32f88df044a0cf41a3c3e110d50cf6001865f186a237a112c003064a229c0c68a7710d5065633180030646197c19e415f86aa1bb438180030c06))) (q (q (ReplayFast.packedGroup 6 0x29641fc802115c203d405d403b831216bc172813b04722ed409e8253043e026405682a90356014c07d80bb004200b452c8baf045e147c01d40fb85ca04ec11c8bb5027a094c10f80990ace2ee428780c18d1a1a5462c8739046a03042c340f78ada099a029c0f301f603dc52c8b2d15c208bc0298a0883130b9409d8239176a094c10f80990ace062411b413d85520f341ea813c83132ee428782a90daa1b6c37f87390b0a178c0c441ff965a05f452c4189879a04f61e98baf031206aa00cc19705ea0064163408d85ca0c7411c84e305460ac400282a9041629ac09e8ae905d2045c604808d0b6607fc606827717bd0ba60be8b6e827b0a8c158813d03fe09d45ef420b8472082c271413b85ca04ec18e80e304a60ba410f40c186020302105c20b02790ba611c84e305d204f209dc26101c70ac415182e505520c9c0f880d115d2072404580850c6a08e4271824b17d6028418a80e304e2035c0b984bd07ae30346038a6b02763022193c2a305620b9418e824f0472302a192c32505620a8c506432593c60a9c4e9431d844a0c72191ca1b0556275a190c047098621aa18fc1bd038d005600a81c6863b2a9c1538aae86372edc1538bd882fb05f40e5431780060c5a09cc13907922c0218bc19710b90c4e0358230828b2df40a28b6286072e3c5ba82b116690bee0078311024e0a5a157c2af16122f3c1598bbe855f0abc59282b116350abe15782b518350be66118bc70556300a17bc7f711b10b7e25985df06310a061408c368597065c165842b08261fc2165c2cb082e0b0a149c005032e0b7c14988f3081e23da16fc00505be0b2c20888f085bf109420988ee859700140cb88f485870014161428d840619a2122c24504c2022c2318259800a000c0cb8867097e2192122c261010a0b2c13041a5861e02120c9c1931752093c55c419384960934556418d97e230741268ac6830b170c12c4129806207ba060c63f0105015e3308362808b0114002800f03090116001800f008a130c44d4045801e0114330818c808b06940078003097e225432d81290982064c022888d066602141f9888f00ae224c16f87e106da29b202bc3ab0b3a1d943868a28808b0fcc44784931936118c02285f7093a112c26b8169033618d4330874f00ae03040c683c5051a224c17b837d0b3a1c6c1f841a5801e000c12281a5111a020c17c818d05f6196c44e42fb80060cc420f8425097e224444783f311290be60d28661010506960078003034a227461a8244834b003c12280030c0e196c0458c3719fe166c44981a502aa1f82122c00f000621820f5c245033607aa17bc425082622b2123c8d90b3a231206dc24701b505ce1238172830f091c0c34063848e33ba024c063009105061238140829b091c0a64093848e024a179c24719310bbe12384688073091c01c4017848e005a017c247005d0b8e1238cc885bf0efc02440c5818a01220a4c1490091078e12381e2814f091c05342dd848e0ec216cc2471b1d036612380d881a3091c06842d7848e0e8a06bc24701ad0b56123875085a3091c3a942cf848e32d215fc24719d90aee12382d683cb091c0f240a9848e02a2145c2471859097e12f804884b7096c024425d84ba0122130c26100910946128804884ab0954024425384a601220f7c24703dd07b612381ec850b0a140244245848e0912045c247011502161238084837b0a2c024419f8b1e012206dcc9900e6027a008c0110cbe000c46e87f70319004606d865b0526130c00840db80320634001819f11b90066001801911ba196c00880030cbe130c46a4019837a000c3c9886900321fac06d818d000629cc64688a48033193400c80030cc6235415d87190e0629cc19d88a4837b19340018869037a19a40018869037a23540dd82cf0eba0aee00184bf098229b446788bf07e622ca0b9c10b02e50ae60008b38843f087c5d18bab054e2e9215bc2051a2d058e2b8826680c7018c0b1428d80c60a320f5c06303d508660318218800f018c003405780c6015a06dc06301b5012e031804a851f018c651428380c6168a140c06318c5099e0318502803b018c00e419380062242061c47108fa064a03ec0630216030c03e426387d204441f14259800a192433442398c9208e211fc00310c5080e3038cb281d303a411f82af040508fe5be82b5165d03a60748b008473098c045423386860062118c1c913aa286415589fe839308c40e489e084630a8c1588a0a845712a4316422999b60a6c0724225844a2b341558abc844b0a8c1588ac0834301ac0d0421f843e2fd41518bea843f0ac41558be6843b087410f8bff055a307a0c3c00f030d087e10e82b3054a302a10ecb27162a0a9c58e420185620ad458e41c183822c0a0fcc1bf17550706585824d150906fe5eb824d155d06c64ec89db097906ae5d88bcf054e2efa058ccd9016208720d1c1ab034606c4206841512b506c616e81ab8cfe06ac2098417100906ae33f88030856254a0d1c965035610844aa4037806e29820b4c1690986068a0b4c16900061e5a0cfc33918de1c820b4c1690cb61fdc0cf41a98412295a0d1c2d90cbe068c0cf41a7850201220d1c7f702d1067e001879a832b0c7c024418d80062262070c38701c2017a0c2c003112d05c60e380ea82ab0a0c0244063800a0eca024c00300920cdc445865b0115) (ReplayFast.packedGroup 6 0x2efc575801b1831033600180fc81930ac415381348187030c56082a51599030e15982ad157900ae06480c3049e00aa012c3950049031e55d824b15a5030e5558acf04962ada036c0a50442022c0428635008a003c00282fd0c52072c00082b900da2e5c15a814b15f902d614380c7034d02be042808b015b18d4022800f142e28545e08647183e08041558bff061e048c188804101ae33ac0438c66814b01340e6409b83b2090c140409785ce011204ac00303b5023e5df82ed183101ee0d080a680db000407589c705dd01861068a8a806702b40208bc3177e2f0413584e7173900c60198031032609340d48b98809b0a14330808a806b23b400187ee80672e7c5e8820914bd00c65568aa504120bc2015cba7049a2aaa00fc041031a007c034820e803f00ac0188041004e0e540198035049a007c5ed870504261a2c02282dd161e09d457380f5009a08f4096806c806b2ac455a8213001e011406c82dd03de07b45668a8909e6002c156832904ea2af437d827714fe0a7462c8acb0602026a019c02b058a00c60208031049a06245f6403180820624561402b80822fcc56481d1008a01a40c4820f182a0e54285802b183e0cb415d81fd04262c745f1804f039e1b2405786fd025604da015c189182a142c022800f0bba00ac16e8117043900ae1ca81fd04262f8c012c5330a9e0e54395872d0dfa1a2404a80b504e5008e28585090a0e3092006c16f001a008c111810b1a620af2011c00d007e0184011810d000a003c01281ca80470034039802b0512008a015c00d0056112c0b786ad096211e4238803107c6137c019802319f202944e0403380e60032018c06101860034225845102221c44011c061001a097401f802b0046030c2258163075204f2006c005089605bc3568023005600d425883e9043600cc255847908f611f423884490886003420180310a6e0332018c47d08e211e423d84ab02de112c356802b004612c41f4821b0066018401a8449001a046412b80c30886100c0ea844f006218b414186690bea058c0a58801137a0f544c54035889612c41f4821b0b9e00ce01a899713360f3c4cc4023804600ae007825f08f611c403082d100f618b2011c023089e1144007829a804701840118a15140e011412d8097054e0aec5134023805600cc13580230426011412d82dd065a09340c34033889611440198043001e053a019c0690962112c0b786ad00560fa412d8061011e112c0b786ad001e01141688033141e26544c089a914260f541ca8131109100ce17580330282264a019c2a500650506225816f0d5a280c4bf8a0507aa0e54424402b84ba0d6c030847b08e200ac15d862c8057097401f844b02de1ab40a082d900550506030800500d2091404782c080c30504110806082830884225816f0d5a12d4258844f08fa003c0c783e9008a096c196814102b206040cd824d00462024184826f02fa06e41ea8197047d066e022844f08a20a6c0c34181889e114414d818082b30504022844f08a20a740ac8181030e0934011418f857e097a0c4c00f031105be007816f03130b5412d416f801e05ba0c3c989133e0ab44c94181935a289c1568a0682fb28844d582ad140505be23c847100d20eec168825a82c7000c4114157863a08945544135975a274c00c40fd826a03f420b88c4827b0004400413581fa1fa208dc1811541045e0f681ef0016046a083c345045103ee00782fe80a7076402940e1830e094203bc07701c103060c780448177027c17140b983e6018c15f83ea8163067c1f5409b8ad2026c11d4097940e0a944d6408f88e20b4a02ac19b0109014e29b81628077071c59e4021854200a200cc13b003200840898b2c8043006409d82e505522cb4002817c803300ec172813b004206ac00c82a90116021431a823901b62ed4559831d04de09ac1388ae11736139c5db403b8276006401d823915660434596403b85ca04ec01081ab14b20a241438271047200ec14a8bb70b662ed201dc20504d62e6a010c13b14b2008457082e505420aa400c803b063a03d4029805504722ed42e780b1000615fc3f1405580a60a8417282a9003200ec010813b0b9e0f3452c8ae105ca0c7407a8097000a08e404281cd15660c24135827103fa11545cd8bb70586131405c405382760464596403b82220bcc6c881d701560f7c0434021803209bc1728107004207c4167402184722aca00cc2e50032098418e4019827608e45da82e504a6087c01d8bb300422edc2d8801904722ed45dc82e500a6173c0d540538132143c1e98c4302de1cc2010c5bf02762ee401d8bb304722ed4287802100a609f4570405380aa09dc5cd4021827600ec5d982e504a6087c04c8239176a00142db81ab00420f341ea8135175e2b8469986d50d0e014c0ab8b2c80a70e2c1d38a59042235b2010c005027608e412982e5043e00ec5d98bb50b6e06ac01080990ace2ee428782a90182014a010cbb5004200b452c8baf022e09dc1d38b9b088e081c29983f904ca2b82029c099017500ee11c825305ca087c09d8bb51772001415481c9027a06242d7803b011e2edc07d8052811f16bc04c85671a3a1b5436d86730dfe1ce42f18baf0a3e0e94312883d17360adc52c822f011e0352029c09900a62ebc01680bb817603cc13e8ae101ea07fa029c51f074a31c40de822f088e)) (q (ReplayFast.packedGroup 6 0x13ec31386150c4a035406e839f0742075c0f4816d0195006e061861b0c4e001c02d80530026189430a80830c86196c00d83630c7e021411c8045001e001426b8003001601642b080dd08a6075c03c80d501660dac1cf83a1019a01740168d0302da13ec05880cb035a03e46b98246805b08e40078169195e099c2b1802d04aa0f0c613402d808a06ac11c815704a6087c0468099182600b460c405b808a003c1894059808a003c27b8ccd1a0608c2005c0b70296002c2288c9b01ba0272029c0130186186c31286150c4e001c04186430cb6006c1b18085008a003c0028463055201ac029805b09ae000c06a8ccd032215841b5839f07420abc07e80c502f20164466824702620bd458f405b8186186c313800700a6003c02282a900d6020c231865b06c602143128013000a023c3ac8191038e340408480d5022a117405884d301120aba029c045055200de00781b480370114007853700360aa4035803700a606d40734053808a0aa400784fb053100de02282fb0551006e63885370106003c00d84b5095e048405b82fb006e011c06e80b3035e07a2023c15d069100de022803702ea025201bc121095e12d40418085008a003c00280dd073e0e841b580b303d233ac05881bb0006068c0ed82e7181d006e0078a39001e05a40228231195e025c07b40078c4e1854312861b0186004c0028077030a19a43218195000e14dc00d8311060e00dc02384d706220c3c022800504f611f431e82e702f60b04020404784fa0a7a01bc01b06220c3c29b8195006e120c255815301ce13ec0238473011d011e0078588806f006c1838311061e003c16f801b062231c429b819506c6003c0228005017e18f407384bd18ca0fdc092805b014a00dc1578197008d006e29b8195001e05a402282a9046232bc04b805304ce15b402a830b004201f40524007800a01dc33481950c860d8c0c286270c2a189430d80c30026003c0b480450036135c02a82e7015a017c1548231195e0194666848b0ac2001c10c838107420c24017818302f200aa032c16102ba02da02fc00f061e0c1c2ef804100b609fc052401b808a0b9c00d403d801e01cc0b680d7193500ee158824b13f9006e061861b0c4a189c03b8185000a19a401d81950c86004c02280ad007a275c00d824b061e27aa01ec195007a0c3c02080a5021a07d201eccaf008a019411882a9032a003c0b480a500fa09ac1378315048204cc003853b199a047c0b280b700be007401e810702ad01f60b4831900820484017807d016d00ee0ca8643008a126c18383090042010405680a5021a0002010c045043e025c118800f02d2001401080c901c606fc01d807d005d01de30a8c370cb6195c03b808b01bd0126024830f0c15037e00280d982aa08b203bc59b0cb6022c30a8045000a15140aa8cff01b20b2c2dd81d30e8d011e023841f047d00de06f8381087205a401b814700ee0072061c0c304b5032e1f580cb08fe0e041e540e78b5a134c0a884bc817b065c09f402d805a14441ea80bc81a3305c58c82ad17f9030e00782d080eb030c03a4097864a006a04ac14501922cf415183250031023e0228005038a03a200dc3231401005e1a4857500c9004e00d85cb0a3e147429084f30aae004c041865b010602141308045001e001414c815f02921384051809505f1004e2ab85590c4e189400d81010b96147429084f3001e034405280130b120a6c092804a8027147c290851b0a3a172c00d86250c2a189c2ac855701a2022c052801301ce134c321804504620aa402d802f02ae005c064801901c60b6c5e440178116042c02240138202006c2ac85210a36147428f85cb0c4a189c2ab80d1014a06cc045871f0c8613cc022800f000a0a4c0098483095a012c1318589002e110c192808e802713bc2e585210a36147428f81010036189430a86270ab2155c068808b0e3e190c00784f3008a004c14d82310552016c00b8157012e042e09980ad00ca041e12782e1026903460228005032a19a4101815504fa16ac22a8293088e071c181404b8322044c3ac401b821604042e5851f0a3a146c29084f309de003c0b48045000a189c08381f701a202141308253022218942ac8557009607ec6968d5905ce09e427080a300350446041865b069103463138341001e042c27985210a3a041c0eb804506120c1c10f810102ce147c28d812b025a06540568041049605cc17981f101a204445718bbd14b605dc0d5412d8b9608ca00bc00f03ae05a4130801700fa0bca095c10b001e13cc290851d020e01141848307043e0c3408085cb0a3605a400280c9064a0064151803b068619a43128195037e005c03ec10d00f9042e080851f0a3a021a080c51f0a3a1484279800f0c4e0404083814b0256042a083c045001e126c0974101808a0b9c0078627025a147c28e851b0a4213cc0228005020e021408082a902960b2438f4101810a003c1878269008204040f1829a820f003c313812d0b96147429084f3008a0014129810b02960aa409b8269032a19a40db8106826f147429084f3008a003c097c2990551042e096851f0216094c2e5851f0a3a13cc0078005032a19a4072858908c904b628e852109e601140078005038a189c07480970b120512095cc9b0115042e64d808282070b9409782b3054e2c4a06cc0030205006e02e8bef17c2) (q (ReplayFast.packedGroup 6 0x60008154800f000c000819503b6001c02b40098006011400282f6800f000c02283510dda1bd4381871d1ab6119c32880711151000600480010c92190c3238007001e0044009800d003e002c0dd80288017001c32386490002002400880130c860034005806900aa021400281cb014a024c1a0815d001e0c646a98ca08017007c02a8085008a003c002800b0562032415983070382048c0e18015020a06ec0dc8477016d005605280d308a9003626b8085008a001408680a501b6003424d845505ae034a006c00d0175004e0088055010a0024323800f000a0c24009826f08aa06e41438477091204a2009c309061e011400782a904de06e423b80648023021400480010c92191c0038005038e046408681050026004400a8017010a00140e3810d003e0c3c08c8045001e0b5416e80b901a201d410e804d07aa060c25f821a802b00440098001000a071c089810d038a00243248647000e005400c82dd095208ac244804a80330114007800b0562032415981c10246053c18b8d5f006100560098001000a071c08281130232071404280090c8e001c1878015008a003c16a82dd07723294081804d04e210041494015810a0c3c0008105021a046407980090c8e011400d815701920c94071827104d62b945e7831b00a22e82008c001000a071c082810d0232071404280090c92190c3238007008a003c0a68c5f093e005c33080110456120430285890192008409d8bd304e2005200bc045003e02bc1878157049e2b8c13880328027000400281428013002417e80090002001404840098002029400481bb01f500263238001000a05fc0e28c5f04b1000604280131922198432d8363004a004c00e8017000e000414382dd166e09c42d88b3a8003198432d8363004a0c3c000801301e6005c3248647000e011409c806904d60a1c138811b02d60c5c00485b10a8e294c08e8b4c80132e4c1568b68800302143218017003a006400086490c8e003c0b48007008a0c540118b37135e26c409c802f01ae056c2978b350b6e002402b4023802e0004050800f00c600fc05a4013802e191c02280130046000405082f305c604e2011c013003a005c3218019801e0004011830f03c226c405481a08027005c3218647000e004c052822100d2000400c818b001e001413780850612115405e802901dd006600080a5042608840068069001e0a2c1378019014e09b44dd4019801e0a2c021800100460b540b48045061200640f580bd01de009c1538a55169e2e4c1628b8c804f2a5452380f515b5004e052801d002e190c3238045000226bc4d88013012a085c042830900cd004e0078012804b000400b4023861e038200ec6470c92005c1278023003a07740608084803b092c00e802501420bcc122402584960774022806d043d008e042804503be32441438316803b021418781e680370114324864713ba0214056813b01922f5a00bc0170c92190c3238045001e2e5c4e389c516720ad41558afd16d60694075809f02da006c0f2808508b61d2200dc00f02da021c64540178c92190c3238007001e0b5400b81fd1722271c4e28b8b0046006c5bc8227042a29445a5801d007e00940798c7f079a0b32012c04f072a009c6cb806e803b29440128a9e80372e5c00782d5008a0acc1538afd16d6010c09180fe803302ac04981d6802f19240038019002e2e4200cc0f30149005e0078117001e018c01c82dd05aa1924323804500c2005c00c80cf0c922d2c13582dd0c920114323800f05aa006431f801d0006006a00ec2dd0c92067200dcb9708122daa00ccc2516460ab4602401794fa28fc1568a68802b00542db85b517a900565e585b11799004e18780a900f5002e0fc80c70492093c5fc40098012026a003c5cb0c4e189430d80c3001e001c0058013002a19243218037032a0c3c00b815d00ca00a400c80ad008204341224017806e0c441878195024a001400b801b045e050c0c5401b890600f40ba80ea802f003c05b808e802b00540034013800e004c00ac08b034d004e00580070c4e1854312861b0186004c00786490c86005c0ca801b1472005200dc195001e28e40ca805b09ae122c2af8555001e05a400d8cb103220c141c4807f0056049c0cc801c8057011400284bd18ca0fd405182ae803706f400cc045000a072c07440178abe15540028085060e005c31b8c6b003208bc0c881b6803302141838c6b09ae0c3c0078169024602dc13e829101e203b465e4017810a0c441878045001e00540918017016e12b4269815300ba0a4c63d810f0362284401d8a24802b001404780150eb1005e0428311061e001401e828702e1002e003855f0aaa189c312861b0186004c0078169008a0aa4118809700161924321865b01020d8c14781a7010a005c02a831506160084020807d01b5005e0078169000a12f410c8573078e0224221802f0055002e2aa80050106022c334804901ca0c7c04a8044800f189c312861b0186011400780070106196c029800b0906047c03280b7008e0a5c00b8575019200641518bc88017030c30d8627000e016c0298083010a18543128013008a003c002801b005a025c005805901aa15842a98155038d00b600d80c30c36189c003805b00a6020c32180850472004c007802d02aa01760228005038e272c4d882b1137100b668184f70ac2) (ReplayFast.packedGroup 1 0x18001000a065c190800101060d040458005009a036414640018cb6000401a80070011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19439 : (runProg 6 (evenMask 217) (s19439,get4 s19439 0) p19439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h46 h64 h78 h87 h88 h91 h94 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s19439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4872,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,Z6496,Z992,Z992⟩,⟨Z2047,Z7695,Z2047,Z2047⟩,Z2999⟩,⟨⟨Z184,(R Z5094 u78 78),Z184,Z184⟩,⟨(R u88 (R u87 Z1228 87) 88),Z6898,(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u107 Z2236 107),Z3339⟩,⟨⟨(R u88 Z382 88),Z5312,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1466,(R Z7186 u16 16),Z1466,Z1466⟩,(R u113 Z2518 113),Z3637⟩,⟨⟨Z605,Z5990,Z605,Z605⟩,⟨(R u107 Z1815 107),(R Z7371 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2754,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4913 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1026 88),Z6646,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z2064,Z7805,Z2064,Z2064⟩,(R u124 Z3093 124)⟩,⟨⟨(R u65 Z226 65),(R Z5142 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z6929 u16 16),Z1307,Z1307⟩,(R u124 (R u107 Z2274 107) 124),Z3392⟩,⟨⟨(R u65 Z437 65),Z5492,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),Z7255,(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,(R u113 Z2552 113),Z3764⟩,⟨⟨(R (R (R Z692 u13 13) u16 16) u30 30),Z6118,(R (R (R Z692 u13 13) u16 16) u30 30),(R (R (R Z692 u13 13) u16 16) u30 30)⟩,⟨Z1869,Z7409,Z1869,Z1869⟩,(R u87 Z2822 87),Z4236⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4986,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1082 87),(R Z6764 u16 16),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2090,(R (R (R Z3180 u30 30) u61 61) u64 64)⟩,⟨⟨Z283,(R Z5170 u78 78),Z283,Z283⟩,⟨(R u94 Z1339 94),Z6990,(R u94 Z1339 94),(R u94 Z1339 94)⟩,(R u46 (R u45 Z2331 45) 46),Z3493⟩,⟨⟨Z500,Z5791,Z500,Z500⟩,⟨(R u87 Z1612 87),(R Z7309 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u113 Z2616 113),Z3829⟩,⟨⟨Z821,(R Z6270 u16 16),Z821,Z821⟩,⟨(R u109 Z1918 109),Z7449,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u88 Z2876 88),Z4686⟩⟩,⟨⟨⟨Z141,(R Z5060 u78 78),Z141,Z141⟩,⟨(R u94 (R u88 Z1135 88) 94),Z6800,(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,(R Z2203 u110 110),(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z333,Z5193,Z333,Z333⟩,⟨(R u27 Z1371 27),Z7071,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u49 Z2490 49),Z3559⟩,⟨⟨(R u107 Z551 107),Z5837,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1742,(R Z7330 u16 16),Z1742,Z1742⟩,Z2677,Z3882⟩,⟨⟨Z904,Z6342,Z904,Z904⟩,⟨Z1988,Z7525,Z1988,Z1988⟩,Z2963,(R Z4755 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z6520,Z999,Z999⟩,⟨Z2051,Z7721,Z2051,Z2051⟩,(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z188,(R Z5100 u78 78),Z188,Z188⟩,⟨(R u88 (R u87 Z1237 87) 88),Z6907,(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,(R u107 Z2240 107),Z3357⟩,⟨⟨Z390,Z5325,Z390,Z390⟩,⟨(R u94 Z1494 94),Z7196,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u49 Z2524 49),Z3660⟩,⟨⟨Z611,Z6034,Z611,Z611⟩,⟨Z1833,(R Z7378 u16 16),Z1833,Z1833⟩,Z2764,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4919 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1031,Z6696,Z1031,Z1031⟩,Z2068,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u65 Z239 65),(R Z5147 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1315,Z6936,Z1315,Z1315⟩,(R u124 (R u107 Z2278 107) 124),Z3413⟩,⟨⟨Z459,Z5606,Z459,Z459⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z7293 u16 16),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R u113 Z2556 113),Z3793⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z6194,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1877,Z7418,Z1877,Z1877⟩,(R u87 Z2831 87),Z4252⟩⟩,⟨⟨⟨Z87,Z5021,Z87,Z87⟩,⟨Z1101,(R Z6769 u16 16),Z1101,Z1101⟩,Z2101,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R Z295 u78 78),(R Z5176 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1344 94),Z6997,(R u94 Z1344 94),(R u94 Z1344 94)⟩,(R u46 (R u45 Z2336 45) 46),Z3500⟩,⟨⟨(R Z507 u78 78),Z5798,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z7315 u16 16),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R Z2649 u60 60),Z3843⟩,⟨⟨(R Z828 u96 96),(R Z6282 u16 16),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u109 Z1931 109),Z7466,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u88 Z2882 88),Z4702⟩⟩,⟨⟨⟨Z161,(R Z5069 u78 78),Z161,Z161⟩,⟨Z1140,Z6835,Z1140,Z1140⟩,(R u43 Z2214 43),(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨(R u87 Z340 87),Z5242,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1415 27),Z7126,(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u49 Z2496 49),Z3591⟩,⟨⟨Z568,Z5852,Z568,Z568⟩,⟨Z1768,(R Z7348 u16 16),Z1768,Z1768⟩,(R u49 Z2694 49),Z3886⟩,⟨⟨Z908,Z6410,Z908,Z908⟩,⟨(R Z1994 u110 110),Z7584,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2971,(R Z4763 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4894,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,Z6548,Z1009,Z1009⟩,⟨Z2055,Z7746,Z2055,Z2055⟩,(R u124 Z3080 124)⟩,⟨⟨Z192,(R Z5119 u78 78),Z192,Z192⟩,⟨Z1279,(R Z6918 u16 16),Z1279,Z1279⟩,(R u43 Z2246 43),Z3375⟩,⟨⟨(R u88 Z395 88),Z5384,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u94 Z1498 94),Z7238,(R u94 Z1498 94),(R u94 Z1498 94)⟩,(R u49 Z2528 49),Z3688⟩,⟨⟨Z615,Z6052,Z615,Z615⟩,⟨Z1850,(R Z7388 u16 16),Z1850,Z1850⟩,Z2781,(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4935,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1039,Z6721,Z1039,Z1039⟩,Z2076,(R u109 Z3137 109)⟩,⟨⟨Z261,(R Z5160 u78 78),Z261,Z261⟩,⟨Z1322,Z6949,Z1322,Z1322⟩,(R u109 Z2322 109),Z3439⟩,⟨⟨Z475,Z5646,Z475,Z475⟩,⟨(R u32 Z1575 32),(R Z7299 u16 16),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u49 Z2576 49),Z3810⟩,⟨⟨Z772,(R Z6236 u16 16),Z772,Z772⟩,⟨Z1882,Z7438,Z1882,Z1882⟩,Z2841,Z4548⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5042,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1122 88),(R Z6775 u16 16),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u109 (R u107 Z2141 107) 109),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z299 u78 78),(R Z5181 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1350 94),Z7024,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3517⟩,⟨⟨(R Z511 u78 78),Z5816,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R Z7321 u16 16),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1649 u16 16) u24 24) u30 30) 32) u64 64)⟩,(R Z2653 u60 60),Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6306,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,Z7479,Z1956,Z1956⟩,Z2893,Z4716⟩⟩,⟨⟨⟨Z165,(R Z5080 u78 78),Z165,Z165⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6857,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,(R u107 Z2226 107),Z3321⟩,⟨⟨(R u87 Z346 87),Z5280,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1421 27),(R Z7174 u16 16),(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u113 Z2507 113),Z3616⟩,⟨⟨(R Z590 u16 16),Z5862,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1775,(R Z7354 u16 16),Z1775,Z1775⟩,(R u113 Z2720 113),Z4080⟩,⟨⟨Z932,Z6426,Z932,Z932⟩,⟨(R (R Z2017 u37 37) u47 47),Z7592,(R (R Z2017 u37 37) u47 47),(R (R Z2017 u37 37) u47 47)⟩,(R u124 Z2976 124),Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4904 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1021 88),Z6562,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2060,Z7755,Z2060,Z2060⟩,(R u124 Z3087 124)⟩,⟨⟨(R u1 Z200 1),(R Z5123 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1302 u91 91),(R Z6925 u16 16),(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2269 107),Z3384⟩,⟨⟨(R u88 Z399 88),Z5462,(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1518,Z7250,Z1518,Z1518⟩,(R u49 Z2532 49),Z3758⟩,⟨⟨(R u109 Z659 109),Z6078,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1859,Z7398,Z1859,Z1859⟩,Z2786,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4964,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,Z6742,Z1067,Z1067⟩,Z2082,(R u109 Z3147 109)⟩,⟨⟨Z269,(R Z5165 u78 78),Z269,Z269⟩,⟨Z1335,Z6966,Z1335,Z1335⟩,(R u109 Z2326 109),Z3467⟩,⟨⟨Z488,Z5746,Z488,Z488⟩,⟨(R u32 Z1582 32),(R Z7303 u16 16),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2603 113),Z3817⟩,⟨⟨Z776,(R Z6256 u16 16),Z776,Z776⟩,⟨Z1886,Z7442,Z1886,Z1886⟩,(R (R Z2864 u24 24) u64 64),Z4656⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5050,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 Z1129 94),Z6782,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z2195,Z3263⟩,⟨⟨(R Z323 u23 23),(R Z5186 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1357,(R Z7055 u16 16),Z1357,Z1357⟩,Z2435,Z3524⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z5827,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7326 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u124 Z2669 124),Z3874⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6326,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1976,Z7486,Z1976,Z1976⟩,(R u113 Z2937 113),Z4745⟩⟩,⟨⟨⟨Z175,(R Z5087 u78 78),Z175,Z175⟩,⟨(R u88 (R u87 Z1182 87) 88),Z6871,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,(R u107 Z2232 107),Z3326⟩,⟨⟨Z360,Z5298,Z360,Z360⟩,⟨(R u124 Z1454 124),(R Z7181 u16 16),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2513 113),Z3620⟩,⟨⟨Z594,Z5871,Z594,Z594⟩,⟨Z1781,(R Z7358 u16 16),Z1781,Z1781⟩,Z2743,Z4104⟩,⟨⟨(R Z959 u23 23),Z6438,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2032,Z7628,Z2032,Z2032⟩,(R u124 Z2987 124),Z4795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4876,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z993,Z6506,Z993,Z993⟩,⟨Z2048,Z7706,Z2048,Z2048⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z185,(R Z5096 u78 78),Z185,Z185⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z6901 u16 16),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u107 Z2237 107),Z3351⟩,⟨⟨(R u88 Z385 88),Z5314,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1477,Z7189,Z1477,Z1477⟩,(R u113 Z2521 113),Z3639⟩,⟨⟨Z606,Z6006,Z606,Z606⟩,⟨(R u107 Z1818 107),(R Z7374 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2755,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4915 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1027 88),Z6658,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2065,Z7806,Z2065,Z2065⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z227 65),(R Z5143 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z6930 u16 16),Z1309,Z1309⟩,(R u107 Z2275 107),Z3394⟩,⟨⟨(R u65 Z440 65),Z5501,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u94 Z1567 94) u96 96),Z7274,(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,(R u113 Z2553 113),Z3765⟩,⟨⟨Z724,Z6174,Z724,Z724⟩,⟨Z1873,Z7412,Z1873,Z1873⟩,Z2827,Z4240⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4987,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),(R Z6765 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2096,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨Z286,(R Z5171 u78 78),Z286,Z286⟩,⟨(R u94 Z1340 94),Z6994,(R u94 Z1340 94),(R u94 Z1340 94)⟩,(R u46 (R u45 Z2332 45) 46),Z3495⟩,⟨⟨Z501,Z5792,Z501,Z501⟩,⟨(R u87 Z1613 87),(R Z7310 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u113 Z2617 113),Z3830⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z6274 u16 16),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u109 Z1924 109),Z7450,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 Z2877 128),Z4688⟩⟩,⟨⟨⟨Z158,(R Z5065 u78 78),Z158,Z158⟩,⟨(R u94 (R u88 Z1136 88) 94),Z6808,(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,(R Z2204 u110 110),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u87 Z334 87),Z5209,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u27 Z1383 27),Z7072,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u49 Z2491 49),Z3572⟩,⟨⟨(R u107 Z556 107),Z5838,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1754,(R Z7343 u16 16),Z1754,Z1754⟩,Z2681,Z3883⟩,⟨⟨Z905,Z6344,Z905,Z905⟩,⟨(R Z1990 u110 110),Z7527,(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2965,(R Z4760 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z6526,Z1003,Z1003⟩,⟨Z2052,Z7728,Z2052,Z2052⟩,(R u107 Z3037 107)⟩,⟨⟨Z189,(R Z5101 u78 78),Z189,Z189⟩,⟨(R u88 Z1239 88),Z6913,(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u107 Z2241 107),Z3359⟩,⟨⟨(R u88 Z391 88),Z5326,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u94 Z1495 94),Z7198,(R u94 Z1495 94),(R u94 Z1495 94)⟩,(R u49 Z2525 49),Z3680⟩,⟨⟨Z612,(R Z6038 u16 16),Z612,Z612⟩,⟨Z1837,(R Z7379 u16 16),Z1837,Z1837⟩,Z2769,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4920 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1032 88),(R Z6715 u16 16),(R u88 Z1032 88),(R u88 Z1032 88)⟩,Z2069,(R u124 Z3098 124)⟩,⟨⟨Z244,(R Z5157 u78 78),Z244,Z244⟩,⟨Z1316,Z6940,Z1316,Z1316⟩,(R u109 Z2318 109),Z3417⟩,⟨⟨Z469,Z5619,Z469,Z469⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R Z7294 u16 16),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,(R u113 Z2557 113),Z3794⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z6206,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z1878,Z7421,Z1878,Z1878⟩,(R u87 Z2833 87),Z4284⟩⟩,⟨⟨⟨Z88,Z5023,Z88,Z88⟩,⟨Z1102,(R Z6772 u16 16),Z1102,Z1102⟩,(R u109 (R u107 Z2129 107) 109),(R u94 Z3202 94)⟩,⟨⟨Z296,(R Z5177 u78 78),Z296,Z296⟩,⟨(R u94 Z1345 94),Z6998,(R u94 Z1345 94),(R u94 Z1345 94)⟩,(R u46 (R u45 Z2337 45) 46),Z3501⟩,⟨⟨(R Z508 u78 78),Z5802,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R Z7316 u16 16),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32),(R u32 (R (R (R Z1646 u16 16) u24 24) u30 30) 32)⟩,(R Z2650 u60 60),Z3847⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z6288 u16 16),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1939,Z7475,Z1939,Z1939⟩,(R u128 (R u88 Z2884 88) 128),Z4704⟩⟩,⟨⟨⟨Z162,(R Z5071 u78 78),Z162,Z162⟩,⟨(R u88 (R u87 Z1175 87) 88),Z6837,(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,(R u43 Z2222 43),Z3317⟩,⟨⟨(R u87 Z342 87),Z5245,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1416 27),Z7131,(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u49 Z2502 49),Z3613⟩,⟨⟨Z579,Z5853,Z579,Z579⟩,⟨Z1770,(R Z7349 u16 16),Z1770,Z1770⟩,(R u113 Z2708 113),Z3976⟩,⟨⟨Z929,Z6412,Z929,Z929⟩,⟨(R Z1995 u110 110),Z7586,(R Z1995 u110 110),(R Z1995 u110 110)⟩,(R Z2972 u60 60),(R Z4764 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4896,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1016 88),Z6550,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2057,Z7748,Z2057,Z2057⟩,(R u124 Z3082 124)⟩,⟨⟨Z193,(R Z5120 u78 78),Z193,Z193⟩,⟨Z1286,(R Z6919 u16 16),Z1286,Z1286⟩,(R u43 Z2247 43),Z3378⟩,⟨⟨(R u88 Z396 88),Z5391,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u94 Z1499 94),Z7242,(R u94 Z1499 94),(R u94 Z1499 94)⟩,(R u49 Z2529 49),Z3691⟩,⟨⟨Z616,Z6058,Z616,Z616⟩,⟨Z1851,(R Z7390 u16 16),Z1851,Z1851⟩,Z2782,(R Z4174 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4937,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u23 23),Z6725,(R Z1063 u23 23),(R Z1063 u23 23)⟩,Z2077,(R u109 Z3139 109)⟩,⟨⟨Z262,(R Z5161 u78 78),Z262,Z262⟩,⟨Z1323,Z6960,Z1323,Z1323⟩,(R u109 Z2323 109),Z3452⟩,⟨⟨Z483,Z5652,Z483,Z483⟩,⟨(R u32 Z1576 32),(R Z7300 u16 16),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u49 Z2579 49),Z3811⟩,⟨⟨Z773,(R Z6238 u16 16),Z773,Z773⟩,⟨Z1883,Z7439,Z1883,Z1883⟩,Z2843,Z4552⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5043,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 (R u88 Z1123 88) 94),(R Z6776 u16 16),(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,Z2155,(R (R (R Z3235 u47 47) u61 61) u64 64)⟩,⟨⟨Z300,(R Z5182 u78 78),Z300,Z300⟩,⟨(R u94 Z1351 94),Z7032,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3519⟩,⟨⟨Z512,Z5818,Z512,Z512⟩,⟨(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R Z7322 u16 16),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64),(R (R u32 (R (R Z1650 u16 16) u24 24) 32) u64 64)⟩,(R Z2654 u60 60),Z3861⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6308,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1959,Z7481,Z1959,Z1959⟩,(R u49 Z2902 49),Z4720⟩⟩,⟨⟨⟨Z166,(R Z5083 u78 78),Z166,Z166⟩,⟨(R u88 (R u87 Z1179 87) 88),Z6863,(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,(R u107 Z2227 107),Z3322⟩,⟨⟨Z353,Z5281,Z353,Z353⟩,⟨(R u32 Z1424 32),(R Z7175 u16 16),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2508 113),Z3617⟩,⟨⟨(R Z591 u16 16),Z5864,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1778,(R Z7355 u16 16),Z1778,Z1778⟩,(R u113 Z2726 113),Z4092⟩,⟨⟨Z933,Z6430,Z933,Z933⟩,⟨(R (R Z2020 u37 37) u47 47),Z7593,(R (R Z2020 u37 37) u47 47),(R (R Z2020 u37 37) u47 47)⟩,(R u124 Z2984 124),Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4906 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1022 88),Z6564,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2061,Z7757,Z2061,Z2061⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨(R u1 Z206 1),(R Z5125 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1304 u91 91),(R Z6926 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u107 Z2270 107),Z3385⟩,⟨⟨Z406,Z5473,Z406,Z406⟩,⟨(R u94 Z1550 94),Z7251,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u113 Z2549 113),Z3761⟩,⟨⟨(R u109 Z660 109),Z6086,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1862,Z7400,Z1862,Z1862⟩,Z2787,(R Z4186 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4982,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1068 u23 23),(R Z6748 u16 16),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2084,(R u109 Z3150 109)⟩,⟨⟨Z270,(R Z5166 u78 78),Z270,Z270⟩,⟨Z1336,Z6969,Z1336,Z1336⟩,(R u109 Z2327 109),Z3488⟩,⟨⟨Z489,Z5752,Z489,Z489⟩,⟨(R u27 Z1585 27),(R Z7304 u16 16),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R u113 Z2604 113),Z3818⟩,⟨⟨Z808,(R Z6264 u16 16),Z808,Z808⟩,⟨Z1887,Z7445,Z1887,Z1887⟩,(R (R Z2865 u24 24) u64 64),Z4668⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5056,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u94 (R u88 Z1132 88) 94),Z6783,(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,Z2196,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z328,(R Z5188 u78 78),Z328,Z328⟩,⟨(R u27 Z1361 27),(R Z7057 u16 16),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3525⟩,⟨⟨(R u107 Z542 107),Z5828,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7327 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u124 Z2671 124),Z3875⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6328,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1979,Z7491,Z1979,Z1979⟩,Z2942,Z4749⟩⟩,⟨⟨⟨Z178,(R Z5089 u78 78),Z178,Z178⟩,⟨(R u88 (R u87 Z1183 87) 88),Z6872,(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,(R u107 Z2233 107),Z3327⟩,⟨⟨Z366,Z5302,Z366,Z366⟩,⟨(R u124 Z1455 124),(R Z7183 u16 16),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u113 Z2515 113),Z3632⟩,⟨⟨Z599,(R Z5966 u16 16),Z599,Z599⟩,⟨Z1782,(R Z7359 u16 16),Z1782,Z1782⟩,Z2748,Z4108⟩,⟨⟨(R Z986 u91 91),Z6442,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2034,Z7689,Z2034,Z2034⟩,(R u124 Z2988 124),Z4868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z997,Z6514,Z997,Z997⟩,⟨Z2049,Z7714,Z2049,Z2049⟩,(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z186,(R Z5097 u78 78),Z186,Z186⟩,⟨(R u88 (R u87 Z1231 87) 88),Z6902,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u107 Z2238 107),Z3352⟩,⟨⟨(R u88 Z387 88),Z5321,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨(R (R (R Z1489 u13 13) u30 30) u61 61),Z7191,(R (R (R Z1489 u13 13) u30 30) u61 61),(R (R (R Z1489 u13 13) u30 30) u61 61)⟩,Z2522,Z3641⟩,⟨⟨Z607,Z6008,Z607,Z607⟩,⟨(R u107 Z1819 107),(R Z7375 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2757,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4916 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1028 88),Z6660,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2066,Z7828,Z2066,Z2066⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u65 Z231 65),(R Z5144 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1310,Z6932,Z1310,Z1310⟩,(R u124 (R u107 Z2276 107) 124),Z3395⟩,⟨⟨(R u65 Z446 65),Z5504,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),Z7281,(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,(R u113 Z2554 113),Z3767⟩,⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),Z6178,(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨Z1875,Z7413,Z1875,Z1875⟩,(R u87 Z2828 87),Z4246⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1093,(R Z6766 u16 16),Z1093,Z1093⟩,Z2099,(R u94 Z3191 94)⟩,⟨⟨Z289,(R Z5173 u78 78),Z289,Z289⟩,⟨Z1342,Z6995,Z1342,Z1342⟩,(R u46 (R u45 Z2333 45) 46),Z3496⟩,⟨⟨Z505,Z5794,Z505,Z505⟩,⟨Z1614,(R Z7313 u16 16),Z1614,Z1614⟩,Z2628,Z3831⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z6278 u16 16),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u109 Z1925 109),Z7451,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u88 Z2879 88),Z4692⟩⟩,⟨⟨⟨Z159,(R Z5067 u78 78),Z159,Z159⟩,⟨(R u88 Z1137 88),Z6812,(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2205,(R u128 Z3304 128)⟩,⟨⟨Z335,Z5220,Z335,Z335⟩,⟨Z1413,Z7080,Z1413,Z1413⟩,(R u49 Z2493 49),Z3579⟩,⟨⟨(R Z559 u91 91),Z5843,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨Z1755,(R Z7346 u16 16),Z1755,Z1755⟩,(R u49 Z2682 49),Z3884⟩,⟨⟨Z906,Z6350,Z906,Z906⟩,⟨(R Z1991 u110 110),Z7529,(R Z1991 u110 110),(R Z1991 u110 110)⟩,(R Z2968 u60 60),(R Z4761 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4889,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1004,Z6528,Z1004,Z1004⟩,⟨Z2053,Z7730,Z2053,Z2053⟩,(R u107 Z3042 107)⟩,⟨⟨Z190,(R Z5116 u78 78),Z190,Z190⟩,⟨(R (R u88 Z1253 88) u96 96),Z6915,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,(R u43 Z2243 43),Z3372⟩,⟨⟨(R u88 Z393 88),Z5344,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u94 Z1496 94),Z7200,(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u49 Z2526 49),Z3684⟩,⟨⟨Z613,Z6044,Z613,Z613⟩,⟨Z1840,(R Z7381 u16 16),Z1840,Z1840⟩,Z2778,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4924,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1033 88),Z6716,(R u88 Z1033 88),(R u88 Z1033 88)⟩,Z2070,(R u124 Z3102 124)⟩,⟨⟨Z247,(R Z5158 u78 78),Z247,Z247⟩,⟨Z1317,Z6941,Z1317,Z1317⟩,(R u109 Z2319 109),Z3418⟩,⟨⟨Z471,Z5638,Z471,Z471⟩,⟨Z1572,(R Z7296 u16 16),Z1572,Z1572⟩,(R u113 Z2558 113),Z3799⟩,⟨⟨Z752,Z6218,Z752,Z752⟩,⟨Z1879,Z7434,Z1879,Z1879⟩,Z2834,Z4352⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5030,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1105,(R Z6773 u16 16),Z1105,Z1105⟩,(R u109 (R u107 Z2139 107) 109),Z3211⟩,⟨⟨(R Z297 u78 78),(R Z5178 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1346 94),Z6999,(R u94 Z1346 94),(R u94 Z1346 94)⟩,(R u46 (R u45 Z2338 45) 46),Z3505⟩,⟨⟨Z509,Z5807,Z509,Z509⟩,⟨(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),(R Z7317 u16 16),(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64),(R (R u32 (R (R Z1647 u24 24) u30 30) 32) u64 64)⟩,Z2651,Z3848⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6298,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z7476,Z1943,Z1943⟩,(R u88 Z2885 88),Z4706⟩⟩,⟨⟨⟨Z163,(R Z5072 u78 78),Z163,Z163⟩,⟨(R u88 (R u87 Z1176 87) 88),Z6842,(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,(R u43 Z2224 43),Z3318⟩,⟨⟨(R u87 Z343 87),Z5267,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u32 (R u27 Z1418 27) 32),Z7160,(R u32 (R u27 Z1418 27) 32),(R u32 (R u27 Z1418 27) 32)⟩,(R u49 Z2505 49),Z3614⟩,⟨⟨(R Z586 u16 16),Z5855,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1772,(R Z7350 u16 16),Z1772,Z1772⟩,(R u113 Z2718 113),(R Z3980 u78 78)⟩,⟨⟨Z930,Z6418,Z930,Z930⟩,⟨Z1996,Z7590,Z1996,Z1996⟩,(R u124 Z2973 124),(R Z4766 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4897,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1017,Z6554,Z1017,Z1017⟩,⟨Z2058,Z7750,Z2058,Z2058⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z194,(R Z5121 u78 78),Z194,Z194⟩,⟨Z1287,(R Z6921 u16 16),Z1287,Z1287⟩,(R u43 Z2249 43),Z3380⟩,⟨⟨Z397,Z5403,Z397,Z397⟩,⟨(R u94 Z1500 94),Z7244,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u49 Z2530 49),Z3716⟩,⟨⟨Z617,Z6062,Z617,Z617⟩,⟨Z1853,(R Z7392 u16 16),Z1853,Z1853⟩,Z2784,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4939,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1064 u23 23),Z6727,(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z2079,(R u109 Z3141 109)⟩,⟨⟨Z263,(R Z5163 u78 78),Z263,Z263⟩,⟨Z1327,Z6961,Z1327,Z1327⟩,(R u109 Z2324 109),Z3460⟩,⟨⟨Z484,Z5741,Z484,Z484⟩,⟨(R u32 (R u27 Z1578 27) 32),(R Z7301 u16 16),(R u32 (R u27 Z1578 27) 32),(R u32 (R u27 Z1578 27) 32)⟩,(R u49 Z2588 49),Z3813⟩,⟨⟨Z774,(R Z6242 u16 16),Z774,Z774⟩,⟨Z1884,Z7440,Z1884,Z1884⟩,Z2846,Z4648⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5045,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1124 88),(R Z6777 u16 16),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u46 Z2174 46),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z309,(R Z5183 u78 78),Z309,Z309⟩,⟨(R u94 Z1352 94),(R Z7053 u16 16),(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u109 (R u107 Z2420 107) 109),Z3521⟩,⟨⟨(R u43 Z519 43),Z5819,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R Z7324 u16 16),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u24 24) u30 30) 32) u64 64)⟩,(R u124 Z2663 124),Z3866⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6310,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,Z7483,Z1962,Z1962⟩,(R u113 Z2928 113),Z4730⟩⟩,⟨⟨⟨Z167,(R Z5084 u78 78),Z167,Z167⟩,⟨(R u88 (R u87 Z1180 87) 88),Z6869,(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,(R u107 Z2228 107),Z3324⟩,⟨⟨Z354,Z5293,Z354,Z354⟩,⟨(R u32 Z1425 32),(R Z7177 u16 16),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u113 Z2509 113),Z3618⟩,⟨⟨Z592,Z5865,Z592,Z592⟩,⟨Z1779,(R Z7356 u16 16),Z1779,Z1779⟩,Z2731,Z4096⟩,⟨⟨Z934,Z6434,Z934,Z934⟩,⟨Z2023,Z7595,Z2023,Z2023⟩,(R u124 Z2985 124),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4908 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1023,Z6630,Z1023,Z1023⟩,⟨Z2062,Z7759,Z2062,Z2062⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨(R u65 Z221 65),(R Z5126 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,(R Z6927 u16 16),Z1305,Z1305⟩,(R u124 (R u107 Z2271 107) 124),Z3388⟩,⟨⟨(R u1 Z414 1),Z5475,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u94 Z1552 94),Z7253,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u113 Z2550 113),Z3762⟩,⟨⟨(R u109 Z664 109),Z6088,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1863,Z7401,Z1863,Z1863⟩,Z2795,(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4983,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1070 87),Z6758,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2086,(R u109 Z3151 109)⟩,⟨⟨Z272,(R Z5167 u78 78),Z272,Z272⟩,⟨Z1337,Z6982,Z1337,Z1337⟩,(R (R u109 Z2328 109) u110 110),Z3489⟩,⟨⟨Z495,Z5789,Z495,Z495⟩,⟨Z1588,(R Z7305 u16 16),Z1588,Z1588⟩,(R u113 Z2605 113),Z3823⟩,⟨⟨Z810,(R Z6266 u16 16),Z810,Z810⟩,⟨Z1888,Z7446,Z1888,Z1888⟩,(R u88 Z2873 88),Z4672⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5057 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1133 88),Z6787,(R u88 Z1133 88),(R u88 Z1133 88)⟩,Z2201,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨(R u87 Z329 87),(R Z5189 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u27 Z1362 27),(R Z7058 u16 16),(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u128 Z2481 128),Z3553⟩,⟨⟨(R u107 Z545 107),Z5830,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7328 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u124 Z2672 124),Z3880⟩,⟨⟨Z883,Z6336,Z883,Z883⟩,⟨Z1981,Z7512,Z1981,Z1981⟩,Z2946,(R Z4751 u78 78)⟩⟩,⟨⟨⟨Z180,(R Z5091 u78 78),Z180,Z180⟩,⟨(R u88 (R u87 Z1184 87) 88),Z6879,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u107 Z2234 107),Z3328⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z5305,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u124 Z1459 124),(R Z7184 u16 16),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u113 Z2516 113),Z3633⟩,⟨⟨Z602,Z5978,Z602,Z602⟩,⟨Z1784,(R Z7360 u16 16),Z1784,Z1784⟩,Z2749,Z4120⟩,⟨⟨Z989,Z6444,Z989,Z989⟩,⟨Z2044,Z7690,Z2044,Z2044⟩,Z2991,Z4870⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z998,Z6518,Z998,Z998⟩,⟨Z2050,Z7716,Z2050,Z2050⟩,(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z187,(R Z5098 u78 78),Z187,Z187⟩,⟨(R u88 (R u87 Z1233 87) 88),Z6906,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u107 Z2239 107),Z3353⟩,⟨⟨(R u88 Z389 88),Z5322,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u94 Z1493 94),Z7192,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u49 Z2523 49),Z3654⟩,⟨⟨Z608,Z6018,Z608,Z608⟩,⟨(R u107 Z1828 107),(R Z7377 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2759,(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4917 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1029,Z6694,Z1029,Z1029⟩,Z2067,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u65 Z237 65),(R Z5146 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1311,Z6935,Z1311,Z1311⟩,(R u107 Z2277 107),Z3399⟩,⟨⟨(R u65 Z449 65),Z5508,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),Z7288,(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,(R u113 Z2555 113),Z3773⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z6182,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1876,Z7417,Z1876,Z1876⟩,Z2830,Z4248⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5010,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z6768 u16 16),Z1095,Z1095⟩,Z2100,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R Z294 u78 78),(R Z5174 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1343,Z6996,Z1343,Z1343⟩,(R u46 (R u45 Z2335 45) 46),Z3498⟩,⟨⟨(R Z506 u78 78),Z5797,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u87 Z1618 87),(R Z7314 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,Z2647,Z3832⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z6280 u16 16),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u109 Z1930 109),Z7462,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u88 Z2881 88) 128),Z4696⟩⟩,⟨⟨⟨Z160,(R Z5068 u78 78),Z160,Z160⟩,⟨(R u94 Z1138 94),Z6833,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u43 Z2213 43),(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R u87 Z336 87),Z5221,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u32 (R u27 Z1414 27) 32),Z7097,(R u32 (R u27 Z1414 27) 32),(R u32 (R u27 Z1414 27) 32)⟩,(R u49 Z2495 49),Z3589⟩,⟨⟨Z565,Z5845,Z565,Z565⟩,⟨Z1756,(R Z7347 u16 16),Z1756,Z1756⟩,(R u49 Z2688 49),Z3885⟩,⟨⟨Z907,Z6406,Z907,Z907⟩,⟨(R Z1993 u110 110),Z7578,(R Z1993 u110 110),(R Z1993 u110 110)⟩,(R Z2970 u60 60),(R Z4762 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4892,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1005,Z6542,Z1005,Z1005⟩,⟨Z2054,Z7742,Z2054,Z2054⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z191,(R Z5118 u78 78),Z191,Z191⟩,⟨(R u27 Z1255 27),(R Z6917 u16 16),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u43 Z2244 43),Z3373⟩,⟨⟨Z394,Z5346,Z394,Z394⟩,⟨(R u94 Z1497 94),Z7217,(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u49 Z2527 49),Z3686⟩,⟨⟨Z614,Z6050,Z614,Z614⟩,⟨Z1849,(R Z7386 u16 16),Z1849,Z1849⟩,Z2780,(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4932,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1034 88),Z6718,(R u88 Z1034 88),(R u88 Z1034 88)⟩,Z2072,(R u109 Z3134 109)⟩,⟨⟨Z251,(R Z5159 u78 78),Z251,Z251⟩,⟨Z1321,Z6944,Z1321,Z1321⟩,(R u109 Z2321 109),Z3434⟩,⟨⟨Z472,Z5639,Z472,Z472⟩,⟨(R u32 (R u27 Z1573 27) 32),(R Z7297 u16 16),(R u32 (R u27 Z1573 27) 32),(R u32 (R u27 Z1573 27) 32)⟩,Z2574,Z3800⟩,⟨⟨Z753,(R Z6234 u16 16),Z753,Z753⟩,⟨Z1880,Z7437,Z1880,Z1880⟩,Z2840,Z4536⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5036,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1114,(R Z6774 u16 16),Z1114,Z1114⟩,(R u109 (R u107 Z2140 107) 109),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z5179 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1347,Z7023,Z1347,Z1347⟩,(R u46 (R u45 Z2339 45) 46),Z3506⟩,⟨⟨(R Z510 u78 78),Z5810,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R Z7318 u16 16),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩,(R Z2652 u60 60),Z3849⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6300,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1955,Z7477,Z1955,Z1955⟩,(R u128 (R u88 Z2886 88) 128),Z4708⟩⟩,⟨⟨⟨Z164,(R Z5073 u78 78),Z164,Z164⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6844,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3319⟩,⟨⟨(R u87 Z345 87),Z5278,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u32 (R u27 Z1419 27) 32),(R Z7173 u16 16),(R u32 (R u27 Z1419 27) 32),(R u32 (R u27 Z1419 27) 32)⟩,(R u113 Z2506 113),Z3615⟩,⟨⟨(R Z588 u16 16),Z5856,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1774,(R Z7351 u16 16),Z1774,Z1774⟩,(R u113 Z2719 113),(R Z4052 u78 78)⟩,⟨⟨Z931,Z6422,Z931,Z931⟩,⟨Z2006,Z7591,Z2006,Z2006⟩,(R u124 Z2975 124),(R Z4767 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4903,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1020 88),Z6556,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z2059,Z7752,Z2059,Z2059⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨(R u1 Z195 1),(R Z5122 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1301 u91 91),(R Z6922 u16 16),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u43 Z2251 43),Z3382⟩,⟨⟨(R u88 Z398 88),Z5411,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1503,Z7246,Z1503,Z1503⟩,(R u49 Z2531 49),Z3756⟩,⟨⟨(R u109 Z657 109),Z6074,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1856,(R Z7393 u16 16),Z1856,Z1856⟩,Z2785,(R Z4182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4946,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R Z6732 u16 16),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2080,(R u109 Z3143 109)⟩,⟨⟨Z267,(R Z5164 u78 78),Z267,Z267⟩,⟨(R u94 Z1334 94),Z6965,(R u94 Z1334 94),(R u94 Z1334 94)⟩,(R u109 Z2325 109),Z3465⟩,⟨⟨Z485,Z5745,Z485,Z485⟩,⟨(R u32 (R u27 Z1579 27) 32),(R Z7302 u16 16),(R u32 (R u27 Z1579 27) 32),(R u32 (R u27 Z1579 27) 32)⟩,(R u113 Z2602 113),Z3816⟩,⟨⟨Z775,(R Z6244 u16 16),Z775,Z775⟩,⟨Z1885,Z7441,Z1885,Z1885⟩,Z2852,Z4652⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5046,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 Z1126 94),Z6780,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z2175,(R u128 Z3246 128)⟩,⟨⟨(R Z321 u23 23),(R Z5185 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1353,(R Z7054 u16 16),Z1353,Z1353⟩,(R u109 (R u107 Z2421 107) 109),Z3522⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z5823,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7325 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u124 Z2668 124),Z3868⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1973,Z7484,Z1973,Z1973⟩,(R u113 Z2934 113),Z4732⟩⟩,⟨⟨⟨Z172,(R Z5086 u78 78),Z172,Z172⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6870,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,(R u107 Z2230 107),Z3325⟩,⟨⟨Z357,Z5294,Z357,Z357⟩,⟨(R u32 Z1430 32),(R Z7178 u16 16),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u113 Z2512 113),Z3619⟩,⟨⟨Z593,Z5868,Z593,Z593⟩,⟨Z1780,(R Z7357 u16 16),Z1780,Z1780⟩,Z2734,Z4100⟩,⟨⟨Z936,Z6436,Z936,Z936⟩,⟨Z2025,Z7619,Z2025,Z2025⟩,(R u124 Z2986 124),Z4793⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4910 u78 78),Z35,Z35⟩,⟨Z1025,Z6638,Z1025,Z1025⟩,⟨Z2063,Z7764,Z2063,Z2063⟩,(R u124 Z3092 124)⟩,⟨⟨(R u65 Z225 65),(R Z5140 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1306 u91 91),(R Z6928 u16 16),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u107 Z2272 107),Z3390⟩,⟨⟨(R u65 Z434 65),Z5482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1554 94),Z7254,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u113 Z2551 113),Z3763⟩,⟨⟨(R Z665 u78 78),Z6094,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1866,Z7407,Z1866,Z1866⟩,(R Z2810 u23 23),Z4228⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4985,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1077,Z6760,Z1077,Z1077⟩,Z2088,Z3158⟩,⟨⟨Z277,(R Z5168 u78 78),Z277,Z277⟩,⟨(R u94 Z1338 94),Z6988,(R u94 Z1338 94),(R u94 Z1338 94)⟩,(R u46 (R u45 Z2330 45) 46),Z3491⟩,⟨⟨Z499,Z5790,Z499,Z499⟩,⟨(R u27 Z1591 27),(R Z7307 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2613 113),Z3825⟩,⟨⟨Z812,(R Z6268 u16 16),Z812,Z812⟩,⟨Z1889,Z7447,Z1889,Z1889⟩,(R u128 (R u88 Z2875 88) 128),Z4676⟩⟩,⟨⟨⟨Z139,(R Z5058 u78 78),Z139,Z139⟩,⟨(R u88 Z1134 88),Z6789,(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R Z2202 u110 110),(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z330,(R Z5192 u78 78),Z330,Z330⟩,⟨(R u27 Z1365 27),(R Z7061 u16 16),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R Z2483 u110 110),Z3557⟩,⟨⟨(R u107 Z547 107),Z5831,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1731,(R Z7329 u16 16),Z1731,Z1731⟩,(R u124 Z2674 124),Z3881⟩,⟨⟨Z894,Z6338,Z894,Z894⟩,⟨Z1982,Z7520,Z1982,Z1982⟩,Z2952,(R Z4753 u78 78)⟩⟩,⟨⟨⟨Z181,(R Z5093 u78 78),Z181,Z181⟩,⟨(R u87 Z1200 87),Z6891,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u107 Z2235 107),Z3337⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5306,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1460 u91 91) u96 96),(R Z7185 u16 16),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R u113 Z2517 113),Z3635⟩,⟨⟨Z603,Z5986,Z603,Z603⟩,⟨(R u43 Z1789 43),(R Z7370 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2750,(R Z4124 u78 78)⟩,⟨⟨Z991,Z6494,Z991,Z991⟩,⟨Z2046,Z7693,Z2046,Z2046⟩,Z2997,Z4871⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19439 ok19439)
