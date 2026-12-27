import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s37592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 57728185999369) (lf 9372026932528314974224) (lf 57728185999369) (lf 57728185999369)) (node (lf 14564270217) (lf 1008918478931624012) (lf 14564270217) (lf 14564270217)) (node (lf 9150666052579048063176) (lf 101164599672846) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 7449600015) (lf 113262583201856) (lf 7449600015) (lf 7449600015)) (node (lf 16174915729) (lf 9372081019704308629600) (lf 16174915729) (lf 16174915729)) (node (lf 1144046262788374758) (lf 828753601639153702) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 149534722342920) (lf 100066498166814) (lf 149534722342920) (lf 149534722342920)) (node (lf 1515577) (lf 918828887084204060) (lf 1515577) (lf 1515577)) (node (lf 14564368585) (lf 14966669354) (lf 14564368585) (lf 14564368585)) (node (lf 9372063017957968363702) (lf 9002857874867945439268) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 34636696870935) (lf 1144052856904466556) (lf 34636696870935) (lf 34636696870935)) (node (lf 1581121) (lf 864791194616987678) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 6272532573176966791180) (lf 1876131) (lf 1876131)) (node (lf 1148555360443678942) (lf 134153572876356) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 15637749897) (lf 17046683676) (lf 15637749897) (lf 15637749897)) (node (lf 12249052438445024641036) (lf 8265060184905422045248) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16040943787) (lf 855771900063236116) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 1144021517400522768) (lf 15944059559947) (lf 15944059559947)) (node (lf 131954281644176) (lf 131955086458956) (lf 131954281644176) (lf 131954281644176)) (node (lf 1744981) (lf 950350790235832332) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 1044932980823097394) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715081) (lf 107215270101056) (lf 10805715081) (lf 10805715081)) (node (lf 12685041835) (lf 927847081589604380) (lf 12685041835) (lf 12685041835)) (node (lf 2056413) (lf 12617146428) (lf 2056413) (lf 2056413)) (node (lf 1121531563521933496) (lf 127554489745446) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 8191210140627843104910) (lf 711647907975233552) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 869299194305118368) (lf 8855337962174994251806) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 882793497290637324) (lf 7315693637) (lf 7315693637)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3342691) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 105564391079976) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016824881924623227781164) (lf 9002812830075578630164) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112709673787531) (lf 14228676692) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852154917) (lf 136354475212896) (lf 7852154917) (lf 7852154917)) (node (lf 9003002017000365523092) (lf 950357387842568212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727597867093) (lf 12751994942) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 116558232961156) (lf 1135014321366990912) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548349) (lf 1080976068271767580) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 16376389748) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 6936804531906789441586) (lf 17114816747) (lf 17114816747))) (node (node (lf 1351843) (lf 9297870661063897497616) (lf 1351843) (lf 1351843)) (node (lf 125907840311429) (lf 9372080983420424912926) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047274535) (lf 8707628891700623392780) (lf 7047274535) (lf 7047274535)) (lf 3359007))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 15906349229) (lf 131952938975276) (lf 15906349229) (lf 15906349229)) (node (lf 8781650092016033906830) (lf 9371954907919625748556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298240007368015970476) (lf 129752305074196) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87420906365067) (lf 12215148572) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015777091751) (lf 954849988058529820) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023635) (lf 129757338665068) (lf 2023635) (lf 2023635)) (node (lf 1117027414004498644) (lf 6789167521225479897124) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1946378259) (lf 1135023662652096547) (lf 1946378259) (lf 1946378259)) (node (lf 1564735) (lf 1135030259721961500) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 6936714436824497684488) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 127555697705016) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 127005875298439) (lf 1144014370574942224) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 9298239969427482083368) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 129751768203276) (lf 66528037642313) (lf 66528037642313)) (lf 3457327)))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 12416524455) (lf 11274616860) (lf 12416524455) (lf 12416524455)) (node (lf 5302231115) (lf 954876382914707534) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052579047833768) (lf 103363622961166) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2885804043) (lf 3441023) (lf 2885804043) (lf 2885804043)) (node (lf 11611218065) (lf 136352327729216) (lf 11611218065) (lf 11611218065)) (node (lf 16175079569) (lf 9372081032898448162936) (lf 16175079569) (lf 16175079569)) (node (lf 1144045712696983758) (lf 1098969579281874982) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9731956877) (lf 918841536971112478) (lf 9731956877) (lf 9731956877)) (node (lf 66524816023593) (lf 1135001672419213340) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 14161428530) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 127554355527716) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 94567664025616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047702584) (lf 1116992773750194206) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 720657313635139596) (lf 1892515) (lf 1892515)) (node (lf 9408965512754617893054) (lf 130857722298476) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 105563719991326) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13758980293) (lf 9371864829330008408128) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 10738630676) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626565) (lf 11544059948) (lf 42332338626565) (lf 42332338626565)) (node (lf 12282388627) (lf 116562057658446) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 950363984375562252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1974505) (lf 855785095008075832) (lf 1974505) (lf 1974505))) (node (node (lf 1812127763) (lf 123158390030432) (lf 1812127763) (lf 1812127763)) (node (lf 16845873323) (lf 1116998268757737500) (lf 16845873323) (lf 16845873323)) (node (lf 1728715) (lf 1071979319612260414) (lf 1728715) (lf 1728715)) (node (lf 1121530463204868280) (lf 101166478721066) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 123705863954577) (lf 864770297587531792) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630403) (lf 8265096195010743402526) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 10738565132) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 11611234469) (lf 123156577386536) (lf 11611234469) (lf 11611234469)) (node (lf 12322920488879339946054) (lf 9372081002112122585152) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104127639725) (lf 8707691946493453205524) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852236857) (lf 138554572243056) (lf 7852236857) (lf 7852236857)) (node (lf 974931) (lf 1044951121959649300) (lf 974931) (lf 974931)) (node (lf 8389566565) (lf 13154648132) (lf 8389566565) (lf 8389566565))) (node (node (lf 14228299908) (lf 918844288233209928) (lf 14228299908) (lf 14228299908)) (node (lf 35738221912093) (lf 954876376337989660) (lf 35738221912093) (lf 35738221912093)) (node (lf 8389369885) (lf 720657313366704136) (lf 8389369885) (lf 8389369885)) (node (lf 2072701) (lf 103366038880306) (lf 2072701) (lf 2072701))) (node (node (lf 1351717) (lf 7379454313390888255504) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144014372185554984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 8707691942095406694412) (lf 15638257863) (lf 15638257863)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 12886392896) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214353) (lf 9298113889528636407886) (lf 13893214353) (lf 13893214353)) (node (lf 69826572574799) (lf 765702107344224292) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955783) (lf 112155286593564) (lf 113810124955783) (lf 113810124955783)) (node (lf 135802102669479) (lf 1134993975837704220) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 1728672) (lf 2023623) (lf 2023623)) (node (lf 8523817079) (lf 6789203550022498926628) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302683) (lf 1144030866671910996) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 1144046255204073500) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 93467615510536) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703804) (lf 104466221613116) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8486322021408760414342) (lf 8855301925681393827856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101460469257547055112) (lf 8265060173910305767468) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 108807751488355205487820872) (lf 738678309348737038) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3408193)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 12416524453) (lf 13422362652) (lf 12416524453) (lf 12416524453)) (node (lf 15772278987) (lf 1117009268035223636) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 130851414065166) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 16174653585) (lf 116561655005256) (lf 16174653585) (lf 16174653585)) (node (lf 1080987069697327248) (lf 1004403881100640264) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 1657386792662171752) (lf 846770199171924010) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10805715087) (lf 1134996726899245086) (lf 10805715087) (lf 10805715087)) (node (lf 136902151184553) (lf 113261912113180) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007699) (lf 1044957721445335096) (lf 1007699) (lf 1007699)) (node (lf 13872496542763149099064) (lf 134151425392676) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 88521357582479) (lf 112159850332176) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575613) (lf 7600923336363444011038) (lf 12953575613) (lf 12953575613)) (node (lf 1990851) (lf 8559955859918876213260) (lf 1990851) (lf 1990851)) (lf 3326211))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 1053936882281627786) (lf 116558836432926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886871693) (lf 8265096213702441074752) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 8560027921910960783380) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42334217805837) (lf 1597622) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094107699) (lf 138552290541646) (lf 4094107699) (lf 4094107699)) (node (lf 134705007206597) (lf 1071979316256817164) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880243) (lf 12349341752) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013723795) (lf 139651064447102) (lf 12013723795) (lf 12013723795)) (node (lf 12013887643) (lf 954873077803057180) (lf 12013887643) (lf 12013887643)) (node (lf 2056347) (lf 1062977069569114216) (lf 2056347) (lf 2056347)) (node (lf 8389615723) (lf 104465013653546) (lf 8389615723) (lf 8389615723))) (node (node (lf 123156108132496) (lf 1080943082922541072) (lf 123156108132496) (lf 123156108132496)) (node (lf 97926681079912863791333380) (lf 9371900839435329765406) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 6936714439023520940044) (lf 16443613413) (lf 16443613413)) (lf 3522833))) (node (node (node (lf 2617319431) (lf 3309933) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059301) (lf 139649252048936) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644899552838074382) (lf 9298113886230101524552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 8707709960891962720276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401540) (lf 16912449603) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4093943829) (lf 139654889193596) (lf 4093943829) (lf 4093943829)) (node (lf 581655) (lf 14966489108) (lf 581655) (lf 581655)) (node (lf 139104664576213) (lf 15570567272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671546515) (lf 954875284275494988) (lf 10671546515) (lf 10671546515)) (node (lf 8389107757) (lf 1135020364117164060) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 765699906710355976) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347548) (lf 8560136028093227171896) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1026915284316102818) (lf 9297915697060171284496) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 9150449844055423057960) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 8707709956493916209164) (lf 16040911015) (lf 16040911015)) (lf 3326245))) (node (node (node (lf 9740205152083120300038) (lf 3187075) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 2886000655) (lf 14228570196) (lf 2886000655) (lf 2886000655)) (node (lf 16175079631) (lf 9372081009808703979598) (lf 16175079631) (lf 16175079631)) (node (lf 8523735119) (lf 855774099891798052) (lf 8523735119) (lf 8523735119))) (node (node (lf 927828394321764490) (lf 116561319460892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105015642742935) (lf 900812289282998300) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 950362886474530852) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 6936804524210208047140) (lf 17114800375) (lf 17114800375))) (node (node (lf 33537050976269) (lf 1135030259721961539) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115691372703) (lf 7084306415907579953182) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 8560136001704948105224) (lf 15101304993) (lf 15101304993)) (node (lf 1139544861982818492) (lf 129754989428796) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 22542605918217) (lf 8265060158517142978576) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 9372062976718496792620) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803303) (lf 1044923084010487822) (lf 136905372803303) (lf 136905372803303)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 15033171996) (lf 128105521160357) (lf 128105521160357)) (node (lf 42336231399437) (lf 1135030263614505056) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 765699907515662356) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 11476885643) (lf 11476885643)) (node (lf 16174817425) (lf 138551887888456) (lf 16174817425) (lf 16174817425)) (node (lf 1745107) (lf 14966390792) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 1098971778305130538) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805715085) (lf 918841537910636588) (lf 10805715085) (lf 10805715085)) (node (lf 136351858475176) (lf 138550679928860) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608356753915930) (lf 950367286131720252) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905641238713) (lf 101166210285606) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 105014032031887) (lf 131951059927056) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953559225) (lf 9150449838557864919070) (lf 12953559225) (lf 12953559225)) (node (lf 7315726437) (lf 765699906978791436) (lf 7315726437) (lf 7315726437)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3539297) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 138549069316126) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906611405) (lf 9150593972437638709312) (lf 15906611405) (lf 15906611405)) (node (lf 110016824881924623630630988) (lf 91269397528596) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000834017453136398098442) (lf 13691805772) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4094058533) (lf 136353669906516) (lf 4094058533) (lf 4094058533)) (node (lf 9003002018649834406084) (lf 14161133582) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867123) (lf 1062952876890751036) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5704425491) (lf 954870336271843392) (lf 5704425491) (lf 5704425491)) (node (lf 1126004373065187482) (lf 1135017065582231580) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6510321741) (lf 15839420524) (lf 6510321741) (lf 6510321741)) (node (lf 16980599027) (lf 9003074050948594499626) (lf 16980599027) (lf 16980599027))) (node (node (lf 123158188531856) (lf 6198817656675055681552) (lf 123158188531856) (lf 123158188531856)) (node (lf 125908377215173) (lf 9150666011339979096094) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 6936723446222775697420) (lf 16443547813) (lf 16443547813)) (lf 3440925))) (node (node (node (lf 11208302727) (lf 3408241) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 112161729380396) (lf 12684992677) (lf 12684992677)) (node (lf 13893165199) (lf 9150539935839179931724) (lf 13893165199) (lf 13893165199)) (node (lf 139104127393965) (lf 104463537258516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 43432789811215) (lf 17046683715) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015777091763) (lf 864777994168942620) (lf 105015777091763) (lf 105015777091763)) (node (lf 1827033) (lf 116011094507580) (lf 1827033) (lf 1827033)) (node (lf 139104664461525) (lf 16375873652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282159239) (lf 1135019269370642508) (lf 12282159239) (lf 12282159239)) (node (lf 16980123837) (lf 1135023662652096540) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 1062937482117349384) (lf 778319) (lf 778319)) (node (lf 14020088509751603462204) (lf 9002866893062316474424) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368103) (lf 1008906381753581584) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 9371846801737359360040) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 107761535320076) (lf 1908841) (lf 1908841)) (lf 3244331))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449436175) (lf 16912924796) (lf 7449436175) (lf 7449436175)) (node (lf 16174915785) (lf 9298239993616737894484) (lf 16174915785) (lf 16174915785)) (node (lf 140203907735759) (lf 1098968479770247204) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9346855575561) (lf 131954482479132) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651925142) (lf 1080956277062172700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 14161313828) (lf 6510288969) (lf 6510288969)) (node (lf 16577880247) (lf 101166076067876) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020038606860) (lf 1135039060579942512) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114325175) (lf 9297915704756752678942) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 130851011411976) (lf 1892581) (lf 1892581)) (node (lf 14093884496544365527102) (lf 127556503011396) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 9150539902853831098384) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638012101) (lf 1080969475899916352) (lf 15638012101) (lf 15638012101)) (node (lf 136904835899561) (lf 90169483231246) (lf 136904835899561) (lf 136904835899561)) (lf 3227973))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 90117) (lf 90117)) (node (lf 11342766245) (lf 9298275985030361579536) (lf 11342766245) (lf 11342766245)) (node (lf 15638012041) (lf 1080976072969683020) (lf 15638012041) (lf 15638012041)) (node (lf 9150666052579048063144) (lf 7231970431693979353102) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1006739467) (lf 3359103) (lf 1006739467) (lf 1006739467)) (node (lf 1360147563424301070) (lf 116561118134336) (lf 1360147563424301070) (lf 1360147563424301070)) (node (lf 16175079625) (lf 9298276037806919712880) (lf 16175079625) (lf 16175079625)) (node (lf 1080995317913796814) (lf 846768000148668454) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 149534722326536) (lf 107214598815774) (lf 149534722326536) (lf 149534722326536)) (node (lf 4362543145) (lf 927836086473162780) (lf 4362543145) (lf 4362543145)) (node (lf 16711885013) (lf 950362887414054962) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 103365099356196) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 9663905808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 35738356260921) (lf 918834390145531934) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 6936615359831718608908) (lf 1925351) (lf 1925351)) (node (lf 1148555360443547838) (lf 129757942218856) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160329) (lf 92369580261406) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249124504285601153036) (lf 8855355995265201438784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16846250155) (lf 1044923084413141012) (lf 16846250155) (lf 16846250155))) (node (node (lf 42332338626571) (lf 1335324) (lf 42332338626571) (lf 42332338626571)) (node (lf 131954281611408) (lf 136353133035596) (lf 131954281611408) (lf 131954281611408)) (node (lf 64327135043605) (lf 950357387305697292) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974511) (lf 1098976176351641650) (lf 1974511) (lf 1974511))) (node (node (lf 1187977) (lf 109964250497096) (lf 1187977) (lf 1187977)) (node (lf 12685041819) (lf 954868679756480540) (lf 12685041819) (lf 12685041819)) (node (lf 1810587) (lf 14161510460) (lf 1810587) (lf 1810587)) (node (lf 1121531563521802424) (lf 129753513033766) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8191210140627843072142) (lf 756683904920027152) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 9150485867354883948574) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1044923083876270092) (lf 7315693605) (lf 7315693605)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3178857) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 109962437656616) (lf 59927477723173) (lf 59927477723173)) (node (lf 130306960629901) (lf 9372026958916594040896) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 97866467393556) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112709673787525) (lf 15033172003) (lf 112709673787525) (lf 112709673787525)) (node (lf 7852154901) (lf 138553498501216) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 950360686377500692) (lf 729159) (lf 729159)) (node (lf 8389599349) (lf 1062957274937262148) (lf 8389599349) (lf 8389599349))) (node (node (lf 14228299922) (lf 1144019869408149568) (lf 14228299922) (lf 14228299922)) (node (lf 4362575917) (lf 1117004865827602460) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 720652915320127496) (lf 6241820701) (lf 6241820701)) (node (lf 2089211) (lf 9002839868166017318962) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 9371657637358869921808) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 918834390816620584) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449927719) (lf 93467883945996) (lf 7449927719) (lf 7449927719)) (lf 3408159))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 15906218125) (lf 136350985551916) (lf 15906218125) (lf 15906218125)) (node (lf 13893214409) (lf 9150666036628746534988) (lf 13893214409) (lf 13893214409)) (node (lf 9298226494919463764140) (lf 130851816718356) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 87420906365063) (lf 13087719452) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015777091735) (lf 1008893184392282140) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728663) (lf 130856850292846) (lf 1728663) (lf 1728663)) (node (lf 1135041812513980628) (lf 6936741473815424745508) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10404098780955983101962) (lf 1135023662652096579) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362592287) (lf 1144037459110920220) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 90169080578056) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 129754720993336) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 819747502366670982) (lf 7527136352371890192400) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259986953) (lf 9372080988917983051816) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 130851279847436) (lf 66528037642281) (lf 66528037642281)) (lf 3522863)))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1204357) (lf 1204357)) (node (lf 11342766217) (lf 11543085084) (lf 11342766217) (lf 11342766217)) (node (lf 13893214411) (lf 1135020368009855054) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 104463134605326) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 9597722763) (lf 3473791) (lf 9597722763) (lf 9597722763)) (node (lf 16174653609) (lf 138551351017536) (lf 16174653609) (lf 16174653609)) (node (lf 1080987069697327304) (lf 950340894362599432) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 1974385) (lf 11141382182) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 954870333990141982) (lf 9731956877) (lf 9731956877)) (node (lf 106115288719529) (lf 1144008871808172060) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 14966734898) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 9003074047650059616292) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 12214992912) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 175926223028284) (lf 1135007172259708958) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990891) (lf 6124985642184786214924) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 134156257230956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 11611234443) (lf 109961766567966) (lf 11611234443) (lf 11611234443)) (node (lf 15906480331) (lf 8265069192104676802624) (lf 15906480331) (lf 15906480331)) (node (lf 68727060930667) (lf 6567779561946705330196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 24740957921293) (lf 13087637548) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308953267) (lf 123159127523406) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 1004407179904008204) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1044936279357980728) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 131954483052656) (lf 10134659219) (lf 10134659219)) (node (lf 12819259563) (lf 1135012667535654940) (lf 12819259563) (lf 12819259563)) (node (lf 2056403) (lf 1062965523690389572) (lf 2056403) (lf 2056403)) (node (lf 2056315) (lf 8707709972986590625834) (lf 2056315) (lf 2056315))) (node (node (lf 123708011454623) (lf 918813493921284112) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 8855392005370522796062) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 6125057699778824273932) (lf 16443580645) (lf 16443580645)) (lf 3408145))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992683) (lf 131952670539816) (lf 12684992683) (lf 12684992683)) (node (lf 12322848423038629232654) (lf 8855355999663247949896) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091621) (lf 9002839851673342902292) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7527046280383705464964) (lf 16107724912) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825508373) (lf 139654083887216) (lf 3825508373) (lf 3825508373)) (node (lf 679959) (lf 1062965520469164052) (lf 679959) (lf 679959)) (node (lf 8389566549) (lf 1062977066146562152) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1008916280780783688) (lf 1237015) (lf 1237015)) (node (lf 68723839311917) (lf 1008919572671741980) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 68727732084797) (lf 104465550524466) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3020234789) (lf 7527028265980833103888) (lf 3020234789) (lf 3020234789)) (node (lf 8412670170696942895236) (lf 7527136365566029725736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 101164465455116) (lf 15638257831) (lf 15638257831)) (lf 3178789))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884109) (lf 13423263816) (lf 130304812884109) (lf 130304812884109)) (node (lf 15101190345) (lf 9150666037728258162766) (lf 15101190345) (lf 15101190345)) (node (lf 8523751535) (lf 801730904363253796) (lf 8523751535) (lf 8523751535))) (node (node (lf 711647915559436422) (lf 112163272884252) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 105015642841255) (lf 1144001175226662940) (lf 105015642841255) (lf 105015642841255)) (node (lf 1630359) (lf 1826976) (lf 1630359) (lf 1630359)) (node (lf 8523800691) (lf 6936777502612443775012) (lf 8523800691) (lf 8523800691))) (node (node (lf 1269907) (lf 1080987068958376032) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 1135043453861691420) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 97865662087176) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054572732) (lf 107764756545596) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1035927981061849222) (lf 9298023783451228373008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12101532535098123517960) (lf 8855392013067104190508) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 108807751488355205487820840) (lf 747685508603494414) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3440961)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 11342749833) (lf 13690830876) (lf 11342749833) (lf 11342749833)) (node (lf 13893197963) (lf 1135023666544738388) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 134149948997646) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 107212047613968) (lf 10403045515) (lf 10403045515)) (node (lf 12953395345) (lf 123158724870216) (lf 12953395345) (lf 12953395345)) (node (lf 1080987069697294480) (lf 1044957718224109576) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 202317723713644) (lf 882798996190953514) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 10805715087) (lf 1135014319085289502) (lf 10805715087) (lf 10805715087)) (node (lf 105565532897448) (lf 123157516910620) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007691) (lf 1098994319904112696) (lf 1007691) (lf 1007691)) (node (lf 136905775554793) (lf 93469628776486) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 105014166282391) (lf 113259361976336) (lf 105014166282391) (lf 105014166282391)) (node (lf 12953575609) (lf 7822284265248361283614) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 81373255860236) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 3473761) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 123155906297886) (lf 1417261) (lf 1417261)) (node (lf 14832738501) (lf 9150539929242110165056) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930605) (lf 9002749779680795328532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 80999653353768227677749252) (lf 12886237248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3825623077) (lf 139651802185806) (lf 3825623077) (lf 3825623077)) (node (lf 121510330671253) (lf 1098994316951322636) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846315699) (lf 855787294031331388) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 900827140743299136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845791403) (lf 1008916274136809500) (lf 16845791403) (lf 16845791403)) (node (lf 9224371956932425629850) (lf 15570985064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523833459) (lf 107763548586026) (lf 8523833459) (lf 8523833459))) (node (node (lf 123158188531870) (lf 1116971880478375952) (lf 123158188531870) (lf 123158188531870)) (node (lf 97926681115941660810297348) (lf 8855446048566051340318) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 8560027917512914272268) (lf 15906676933) (lf 15906676933)) (lf 3293467))) (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 12215222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 9150666034429723279432) (lf 16040714443) (lf 16040714443)) (node (lf 132507057627309) (lf 8781496937186935144468) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 7852236837) (lf 756691601501437980) (lf 7852236837) (lf 7852236837)) (node (lf 974871) (lf 122606553661476) (lf 974871) (lf 974871)) (node (lf 139104933028069) (lf 1099008062188847212) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159251) (lf 1008918479804039244) (lf 12282159251) (lf 12282159251)) (node (lf 8389107741) (lf 1144027563506122780) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 828750301493657608) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675347516) (lf 8707709980683172020280) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412490009117514285188) (lf 9371702673355143708688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893181639) (lf 9371810772940340330536) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 9002857861673805905932) (lf 16577781927) (lf 16577781927)) (lf 3162407))) (node (node (node (lf 9740205152083120300036) (lf 3219847) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 7449436199) (lf 15033876576) (lf 7449436199) (lf 7449436199)) (node (lf 15101190289) (lf 8855446078252865290324) (lf 15101190289) (lf 15101190289)) (node (lf 110621361578709332567834702) (lf 882795697656070180) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 927828394321764486) (lf 123151745048604) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 135802505322663) (lf 918826688060915740) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 1044957720103157796) (lf 6510288981) (lf 6510288981)) (node (lf 16712130791) (lf 7010591500505180471332) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478020865789331144716) (lf 1135030264486920288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 140200686117047) (lf 7379454321087469649950) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101272225) (lf 103363220307976) (lf 15101272225) (lf 15101272225)) (node (lf 2089087) (lf 130854501072956) (lf 2089087) (lf 2089087))) (node (node (lf 57727112241189) (lf 9150503874056812068880) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 918839889314283584) (lf 13490512009) (lf 13490512009)) (node (lf 136904835915977) (lf 1071944681774759950) (lf 136904835915977) (lf 136904835915977)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 16107044892) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710733) (lf 1144037462869262432) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 801728704534691860) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13624500363) (lf 13624500363)) (node (lf 105564660367504) (lf 139651399532616) (lf 105564660367504) (lf 105564660367504)) (node (lf 1728707) (lf 950340894631034892) (lf 1728707) (lf 1728707)) (node (lf 16175194349) (lf 11409817642) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805715085) (lf 1008913530458210348) (lf 10805715085) (lf 10805715085)) (node (lf 136352328261800) (lf 139650191573020) (lf 136352328261800) (lf 136352328261800)) (node (lf 1827037) (lf 1062965523153518652) (lf 1827037) (lf 1827037)) (node (lf 136905641107641) (lf 8560136018197622521894) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 105014031999119) (lf 136349106503696) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115557171361) (lf 9298023791147809767454) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258181) (lf 828750301762093068) (lf 7047258181) (lf 7047258181)) (lf 3293449))) (node (node (node (lf 11074084997) (lf 3162467) (lf 11074084997) (lf 11074084997)) (node (lf 33538124898317) (lf 139648580960286) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832738445) (lf 9298167925027583557696) (lf 14832738445) (lf 14832738445)) (node (lf 110016824881924623630630956) (lf 93468420816916) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 81000834017453136196747268) (lf 13826023502) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4094058517) (lf 138552693194836) (lf 4094058517) (lf 4094058517)) (node (lf 8117540287063797563540) (lf 116009215361044) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8121131123) (lf 1071960076145508412) (lf 8121131123) (lf 8121131123))) (node (node (lf 1946329093) (lf 1008913531800387648) (lf 1946329093) (lf 1946329093)) (node (lf 1126004373065121946) (lf 927853678659469340) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389402717) (lf 15839518828) (lf 8389402717) (lf 8389402717)) (node (lf 16980599019) (lf 129753781469226) (lf 16980599019) (lf 16980599019))) (node (node (lf 303139) (lf 819742003263946768) (lf 303139) (lf 303139)) (node (lf 117111478853765) (lf 9372026940224896368670) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 91268860657676) (lf 15369543845) (lf 15369543845)) (lf 3473693))) (node (node (node (lf 13355786375) (lf 3441009) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 113261241024556) (lf 11611185293) (lf 11611185293)) (node (lf 16040714383) (lf 8855446073854818779212) (lf 16040714383) (lf 16040714383)) (node (lf 9298240007368016167116) (lf 107762072190996) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301739535) (lf 17047249022) (lf 5301739535) (lf 5301739535)) (node (lf 101717107957927) (lf 900806791724777500) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023641) (lf 122608164274236) (lf 2023641) (lf 2023641)) (node (lf 9298276040563618513108) (lf 6936723459416915230756) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 819742003734659206) (lf 1144026468625399884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 16980091053) (lf 1144030862041055260) (lf 16980091053) (lf 16980091053)) (node (lf 1040479) (lf 1071944681372106760) (lf 1040479) (lf 1040479)) (node (lf 139105067245805) (lf 104465953177656) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10847144904496058220550) (lf 1080963975791640592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 8855355982071061905448) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642343) (lf 8707908114877520871436) (lf 66528037642343) (lf 66528037642343)) (lf 3309867))) (node (node (node (lf 900812293645844612) (lf 3441021) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4228177935) (lf 17047142526) (lf 4228177935) (lf 4228177935)) (node (lf 13758963857) (lf 9372081013107238862932) (lf 13758963857) (lf 13758963857)) (node (lf 140203773485263) (lf 11007164452) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1224988445433233416) (lf 136352529055772) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076626847213796245654) (lf 1116985074618007580) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967257) (lf 14966620196) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 7010609514903689986084) (lf 17114783975) (lf 17114783975))) (node (node (lf 85837127663780156267462668) (lf 1144046259834699888) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17114325151) (lf 819749700784979998) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 134149546344456) (lf 1925349) (lf 1925349)) (node (lf 14093884494345342271550) (lf 8781713136357328388164) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 31338833158153) (lf 9298167898639304491024) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490495625) (lf 1116998272918945856) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803273) (lf 6936723447322287325198) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335525) (lf 9372062961325334003728) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262138234951729288) (lf 1117004869988712524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 8855486620552901755048) (lf 8560136005003482988558) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812045835) (lf 3383707) (lf 1812045835) (lf 1812045835)) (node (lf 1360147564766511118) (lf 123158187999296) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 15101141137) (lf 9372063014101892137072) (lf 15101141137) (lf 15101141137)) (node (lf 1144046262788374734) (lf 1044926383753330726) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 79724190736521) (lf 878307491057238046) (lf 79724190736521) (lf 79724190736521)) (node (lf 8120705081) (lf 1008900880973791260) (lf 8120705081) (lf 8120705081)) (node (lf 15101272265) (lf 950367285460631602) (lf 15101272265) (lf 15101272265)) (node (lf 66528306077753) (lf 104464611000356) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 954863187164561438) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990887) (lf 8781289767206029213708) (lf 1990887) (lf 1990887)) (node (lf 1148555359906676926) (lf 130857453863016) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (node (lf 8560118005452542083208) (lf 94568603549726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939107644646129676) (lf 9150503900445091135552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 1062937482922655764) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932939) (lf 1597468) (lf 42333143932939) (lf 42333143932939)) (node (lf 1080969475229286544) (lf 138552156323916) (lf 1080969475229286544) (lf 1080969475229286544)) (node (lf 102762974726248130400632900) (lf 950360685840629772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175177961) (lf 11946688562) (lf 16175177961) (lf 16175177961))) (node (node (lf 1319057) (lf 112163273752652) (lf 1319057) (lf 1319057)) (node (lf 16845873331) (lf 1008911876090232860) (lf 16845873331) (lf 16845873331)) (node (lf 2056415) (lf 12617244732) (lf 2056415) (lf 2056415)) (node (lf 9187586568371679461560) (lf 97867943788586) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 8191210140077751713934) (lf 774698303697944592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 9371864810638310735902) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1062937482385784844) (lf 7852564549) (lf 7852564549)) (lf 3293453))) (node (node (node (lf 11074183301) (lf 3211625) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 112161460944936) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 9298276011418640646208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873101) (lf 6936804515414115024916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112711552868493) (lf 15033720928) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094107685) (lf 139653010145376) (lf 4094107685) (lf 4094107685)) (node (lf 974937) (lf 950362885400789012) (lf 974937) (lf 974937)) (node (lf 8121131109) (lf 1071964474192019524) (lf 8121131109) (lf 8121131109))) (node (node (lf 116558232961156) (lf 1144021520621748288) (lf 116558232961156) (lf 116558232961156)) (node (lf 4362575901) (lf 1135019264605519900) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 76974940848136) (lf 8389369933) (lf 8389369933)) (node (lf 2056435) (lf 101167015591986) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 819747500822167568) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 954863187835650088) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 8560090967907697573900) (lf 16040927463) (lf 16040927463)) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 103915460010125) (lf 138550008840236) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101190349) (lf 9298276018015710412876) (lf 15101190349) (lf 15101190349)) (node (lf 9298240007367613317292) (lf 134150351650836) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113810124972175) (lf 107215269134364) (lf 113810124972175) (lf 113810124972175)) (node (lf 135802505339063) (lf 1080950779503951900) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827015) (lf 134154579869812) (lf 1827015) (lf 1827015)) (node (lf 1135043461982748884) (lf 8707628904894762926116) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10671579283) (lf 1135023667417153620) (lf 10671579283) (lf 10671579283)) (node (lf 8523358271) (lf 1117024657037197340) (lf 8523358271) (lf 8523358271)) (node (lf 1826975) (lf 6936723444023752441864) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 130854232637496) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1035927981128999074) (lf 7600923328666862616592) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729259970569) (lf 1116992774689718316) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 134149814779916) (lf 62129453998121) (lf 62129453998121)) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 15637749927) (lf 1490972) (lf 15637749927) (lf 15637749927)) (node (lf 15772262603) (lf 1008922876978135124) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 127552879132686) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 12953428113) (lf 139650862661696) (lf 12953428113) (lf 12953428113)) (node (lf 1008919579920498832) (lf 1004392885984198664) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 62129856946281) (lf 801734202898137130) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9731956873) (lf 1008913529518686238) (lf 9731956873) (lf 9731956873)) (node (lf 136902151184567) (lf 105565330604060) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007709) (lf 950367285863284792) (lf 1007709) (lf 1007709)) (node (lf 113643491687329514818043960) (lf 129753378816036) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 88521357615247) (lf 105562780467216) (lf 88521357615247) (lf 88521357615247)) (node (lf 175926223028280) (lf 1144014371514466334) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925315) (lf 6936642381429482881036) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 134156391448686) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 15772000427) (lf 112160789856286) (lf 15772000427) (lf 15772000427)) (node (lf 13758980237) (lf 8855365002464456196160) (lf 13758980237) (lf 13758980237)) (node (lf 68726792478765) (lf 6789140490831622602772) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 42333143965709) (lf 1490979) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308920467) (lf 131955220676686) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 950367282910494732) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846332147) (lf 1062950677867495480) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 138550680248444) (lf 10403094675) (lf 10403094675)) (node (lf 12819194011) (lf 1144019866924613660) (lf 12819194011) (lf 12819194011)) (node (lf 1728667) (lf 14161576004) (lf 1728667) (lf 1728667)) (node (lf 8523849851) (lf 8781496949281563050026) (lf 8523849851) (lf 8523849851))) (node (node (lf 123708011454609) (lf 927820693310242832) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 9150539910550412492830) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 6272631652368769122316) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 1105927) (lf 3195245) (lf 1105927) (lf 1105927)) (node (lf 11611234445) (lf 136350717116456) (lf 11611234445) (lf 11611234445)) (node (lf 12322920488879339945998) (lf 9150503904843137646664) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823949) (lf 101165002326036) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 918828891648401546) (lf 16644595832) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 7852204069) (lf 138555109113976) (lf 7852204069) (lf 7852204069)) (node (lf 778263) (lf 1098994317488193556) (lf 778263) (lf 778263)) (node (lf 139104933028083) (lf 1071984265401319528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080563219) (lf 1117002671837872200) (lf 2080563219) (lf 2080563219)) (node (lf 68723839311901) (lf 1080977167783411740) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305037) (lf 738678308946083848) (lf 15101305037) (lf 15101305037)) (node (lf 68727329366077) (lf 129754318340146) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88255274378863047984037892) (lf 8855193839290336739344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 8265006128515753967656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 7231970430594467725324) (lf 16577847527) (lf 16577847527)) (lf 3227941))) (node (node (node (lf 79791760605864921497911300) (lf 3449251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707709974640019669132) (lf 13691699276) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16174932169) (lf 9298239990318203011150) (lf 16174932169) (lf 16174932169)) (node (lf 7584211023) (lf 828752502127525924) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600770206283894702214) (lf 113260637044764) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015642841239) (lf 100066832744476) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023575) (lf 950357388916310052) (lf 2023575) (lf 2023575)) (node (lf 8523800679) (lf 9002812838871671652388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269899) (lf 1117015865977405536) (lf 1269899) (lf 1269899)) (node (lf 12953575583) (lf 1144050653250650140) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818524) (lf 6936804508817045258248) (lf 193520556818524) (lf 193520556818524)) (node (lf 1139548160517701820) (lf 8707908141265799938108) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1384489) (lf 9371810759746200797200) (lf 1384489) (lf 1384489)) (node (lf 13490512069) (lf 8855446056262632734764) (lf 13490512069) (lf 13490512069)) (node (lf 108807456308923179341512744) (lf 828750301896310798) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3473729)))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 13825064988) (lf 15637749925) (lf 15637749925)) (node (lf 8634004080183119200394) (lf 1080987068085960800) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 738678309751390228) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 100066498052112) (lf 11476787339) (lf 11476787339)) (node (lf 16174817449) (lf 131954818023496) (lf 16174817449) (lf 16174817449)) (node (lf 1080987069563076752) (lf 1062965519663857672) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 202317723713640) (lf 1044928582776586282) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 1187983) (lf 1144021518340046878) (lf 1187983) (lf 1187983)) (node (lf 1116998273120780456) (lf 131953610063900) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 614427) (lf 14161477688) (lf 614427) (lf 614427)) (node (lf 136905775554745) (lf 8560090982201348735014) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 105014166282383) (lf 116557896908816) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115691389089) (lf 8265006123018195828766) (lf 106115691389089) (lf 106115691389089)) (node (lf 8929278100447367282850) (lf 738678309214519308) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3490145) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 131951999451166) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906480325) (lf 9298113881832055013440) (lf 15906480325) (lf 15906480325)) (node (lf 62129722466349) (lf 90169885884436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 81000833945388945089052676) (lf 13087801408) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3825623061) (lf 123159530176596) (lf 3825623061) (lf 3825623061)) (node (lf 134705007206549) (lf 14161117196) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 882808891795603516) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 918841539252813888) (lf 1220629) (lf 1220629)) (node (lf 855787295240175770) (lf 1080973869248479260) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 15571083368) (lf 1810525) (lf 1810525)) (node (lf 8523833451) (lf 8707908131370195288106) (lf 8523833451) (lf 8523833451))) (node (node (lf 1008911880453079184) (lf 1134986279256293392) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681115943859833552900) (lf 9298167906335885885470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676901) (lf 8707601870102859120652) (lf 15906676901) (lf 15906676901)) (lf 3375389))) (node (node (node (lf 9597689991) (lf 3162479) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 105564659515436) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197967) (lf 9298239987019668127816) (lf 13893197967) (lf 13893197967)) (node (lf 139104127590605) (lf 9002857866071852417044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43431850270727) (lf 17046683683) (lf 43431850270727) (lf 43431850270727)) (node (lf 7852236821) (lf 774706000279355420) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038938879508502) (lf 122607493185586) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104933028053) (lf 15839002732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10671546503) (lf 1080976073842098252) (lf 10671546503) (lf 10671546503)) (node (lf 68723570745373) (lf 1008922871206674460) (lf 68723570745373) (lf 68723570745373)) (node (lf 16980353229) (lf 846764700003172360) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675216444) (lf 9002857885863061717048) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1026913085091496068) (lf 8855211853688846254096) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503794375) (lf 7527172394363048755240) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 103363488743436) (lf 15503777959) (lf 15503777959)) (lf 3227943))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4228210703) (lf 16107618416) (lf 4228210703) (lf 4228210703)) (node (lf 16174932113) (lf 9298167936022699835476) (lf 16174932113) (lf 16174932113)) (node (lf 140203907735787) (lf 1044925284241702948) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 927828394254614662) (lf 123151745310748) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7010591510958326464662) (lf 927833887449874460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 1062965521542905892) (lf 5973385289) (lf 5973385289)) (node (lf 16712130743) (lf 8707691955289546227748) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200686117023) (lf 8855193846986918133790) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976714764448) (lf 127552476479496) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544902529118) (lf 134153036005436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 31338833174537) (lf 9371864802941729341456) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595147913) (lf 927847088569040960) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835915945) (lf 10738581518) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 12416524425) (lf 16643981340) (lf 12416524425) (lf 12416524425)) (node (lf 59928551661581) (lf 1144050657008795768) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 828750302298963988) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131954281644200) (lf 116561923440716) (lf 131954281644200) (lf 131954281644200)) (node (lf 1990867) (lf 116009215295500) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 828760198708920370) (lf 16175194349) (lf 16175194349))) (node (node (lf 1187981) (lf 1080971124496269356) (lf 1187981) (lf 1187981)) (node (lf 12819341491) (lf 900825483422728220) (lf 12819341491) (lf 12819341491)) (node (lf 1810643) (lf 1071979319478042684) (lf 1810643) (lf 1810643)) (node (lf 136904835801273) (lf 8781496947082539794470) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8191075032088930599054) (lf 138548129792016) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953559201) (lf 9371810767442782191646) (lf 12953559201) (lf 12953559201)) (node (lf 7047258149) (lf 846764700271607820) (lf 7047258149) (lf 7047258149)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3228003) (lf 13221568645) (lf 13221568645)) (node (lf 59927477723179) (lf 94569274638376) (lf 59927477723179) (lf 59927477723179)) (node (lf 15906480269) (lf 9371954901322555981888) (lf 15906480269) (lf 15906480269)) (node (lf 110016382146554406048989228) (lf 6789203541226405904404) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 81000834017453136398098436) (lf 14227767331) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 7852236851) (lf 139652204838996) (lf 7852236851) (lf 7852236851)) (node (lf 9003002018649834406036) (lf 122606285127700) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566579) (lf 1098981673909780540) (lf 8389566579) (lf 8389566579))) (node (node (lf 5704491029) (lf 1080971125838446656) (lf 5704491029) (lf 5704491029)) (node (lf 1126003272882405530) (lf 954875276826345500) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321693) (lf 15973638254) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 130853293113386) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 125908377247941) (lf 9298275992726942973982) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 6789167508031340363788) (lf 1892455) (lf 1892455)) (lf 3490077))) (node (node (node (lf 10134610055) (lf 3457393) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 116559775957036) (lf 15906218149) (lf 15906218149)) (node (lf 113813078204559) (lf 9150593979034708475980) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298240007368016167084) (lf 127553281785876) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 43432789794827) (lf 107212987154460) (lf 43432789794827) (lf 43432789794827)) (node (lf 101717107957911) (lf 918821190502694940) (lf 101717107957911) (lf 101717107957911)) (node (lf 1777815) (lf 116011631378500) (lf 1777815) (lf 1777815)) (node (lf 1135043461982863588) (lf 8560036937906308562980) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1269787) (lf 1008922877850550356) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 1080987063388209180) (lf 139101174472877) (lf 139101174472877)) (node (lf 778271) (lf 1098966279136378888) (lf 778271) (lf 778271)) (node (lf 139105067180221) (lf 107764488110136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 100616656707719) (lf 1116992772810670096) (lf 100616656707719) (lf 100616656707719)) (node (lf 15503777927) (lf 8855446054063609479208) (lf 15503777927) (lf 15503777927)) (node (lf 62129454243881) (lf 127552744914956) (lf 62129454243881) (lf 62129454243881)) (lf 3326251))) (node (node (node (lf 900812294115631238) (lf 3473789) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 7449600039) (lf 109964048269376) (lf 7449600039) (lf 7449600039)) (node (lf 16175079629) (lf 9298240000213807661152) (lf 16175079629) (lf 16175079629)) (node (lf 140203773452495) (lf 765703206855852070) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1224988445433233416) (lf 138551552344092) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9076653869361651826838) (lf 1134999473395925020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120901705) (lf 1062965521677123622) (lf 8120901705) (lf 8120901705)) (node (lf 17114783927) (lf 8560136017098110894116) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478164998020038557708) (lf 1135043458626453624) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 140200551833759) (lf 9150359766565317345310) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 720654015100207116) (lf 1990885) (lf 1990885)) (node (lf 115457101795695841518534718) (lf 129755526299716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999397) (lf 9371954874934276915216) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595131529) (lf 1144019870683217984) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 91268994875406) (lf 136905372803241) (lf 136905372803241)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 10603446300) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 1135019268498227276) (lf 1663051) (lf 1663051)) (node (lf 9150634525732254580904) (lf 8781496933888400261134) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 12953428137) (lf 131954281152576) (lf 12953428137) (lf 12953428137)) (node (lf 16174882961) (lf 9372081028500401651824) (lf 16174882961) (lf 16174882961)) (node (lf 1144046262788341966) (lf 1062940782262845478) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 88520417992845) (lf 900827138461597726) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120639529) (lf 1080958476085461020) (lf 8120639529) (lf 8120639529)) (node (lf 16711950553) (lf 1062965522482430002) (lf 16711950553) (lf 16711950553)) (node (lf 13872496543863466164312) (lf 8707908128071660404772) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 92368640737296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702584) (lf 1008906382693105694) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (node (lf 1148553160883421374) (lf 134155988795496) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 12215107614) (lf 1400875) (lf 1400875)) (node (lf 12249124504285601103884) (lf 9298077853035035983936) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 1098966279941685268) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944059559941) (lf 13087522846) (lf 15944059559941) (lf 15944059559941)) (node (lf 1466419) (lf 139651667968076) (lf 1466419) (lf 1466419)) (node (lf 102762089264516544363790356) (lf 950362884863918092) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1974509) (lf 846777895753318456) (lf 1974509) (lf 1974509))) (node (node (lf 1204243) (lf 116561320263764) (lf 1204243) (lf 1204243)) (node (lf 12684976283) (lf 1080969471201902620) (lf 12684976283) (lf 12684976283)) (node (lf 1826971) (lf 14966816828) (lf 1826971) (lf 1826971)) (node (lf 1121531562716496056) (lf 8707691958588081111082) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 106113677910161) (lf 100065222033424) (lf 106113677910161) (lf 106113677910161)) (node (lf 1614019) (lf 7822347315643144585246) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1071944681640542220) (lf 6778560549) (lf 6778560549)) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 116559507521576) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 9372062987713613070400) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 7010591491709087449108) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 15033172035) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4094107669) (lf 136355548954736) (lf 4094107669) (lf 4094107669)) (node (lf 729111) (lf 950367283447365652) (lf 729111) (lf 729111)) (node (lf 8121131093) (lf 1098986071956291652) (lf 8121131093) (lf 8121131093))) (node (node (lf 116558232961156) (lf 918844280247222307) (lf 116558232961156) (lf 116558232961156)) (node (lf 8389140541) (lf 1144026463994478620) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 720654014831771656) (lf 6241755165) (lf 6241755165)) (node (lf 2056427) (lf 9002857882564526833714) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 7084306408210998558736) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1116992774421282856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 97865930522636) (lf 16577798375) (lf 16577798375)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130304812884133) (lf 139649520484396) (lf 130304812884133) (lf 130304812884133)) (node (lf 16174932173) (lf 9372062994310682837068) (lf 16174932173) (lf 16174932173)) (node (lf 1957999) (lf 747687708834709540) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 109964249595932) (lf 113810124955787) (lf 113810124955787)) (node (lf 101717107859607) (lf 1116979577059786780) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023647) (lf 134155385176180) (lf 2023647) (lf 2023647)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 10671579275) (lf 1144030864524427348) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 1135039055815114780) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 91268592222216) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 134152767569976) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1035920284480454790) (lf 8265006115321614434320) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12101532535098123534404) (lf 1144014372453990444) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 66527500509225) (lf 720657313769357326) (lf 66527500509225) (lf 66527500509225)) (lf 3375425)))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 12885426204) (lf 128105521160359) (lf 128105521160359)) (node (lf 13758980235) (lf 1080980471016194132) (lf 13758980235) (lf 13758980235)) (node (lf 8255283307) (lf 9003083042754686468110) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 16174817453) (lf 112163608428616) (lf 16174817453) (lf 16174817453)) (node (lf 1080977173958426768) (lf 950360685572194312) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 1657386792662171752) (lf 828755800662409258) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956873) (lf 1080971123556745246) (lf 9731956873) (lf 9731956873)) (node (lf 136901614297257) (lf 112162400469020) (lf 136901614297257) (lf 136901614297257)) (node (lf 761883) (lf 1044951124375568440) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 130852890460196) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 105014166282395) (lf 109960827043856) (lf 105014166282395) (lf 105014166282395)) (node (lf 175926223011896) (lf 7527136360068471586846) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925283) (lf 7231790286609372577804) (lf 1925283) (lf 1925283)) (lf 3293443))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 15771984011) (lf 113260301500446) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 9371873836529263165504) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 6936714443421567451156) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 42334217707533) (lf 1491011) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089971177395601554) (lf 136353267253326) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704738771093) (lf 1062965519932293132) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662515) (lf 1098979474886524984) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 138551552819324) (lf 12013707411) (lf 12013707411)) (node (lf 16845889707) (lf 918844280247222300) (lf 16845889707) (lf 16845889707)) (node (lf 2056395) (lf 14966882372) (lf 2056395) (lf 2056395)) (node (lf 8389615731) (lf 103365502009386) (lf 8389615731) (lf 8389615731))) (node (node (lf 105563922088080) (lf 1008885487810871312) (lf 105563922088080) (lf 105563922088080)) (node (lf 46734412161093) (lf 9298113863140357341214) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 6789140486433576091660) (lf 15638241445) (lf 15638241445)) (lf 3490065))) (node (node (node (lf 1006706695) (lf 3244397) (lf 1006706695) (lf 1006706695)) (node (lf 15906218155) (lf 138549740404776) (lf 15906218155) (lf 15906218155)) (node (lf 12322920488879339913230) (lf 9371873840927309676616) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 8560136008302017871892) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 16912449571) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852204053) (lf 139654620758136) (lf 7852204053) (lf 7852204053)) (node (lf 974919) (lf 14161182740) (lf 974919) (lf 974919)) (node (lf 136905641320661) (lf 1099005863165591656) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080563207) (lf 1144024269602144328) (lf 2080563207) (lf 2080563207)) (node (lf 4094009373) (lf 1117005965339246620) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 747685508200841224) (lf 16980386013) (lf 16980386013)) (node (lf 68726792364093) (lf 134152364916786) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 774711505958748292) (lf 9150341744470226436112) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 8855301938875533361192) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 8560136003903971360780) (lf 16040911047) (lf 16040911047)) (lf 3309861))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4228210727) (lf 13825917006) (lf 4228210727) (lf 4228210727)) (node (lf 13893181585) (lf 9298276019115222040654) (lf 13893181585) (lf 13893181585)) (node (lf 69826438291535) (lf 846766900637040676) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927820697673220230) (lf 116559171977244) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 100617327796375) (lf 864783491727163420) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002143725928598) (lf 1004403882979688484) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16712130803) (lf 97867541135396) (lf 16712130803) (lf 16712130803))) (node (node (lf 33537051025421) (lf 1135030259721961507) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114341567) (lf 1144052852273938460) (lf 17114341567) (lf 17114341567)) (node (lf 193520556818520) (lf 101164197019656) (lf 193520556818520) (lf 193520556818520)) (node (lf 9335178535360133824700) (lf 127555966140476) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 31338833174565) (lf 9150485859658302554128) (lf 31338833174565) (lf 31338833174565)) (node (lf 110514274869385) (lf 9150666019036560490540) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751456828358694338600) (lf 846764700405825550) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 101716168319113) (lf 14227767324) (lf 101716168319113) (lf 101716168319113)) (node (lf 1679437) (lf 1117015865104990304) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 747685509006147604) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 16174620817) (lf 136352864600136) (lf 16174620817) (lf 16174620817)) (node (lf 696403) (lf 14161084424) (lf 696403) (lf 696403)) (node (lf 202317723697256) (lf 1062942981286101034) (lf 202317723697256) (lf 202317723697256))) (node (node (lf 9731940489) (lf 100066833752104) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261814) (lf 136351656640540) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007643) (lf 14966784056) (lf 1007643) (lf 1007643)) (node (lf 136905775456441) (lf 6936804525309719674918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 87421577519247) (lf 123154966773776) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575585) (lf 8855301933377975222302) (lf 12953575585) (lf 12953575585)) (node (lf 1876069) (lf 747685508469276684) (lf 1876069) (lf 1876069)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 136350046027806) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758931085) (lf 8855446067257749012544) (lf 13758931085) (lf 13758931085)) (node (lf 68726792233005) (lf 8560036929110215540756) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 81000834017446539126980612) (lf 13423370312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852204083) (lf 131955623329876) (lf 7852204083) (lf 7852204083)) (node (lf 134704470204565) (lf 14966423564) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 1044938478381236284) (lf 2007157) (lf 2007157))) (node (node (lf 1946329107) (lf 927847087293972544) (lf 1946329107) (lf 1946329107)) (node (lf 1126004373065187498) (lf 1117002666804314140) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 1099008065611399276) (lf 6510321749) (lf 6510321749)) (node (lf 17114833147) (lf 127554758180906) (lf 17114833147) (lf 17114833147))) (node (node (lf 1008911880453079184) (lf 1143993478645252112) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 9371954882630858309662) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 90169349013516) (lf 16443547845) (lf 16443547845)) (lf 3391773))) (node (node (node (lf 10134560903) (lf 3375473) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 109962706092076) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 9298276015816687157320) (lf 16040714439) (lf 16040714439)) (node (lf 139104127590573) (lf 103364025614356) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080514063) (lf 17046986878) (lf 2080514063) (lf 2080514063)) (node (lf 7852040213) (lf 100066161573916) (lf 7852040213) (lf 7852040213)) (node (lf 1777875) (lf 122607895838776) (lf 1777875) (lf 1777875)) (node (lf 136905641205973) (lf 15973220462) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12282224791) (lf 1117004870861127756) (lf 12282224791) (lf 12282224791)) (node (lf 12953559213) (lf 1117009263874179100) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 1044923083607834632) (lf 794719) (lf 794719)) (node (lf 14020088513050138345532) (lf 103366441533496) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1026915284114751620) (lf 864791193677463568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 7822320299542938452008) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 104463000387596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162411))) (node (node (node (lf 900799099506311300) (lf 3391869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449600043) (lf 16644489336) (lf 7449600043) (lf 7449600043)) (node (lf 15101173961) (lf 9371954912317672259668) (lf 15101173961) (lf 15101173961)) (node (lf 140203907735783) (lf 1062939682751217700) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187857) (lf 123158389325852) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 1008898681950502940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 1071979317867429924) (lf 8120901717) (lf 8120901717)) (node (lf 17114783987) (lf 9002839860469435924516) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164998020038606868) (lf 1117024662070427760) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 9150341752166807830558) (lf 12819292319) (lf 12819292319)) (node (lf 106994141370981130044981282) (lf 129751499767816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902398014) (lf 130854635290686) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57728185999399) (lf 9150512881256066826256) (lf 57728185999399) (lf 57728185999399)) (node (lf 14564270277) (lf 1008911881861857344) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 6936714440123032567822) (lf 136905372803301) (lf 136905372803301)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 16912449564) (lf 15637881001) (lf 15637881001)) (node (lf 12249124504285601153092) (lf 1144052856032051324) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943819) (lf 846764700808478740) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 1155085) (lf 1155085)) (node (lf 131952939434128) (lf 123158993305676) (lf 131952939434128) (lf 131952939434128)) (node (lf 1728659) (lf 950349690724188172) (lf 1728659) (lf 1728659)) (node (lf 16175194345) (lf 846774597218435122) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715081) (lf 1135014320024813612) (lf 10805715081) (lf 10805715081)) (node (lf 12819341483) (lf 918839882200645660) (lf 12819341483) (lf 12819341483)) (node (lf 1810635) (lf 1098994320172548156) (lf 1810635) (lf 1810635)) (node (lf 1121531563521933528) (lf 103365233573926) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8191210140627843104918) (lf 139647641436176) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953526433) (lf 7822320294045380313118) (lf 12953526433) (lf 12953526433)) (node (lf 7852630117) (lf 855771899526365196) (lf 7852630117) (lf 7852630117)) (lf 3178765))) (node (node (node (lf 10000375941) (lf 3309923) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 12215189544) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 9150666030031676768320) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824868412175078228012) (lf 6936777493816350752788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 95117487743115) (lf 14227767363) (lf 95117487743115) (lf 95117487743115)) (node (lf 3422855189) (lf 131956428636256) (lf 3422855189) (lf 3422855189)) (node (lf 9002984002601856041108) (lf 950349691261059092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679253) (lf 12617777212) (lf 7852679253) (lf 7852679253))) (node (node (lf 10000416900) (lf 1116999922857476160) (lf 10000416900) (lf 10000416900)) (node (lf 1126004372394033306) (lf 1008918473160097820) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 6241820749) (lf 16376291444) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 134151828045866) (lf 17114816755) (lf 17114816755))) (node (node (lf 352291) (lf 9150296708473952649232) (lf 352291) (lf 352291)) (node (lf 117111747289221) (lf 9372062969021915398174) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 6936741460621285212172) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 123156845821996) (lf 12684992653) (lf 12684992653)) (node (lf 131405532717199) (lf 9298167931624653324364) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855504637150434525356) (lf 9003074038853966594068) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5301854223) (lf 107213658325020) (lf 5301854223) (lf 5301854223)) (node (lf 135802102669491) (lf 927828389891653660) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728711) (lf 129756533358700) (lf 1728711) (lf 1728711)) (node (lf 1135043461982863572) (lf 91270471270436) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 2080612379) (lf 1117009268907638868) (lf 2080612379) (lf 2080612379)) (node (lf 138551351550124) (lf 1117015860944044060) (lf 138551351550124) (lf 138551351550124)) (node (lf 1843423) (lf 10738532360) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 8781695115361749106744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 127005875314855) (lf 1135007171320184848) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 9150593959243499175976) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642341) (lf 8781713105571002810380) (lf 66528037642341) (lf 66528037642341)) (lf 3359023))) (node (node (node (lf 900812294115631236) (lf 3506557) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 7449403407) (lf 112163071557696) (lf 7449403407) (lf 7449403407)) (node (lf 15101173905) (lf 9298276029010826690656) (lf 15101173905) (lf 15101173905)) (node (lf 9372026984762366017742) (lf 801732003874881574) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 149534722342924) (lf 139651063988252) (lf 149534722342924) (lf 149534722342924)) (node (lf 9076653868811560468630) (lf 1144006672784883740) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272277) (lf 14161362986) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 8707709969688055742500) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302559) (lf 1144050657881211000) (lf 1302559) (lf 1302559)) (node (lf 1144019871287656606) (lf 9371720695450234617886) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876163) (lf 6051171644292049518604) (lf 1876163) (lf 1876163)) (node (lf 140204578824383) (lf 130855037943876) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 57727112224777) (lf 9150666003643397701648) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143177) (lf 918844287360794696) (lf 15638143177) (lf 15638143177)) (node (lf 136904835670185) (lf 6936741461720796839950) (lf 136904835670185) (lf 136904835670185)) (lf 3408201))))))
set_option maxRecDepth 524288 in
private def p37592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x134c3bd50ff8cd61a52821c49920851f263f987c8a1fb3a9c75e82cd1cdd43ee298876aa1f30b4c77750f78c623e2a87ac6f30dde165283bd077030943ce43c88770ead0fc61f884eea1e31cf43b550ef8fce1fbc44288370f8220d40c2850f0ad541ce8398882a1db158c1ba819f0a621e0a86ad0d50f811d0622d86828e7f1d0439f8594a19b00fc09f8019019d3fae24c8fea8f8f1f1c866838aa1d7158c3a1837b0f1143a624c85510979439e24c84bc876f0edc25c50e58fde420c0c350e38b521972870c4070889437e24c84b880ff20dc41a407d80fa001c03f50dd8a9e1daa810c5c50b52408286dc55d01ae062286cc0cd015a375286bc4c70ad5424624b90908ceb19d433b8594a133156c84c50d5910a20b2869c56506e2055c0cf50998ad620b444287c111064262857c55b215d1f0e2a487c2a16b157c85a416782ce03840ce50d19f320e24867c835219b20dc3f750cb8a1217ec39350c9905a431e4428882a147150c24b8f99105e21e440d90a2a18b1cf4861c5550c9e1db2860c34d20dd42fe0b485651f360ce40a88157055d42f609e90a0a17720b47cc50b986ee055c7cd47c386ce1f0a85bc365071142d6281854b0ae942ce3bb8883110a1f9c1c450b18cd61de2857c53b20de426c43b84c510f220bc2b550ad8abe424a855cfb50ea942a643c8876a14f21ec40e84a8a14b208441b887f0ea91ffe40d88790ffd428e09e84a8903b21b440e50a18a86427e24b84f3095242767e08f98a137156c396906f0eee21dc43c88868f87156c396906f10ee21e43e18887213306142698776a12f1d0c37890958ac60dbc3c150938a0e41fa848c4a9103a21b43dc8176a11f17143c0508d8eaa15ac7dacfb510ed422e24c86d70c3a1652844c5170ea9421e35b8754a10b1b343698594a10720dc3e350818dea1c8a3dbc8790f6d41fe2a78574a0fb13b4391507b8e1641e641a883710dd41de1c490758f8241ce44287e6a0e3158c3788782a0df1cb43aa506d8f8222143da506b8a061c8a834c3d107d1073601a81cca0cf15441db84baa0cb023c33247d380da1f4c43887968bab17542e984eea0c7188434050618e86410637e8782a03f070c2ea901e8e53070c39482e909de175482047298386079418a86f30e51417e2c7858300b2079a82ec03f019d416e2db84b70dc941662d48602a0af16ac30150558b52197a7c9c109018d09ae1358f92a0a7174434040d18b621daa066c0cd00120342828c50909dd3f9e2e886211fce07aa827c6a50b52172c1068602a09b16dc36e504b8c2a09b2824c5cb041a214a823c0eb00ba13ba822c5c50d01410e2a584bca08301940f3503f812a08c281ec3a3083a0ed27c9c03f019e3e4c1af503b838e1abc15747fb90561fea81cd0010f9540de21884430a6540d63b0835ea06704bc818c03f027d40be1c982a2a0571a34815502d810e02ea815c60d0c7540a6345865aa04f1a2c30150258a0213ba811c047096e051a810c6990c09407e03281e88e53175427747218e42136c394501d8c2a197280dc16d02d6008a3d0c8730f4140662aa876aa02f0dcc34050158b161a02809c16b067140462da865ca01f066c07546238c4614ca806c865109d3e4e3b2875d01190f361d38441079916961d185a509460ed2425c1c11f2510fe21f842f0a651dc62bb884b10e220ea3b4c7690a421dc2805c3a70799402603284eea00f171430250058b8a180a801c1c1008209940e7485380be079a3c9c79310a5400643887d28fab070402485bb03a91e363c687d48fbb1f74420c5770f2621027ffc65b1ffb185c30c853283c3165401181e10b2a008c37f8ffb82b20bf27fcc1c10b721abc0eb800b055d3fde35786dc9fd3080c0e08ff503a615e42bd8fe89feb001c00481e70b0608c27f9c61b04613fc63eb879e9fdf0e9c02485bb07913fb61d380490b760f2a7f5c503097d1f5e43887d69fd3079c7f3c01104613f9626e82fc8f4b20ac3d24fe38f463f8643287f89fbf070402485bb03a53f7642787cd90ca1f3241ec78d107a15da332c62104611986330857b0cc93f6e3d48fd9910a1f02079c5b30ecd03c6078801101e53f5e35786e09c9f3f5c7c34e319c9e38c416a8efc9c9f0b4c16b8e4e9faf3e2c3468f8c9fab026c2994ba38dd21c3c5bbc38d16e721ac43687ea8c17182c5b98ba30bc62e82401c85f10052dd65158a350bc228da305c60b16ee17845ba460b8bca179c5dc46098c1615e43044fd38abe126427f84ee9fa3157c28385749f9f023c12680c6995718843414ca9995232ac2774fcd8c4608c27e5c33d1f931d1c3a285949f8f3e9c0d28fc382ce008a30fc0d71f85187630f861d0a653f1620885330c3a11827e1c0db145d3f064178fbf90f2206a7dec543094e05d47ddc81d10da1ee27dcc53d02ea15a47dbc7b71f6b21e44174fb3868a0c141c24fb188121082209c41308c120560e081c304491e563ca8814899b134c26687769f5f1d0c3c246878e7a1dba342c6870b061a127d6c7771f571f1c41b888c9f5313bc37f8594866f18942994335866e14c419a4fa782a205940d24fa58b5618027d1c6471f4319542ca4f9f815a03fa7cec6490cae16527cdc169033d3e662ab84f30a6e15aa7cbc5390841023604680910a653e562c7857b1f2701140eb4f91825e0aba7c7c1bb0399) (ReplayFast.packedGroup 6 0x1ebe41b87ae8f7b20dc3de478b90ca1e2a3fbc8730fed20a6439884c9013217c40447ad90be1eb226ac86d09a9209e436886a8f2321e43c8480790f2201a28cc8850a311f7e44287de8fcb1f9442447fd8fca1ff20b1c82b02c51e6e415879a8aef21c42bb482590e221522bbc83b0aed1ece41f85768a33209c28c47919052146226ac82509a9058e3d98162800b1e44002478b8f1600120edc5c1037b06f40ed45698aae15a20c2c55d03090b76357813105ba0aba1dbc5010aa20eda3bdc55b0ef5423e2a99174a0ff158c84745a58ac641fa019c0330b4940fe0e2903e90a7070c4295065838a41928eac5b91fad3f360e28fcc9f5f158c7d744138ac2104a0ebc1c103ad07560e081d4878b0e9c1e243cb874e0f2a35ac49d0d6904ce24f813283a307040e841d38382074a0e7c1c1039d07a60e181e883d7070c0f545758abe15d20f3c1c303cd07960e181e483c7070c0f144c18932130225dc499097512fe24c84be882b0eac20a43c7874e0f1a1e4c3a707910f7e1d483de8463071411844618ac211823c4c5630f111e062b187808f0b158c3c242af838e0aba7c8c1c71f21068e2b281a2833b15940ce4f9b8aca3e6a0cfc565033d06862b281a08f07158c3c147878ac61e1a8afc37722bd474e39b9070a2930dcc8a45049838641227f4c2491fd13e9e2b28fa6834b15940d251d187aa13ba8e7c1830a2a112a8e6c6311da9472e0098144a39314248e3c5fb0e3d44be897870aa38b00dc03a4121824201f28bac4990db245d2847c6fb211d470e39b8be4a38315841e984eea37f0b3c16b8ef082cf15940b350a786ee055c17c500d8d96429a3fcc63d201a1fe28dec6cb236146ee43f880b906e202a853c4970a920d4c85351b9904221fa8dbc5af0c09429e3aa813d214d46d689c870ca36703840718022a36315241a9913c8ad7155c2b542f78dd21cb42a483530d860bdc3aa51af90d21c1a8d6c47f035d441e0e09106a35704d4873516f8fce0e2a400c73b0e7216523f9c86d1001190e32586428f7f1fcc3df46438c861652441c8850ab6220c3bb50e18abe41fa858d0790e1d42662ad90b09f5b426426384c51f59424e24f84eea0831a3c224862921c12f962b2837d2081129e24b84a6903702b40bc44b9a2de2f9440d817f0abe2f9c84943b989720edc1dc865e9037206c14e4be7824a06ba40dca5522de2f942a7817f235213c427f836314c63ecc3f4887910362f9c52e51a98abe15d48d3c489035d41d62ae90748f8315741c687e70fd6221443687c110d60614269870ea34b1edc3f4519b8c2a44b28c9c80d0f51456e2a3915a97cf150c8c94be597ca297a25ec50309792f9651e916f17ca29548cd8be72347455c53350918a8642428d0c7270b9213ba8cfc6f10e452f9e29e815f06060d148cd855d0e7a2f9c838836121ae0e128cdc53d02be15748cf5143827a05da5f2cbe514bd1e3e002882b0f1d2f968cd91a117e2158c8a18be4a34314f48b78a5502be157451e919f86ce435c8a8c30322a119960e28664a33b1b642ca519ba2de295451e916b86120d8c8b55199826a05da8cbc2011ac54656183870ea327125c09e9192a30f1edc3d5516fa30e45ba410c8371041464e36384a8a323182476847b18fe61ec28c7c53309de115404b806101dd2036442880ca31b00e403a518b80d6295a8c4c037018d461e14e8489053546162ad86e923093fce0e28ff2a30b19ac34a877b2307431c42b51818a2e14340bb44bd893212f28bfc49709ee04f4363854309510ede24c83b6a0cf126483350618aca0ddc830517d90721fc41c748358aae20d242ec85f10b941f626e907ca2f715543278766a2f31bcc2f8871ea2ef15543b3516b8aae45aa8bac3b9097145ce1bb9172a2df45bc51244bd8daa12f28b7d16f14a645ce8af90b922e304440dc516f86ee294a8b6c5550ed91f8e3f987e2a2d7433c88c47e19116217c3f050778aba41da43bc6e90e5a0d9485942f78e160bdc43b50e58aba035c872838aa2d342a43f44fad8ab63eb28b3d1390e1542ce2ad90b2a2cb0dcc8b1c56320c14586396915ca2bf15940ab8169034945761a986c32119456e0568174a2b3102c29951578ac6450a8aac6d10b29454e27d8f990d8e41ea41ad119106a20dc3f78fb2a2a30d141c451178aae14ec3969116a29f04f42a186c7212145361b5855f20c10bde43c886885eb0bd427682f6a2971ef441b887e9f5b3eb40c251498dfa44962b19124a28f14842918338a28b125c36084a8a2870de48305075830a41d41c6514188b603c289fd073071542e62b290b8a27b04f4848513b86c60e2289ccfbf10d144de18291358d8e1c2a899c6e9213542362ab84fb0a764232898c497075e1292897d0c710cd44b637b86fb0b29433e867838ca2570ae473647f18fe61fc2894c88b1027217c40951278d6e43c2892c7370f05448e2748404a243153c878511f815a36a288ec0ad1b49446e361870aa23313ec29e856aa22f1ddc864856aa22b15941bd8f9aa22713f42f0870ea223156c1b490b0a21f1274299510d8b961812878c35921e1442e26e9102a213190c39d8766a20f16bc0e851038aca440a2b4c4f90ad1441627384ed22070db47cd44bd8aa612f286bc7e70fde221441b87c1106a435c0c2510186ce156c335838b0fce22143e08883030a)) (q (ReplayFast.packedGroup 6 0x150c3b486290c9e29647cc882f100e4bc40d38989015a109c21183af0812052452b52f18a864b2c52f87690c9e29647cc882f1f7e06c409e84a7075e121c52b5283a18629620a4c46d14b5050e0a4800b028548fe93b844ea24f4b2c505912724862992893ca671157455c52945f38be62972454c2ab0dc517ce52a92f1035606b45058a53247e4bfc2f986e9131228940af88a9027a13dc2a184a910463efc3df886902ea1c1c05685e114b211dc52b48a98a9e449a2f9ca2514c6141c97e86b7061a1bd439385d90a9e057c4c488ab11524a0c27a8a5708ee17cc235873d06b22964066908514b61db405686150cd2378a941c13d0a8621cc2548341103e217439e92830ed94bfe529914914cd48fe52a8a0b25e2294c0d581ad14ca28948a68a6725fe298c27b86e90d8248fc23b8a570bc21c1c43390c7246a119452d52ff94ca2624283830d0dea1c9c91f85d908ca296c06c926d10ae43fa97ec50721030c3484051e58d6e479291fc98914ca1a2c330923f14b14bce8548754a5e3297497892f314154bee8ed8f98a5f3010406352f78b521da2978ca5525e2282c9658a5325ee4be47cc8a5ea5f3150c4178fbf25f21adc97a52f982ae0c3437a837105fa1c84824915ea5ef294c0d88a5f0a863e644178fbf25ea1bd452a830d0d161adc390872309ba14241ac836b0ed20bf42d4829322194bd609e84a8a5e3282c9788a5d25e7297c7cc882f1f7e45fc53152f194ba4b2c5058a5514ca425c9218a66a023186c80852efa47a113a976c08f0461471602c91c4a5d71a9439052e9875614ca86dc36921b54b9e35686af06714b9627681a4a5c71894970c09b04614b7e02081d6a5bb1ba438552db8b621b823d9c7b30ff60ec296cc74306714b5e863908aa4e30364938844ca5ab17fc39352d381b203ea968c0d903054b3e3188b00a59b074c00381e6a59729742798a5ea5931ff43e852c78cfa19ec2ca52c58b660f22959c7810f06199c1b092b3089d4b0e3308eb8a583057c0c252bf87be13ba95ec13d1cad4aee06c9218a57312949038426a56f14fc7d8920709494ad689c8706a567205c3e48186a5631ed47ec880d255f49d40c152ad827a364a955c0d7030d4aa603083dea54f16ac7d292a58b0a1b72951c5b707894a8627b91bca53f4a3494ecfb70ad54a6e437929980fe15aa94bc08b018d4a56413870aa3eb1edc85491f4a527144c211529185963c0a947c8270fe6473a946c15f02ed4a2e2048518a5130f448ba528780be07aa756c7051d594a1606d844aa50718a434b47718ee218fa940c73724ff1bc43c0527d85561ad293dc5f90b291b961e886e4a4f316ec8055277902620ca93ac4d1089549ce334844f089a1344938c515030549be1e98490a4db431c406872d0cd21dd4267844ea4d7185432f52698d963e2a81ec4ff2079499e1d686b721bd499627f90e0a4c715347e852618bfa1c8292fc81311161dea92ed1670951496e02183c8a44f489c4455259889244a43ba525789da067a92ac3ad026a12ea929c52f0889494637a8726a49f034c0d2524d8846492e40487baa4931cf43b352358e5a1ba491a523f819a18c491f524786f64902922c013027d490e396900ca4831d0c3c1523f815a378291ec8130f8948ee39e8532a4731cb43ba523789a61c2a91ac6690ee948ce28a8420a46300fc063522d901a431c916522fa2fe1b1c8b3522d889248ae2898774a453145c3bb522790261132912c72d24471ba43ba5221866614ca3ffc019027d0fae1f587ff0949487e04a86648f2b1e5443f521d8dd21dda90dc6710ef546ae35b91aa88bf187422f8414a22f1ba488b521987a2112a90bc03d078d48562d8865ca42710342994fc582b23f12908d0830311483e3749152a41b05a40d24fc19f821292905c53d0ad6057c904c82d1fb2060a903c809103d4816069844ca407113c8948778a403112434791ff8f2a21828fec151004547ee37491f98e5a1dda8fbc169033947d68c08754a3e718c43494fb98cda3ee289ed13d080947c62db83c8a3df0f4422746e58cda113a36fc6e50afa1b7a8f6c409089547ae28a844a8267054409951e98c3a1a0a8f3d15f0365479631487688f1f1e3c3d951e3a10622348f0c66b0ef5477e37e8782a3bb16b41e451db905e3efc8bf4ffb83ba3fea8e7d1cf0e0d4766318868ea3af01242dd81d6a39f133c1f351bf8e6e1e028bac409089144f62748724a233144c3ab50efa1be435e02383c8a18319a4224508b8e5a4442820c6f50e4940f62a58574a05700e401e84ba9feb056402dc05b09dd3f9e1de90de9f8f1adc09a84be9f8b054c0114fbd883e112440688049f73156482048858d9e422a43cc559239d0ee624c83b890e7150c89e45578aae43ba438c55721ad21b62b28fc690d7125c7de48658aae3ee242fc537213d1f0e1a687c290ab15847e2484d85aa46fa0e6c5a7039921262a490c0907f155c88c483b8b3240aa41bc5a1207920ae0e28fe68adf07147fa41878aba061a114c5570add06fe0df822887630e8c1d843b387460eca1dac3a30769112e2ac844a8953125c25444a5892e1292255c497095515b62ab856c8eef156c3bb418b8aba062a0c1c55d030506262ae81888ef3156c3bc47758ab61dd23bec55b0ef911462ac8450889f156422744498ab21122226c5590899) (q (ReplayFast.packedGroup 6 0x1cdc9ea4fa18cae3e849e94ee59b7e449437d86f70e6e1e141198ee51f424d849e9c11d01994d861ac8ee50af616d49b093b9a7723b9c6e182411e5d4ee69cb823b046a36da9cbd3d31e054d8639b8359046644949afc6f722924d7c9cb4f2b9b52090473d4ee5846615ec1ac91250dee1cdc8a48ee3a6c21db26e0c11d277136fe1ac91250e6e1e149ec912c9b6337047718dbf047236c2771c23f1dc537066e88eff046e3caa6dacdb5047609047724db59b8208d46da53db87020a340a4534186b21cdc3c2934127b3185431093d5a6fe1db29a0d125225a1cdc89284db01e61e148a4817d0df607948d8829306b20e8489284ed23a6466c9a08523034a06c29e0c00927814c3627d930ca537063404980ea9b1f007400780ce982b451c3b64c0992da17844a54c038b6a074a018c031006a00b46c742a7854e0d648a393d4962b1ec441c470d89f64a6c38649db8aaa153c2a98c03162a276c60a886518114f5e0568102a7ab0d6439b878523a64b6c3b6861527aa0714607cc0f22494f56153835906694f4e6ea82371e5d4f462dc81d090cb04f443253cfa542180a9e6cd99046a3652771c2451dc54f0e02081cea3370d6489284db0e6e1e148e992db0eda03cc8cd53b986b2449427084db0e6e474c2b180cd0aaa4f1496d4c0f89b61cdc2a993b901e7154c36c80f321bd3026607867918114ee69e1801d27714f2e1608e64a7930acc73d53c38aa61cdc89686d927861d9a858c4fb0bc642c42b553c78426073a9e0c019028d46d609e91b4a773136c9dd93c1225a005c9dc53c5811a4ddc0634e41a78a390477682cf1c55390616682cb1c814f167a18e3d05ae3ba29e1c4db2702437c2d993c0a29f13dc8a753c1803e008489653bf8b6a07429dec03f028d4eee006800f22594a1e2a380b102f505f62e8928682e705cc287817ca77304fc01183a709754ede27d856aa76b154c32586d90ecd4ece22693b18a1615aa9d7c7850f0e1bec39f53ad8a7215aa9d5c0e901ce008a9d4c043274f022c06453a5808a13029d1c045009212ea9d0c5870b1a1a0a9cfc581001a164c09f86dd21cd4e762bd8682a7372174349539986aa05e29cbc335067205b411853958a7615aa9c9c1c7038a0cd29c8c51308914e3e8638774a71b1abc9c5c5b10db94e2627f854b2703437c9c090e687370e6c2ba53879f3a1db29c2c16903614e0e87390df025e4e06023813ea6ff1484291833aa6fb17540f550678a02419a9bdc0ad1bad4de62c18600a6ef00fc02184baa36717847c24fc3a6ce46cc0d1d367034606840aa8fc2a62b010498a5375811603ba84ac74321294dce2f693718fca1f429b7c36d02d20ce29b6c16903414dae26e84eb08094ce63638ed8a36346c499c53698b161b82996d369265a0afc15d8e6ea6d3386c74f82d11cd54d9e0b28151033d4d9696483b082670594099536386da06829aec151220546c69ae91b1061629ca9b0c523228e0cec9afc2af003208c29aec53d23624d7497f830b0ad620bc7df917f14e14d76188830b14ed3e8630a8fa0a6b715548f2c6590ed921962798543015a15ac432882f0a2a201c7df842323ca12a29acc5ed00da4d5e3cd8846a6ab1d0c8828782a6a7116c2485351881211329a7c2af06714d3609e8e28a4bb0d3c75f522f801640ea8d8c31106160c0492e839b072a06ac99c8a2714ee48bc9a0815f14e2449c53c84f7236148be53b930b14e213dc917534b8ca21db29a4c13d1ca94d1e0568aa6a68b1cf419c53438cd21dea9a0c54f25b54cfe0b582aea5b7449439b86f70ed64b6c3b6533b8d660aba8fec15523f9430620483d121814976185831124ba29da99ac473155d49761858a71267204f42a184f726760c2c18093352616497299ad339027a4cec0a183110e860dbc3c184db21c24cd299ec4f709fa2a4299dc6b72242449a99cc30b1419495e3748b1aa1db495c2ba84db09ba43b292bc5230a420dd492b933786ea1e0a99ac6df1c4d4cce3609166a36b13dc8da84a8a66319443b45167a2ce1292997c58b0cbd4ae629f83af25714cb670f82b91c294cae36f8ed8a14b4294254532981ea11cc07553278f9a1e8a992c6370ead472e00391caa6470114990c5b903ad4c7e2f09184a5ff13ec97f531d8e721db298dc04720154c66286856aa62f43242b552ff89ee2ad21f8c3ff07e14bde2e485c709dd4bc627984f515254a862d592f6a1f34a8497890f91e914bc615e82c11e054a8678892a11ee94b2e97f92cb057a4bc298ac5b504d2075a97fcebd25fe3a8a989cd3b0e9a3502988c3af094d4c3e8dc906ea25f1b0c396912f0eed4c3694d870aa6171ba453d53098dd2306a983c6b11f214c163578f90a6070ce47e68334a603002411852ff857239e2978c2d31cd54b2e74f82c11cdd095e12b8ff2a5430ae47a75283845a16528c5c5050ae9449e36386c31575428e1f28ec88be713ec43243eb8a7a13ec94e414994ba17cc5058a550a8605240d681ab14c22624512815f214629942418a5709ea294c1f58a630d8e04f48bf887310460d043df81750e7a02b494150a382be26242a18a5307d64a8453143eb8a0e4bf418686f508fa1adc865872714b2295c2ec85fd075e13d451e918b07d5052650585f314aa449c53083590291109e18686f5219505260a486b72596428c52f414994be) (ReplayFast.packedGroup 6 0x41d6003800901d52e8e1b39075098e2e8aa38d23d089551be1b3907728db145c859546b8eae4a4e2869292a8d31bfc1ec8fd2a0eb1ba41b3838d20ea1f9c28b8882a8cf1b0ca32c6310ea5518e7ec90c7030e145c90e4f399e4e1c1479c54618752126c277470d8c6a1a4a153c70d0bce0a9aa2fcde50582371a303c57b0b06181aa2ed3bf03a216e43b351358dd2459a478c055006e01e2477c4f7226901ce47788f1004501c647188e100450006038800100e51c2638484c50e21240e37486690ef644a49a849019202240c01149119222244c011516789fa14fc1d786c722cd516e37e86f7055d4c4629f93109487178c2f08a42a7eb070c9fa535f848a4d7a40dc547103543961b190e4a853186ca1453d5859e4f529aac37b26a9516697f8ab8a51b14f494647c382be1f0a93dc5b724f5471610591c4a7db0e7c9f64c5d811e31729e3c03b278d515e283919e839b06ec0e64837805e20da358c6b10b16161434186b30f11508e27f9422a1db06ac876508f8a02423aa2ac66927221de294fc13d253d3eb639683671f59514e3e38186a8a315a4419885d0d2d409624c9024a89f0f44224445f8a66025c22f4fbd88123ef28ded1bd0a2e4032a26c1690aca1cf42aa8532a53f14dc279929e92f3102490c491f9232247c4ac863512f1429636386c312c9247636590a4923324643188637123924664aa86331231512e27f854b21bd5126058889a9dbb224c47888eb11ce02bc76e544789ea13f44af54459c82392c1598e32a8871a0423054418426074aa1fc5310ed950f6336867112f53026604896aa8771ddca1cc4d3030950de007801d018e120406741c9839236c41218db4865b0cb429954358d6e13d443954338e7a1db2a18c3a7075615543278444a85f0854a09542d8a0612eaa15c15705f950a6127865ea84f256c4a783af12d150967d0865b0c2e1e02a11c54b097549ee25b83ca8eb317d493d47538ea614343ac54218c661a4a9f9c15f1f594b360af93f2a1ab15b486a8186a4371f24447921a879b010c2d983cc99ef172c10185af259932c6658824119ed507e69d8d27048633eaa0ec1c7038a0cf212bc08f04ad471608b91c4a837016403a54198b0608c2a0bc5270a4a158c2b2837f067150561c690730ef5300e0208c02a82716bca08c04103a5503e8be8f98a81b340411b8cb686ff0b841bf540b8b960792a04c011046134462e582e103c933be1228d3a992316bc10d803b03a532366468cef192207fc68854078b06197aa02c6a5054936e6204872d1b71321e02c81e898db321c3388c6ca80717440f24cf380be078a649c60d0c793236646820103f633ca646cc9303fa3232a00c05903cd4ffe02c81e2a7fb01649fdc5cb03cd4c4e9898d2689170f8424553f99b221de29fbd32701654fd60f380170b294fce3968faca7e3082c02c93ef8ba2079a9f6c55f0aca047c0da53eb80a206f29f4c0f701e14f9e2b085630d094f962df85eca7c703dc06453e18d163e820bac15f0a7a05d29efc5610ac64f763458684a7b3174442953d5858e0b2c78053a78a1201ea9cdc02f07623f8c05a537380523e3a9b0c61b049e40fa9afc5a325724d067ee863ca5b716fc2ce937325711d0630a85d10d361d0295cc02d1f1d48b61fd8feea36b01b48cdc7fd0f3938f68cd8e3d05a23ba28cdc2bb057238b289ec6710ef1427e336844c98a713ec27c8c5285db00dc08293a6826304c417682ae9f43185432d4f159c5239ec1658eb09dcb140c2a986d521bd3b8e284913c9dbb13d495c4e498b5216c438f4e3989f24e5271bc4f90451389627c83d10ce208a4916882c9b8b29f41db8a7e9b83130c268856b21aa06126dfc4fd0bc24a3a6dcc6691b221dd426284cf0ad636ae93b84489b23222c446881300fe1124261856a8bf317e439243fd807a16b41fe83c89b17186c2da82550cbd31761298041019d301647c85e111cd271612a93be8063449437b91d306b230143b489c5006215fc39b876d0aa61b82608c69d0cbd301660289c5006215542c6857f06b21cdc3c2869d0cbe303e127937e980b2714018858d06b2474c60792da978713ec5e18228978b21744194bc3a73620ca4fcc5530aaa402a4edc00d0036031a4e2c1c506b2071c19a48658b6616dc3b4470d966a178c57842a795f217845784031a6820a9c1ac91250df61bdc37384db0e6e1e148e991491b7e15ec2cb92a101e63b946e08ee323363e847ce8287051a1db43b486830d6e16dc2dc803110ca1c345e28aed027a276c5e180ad1389276e6e28f911b21219678a8f1b1dba3e441688e368e1b153c29a89db0e1a30446028c1710ca2772386c70d181a0c1c8da470d8e1a07bc78449db962e2c4c183870c80630d643b486b70e6e1db42a785350a46449437b91d322920ce47c8803113b6178c4fc81f31c6a304409e8b1693f3362c58b8c5d13f204f471c4c5d815a317484f8c5893b7111c1ac87370eda1e148a489da9b1736ac6c582d11b7100c65e28aed027a38d40188f8f0f9e1fec7128e5b1b26125420e83e10761389672882c51c920e7c712509f827a427a8cdc5550caa1db26abcd571d0a07c473a4fa19f420d649bf919a9f4336fc39b912506b215ec9af4ee38e6e44941ac857b0dee1e148a4869d051e3b8a6e0c737224a36fc37d86f70f0a3e846e0824d06b2)))) (q (q (ReplayFast.packedGroup 6 0x555e1a89524aaab1b04a9f55538bc22842aa8d1a502f146662a3919890d702b41d7886aaa9f4c6490e554d8a1605e2aa5c547016205e27edcfdb030d1b163628388aa8f02c4529552d84560cf2a94c0f11be9304e3368c12aa4b18cc3a954ff875e53fc9445515a6ee032220fc41f2a2a1d42a8fd15714d91f1e3e38184a8d718c42a480ad02f21eec3df8809110251aaa8bc231067d514e1b180df28a5541e204924b084152fe3f4838aa28b13ec9ca4bdb8a82451206ec0dd17b64a545688ac306ce20d450f4bdba07a4a5455d8c75143d2f565ea8c4b0bce2f6a5eac5e30bc22f52a3dc871071551be10b9002a6730ef4a2540dda52a03748ab8c1906c620d458c4b7396e60e22958c50f0ad536ae1e88daa98271a548ff844e81bb4ac494a830507021c0c06e93390dbe51bc18b8eaf0d8e304aa37d2b1252a037423b933906f21bf43c38667060a2a642f0869510b6209c8938708a673153423b8a7909fe0c141bc86fd0f0e199c54c85e12671037694a80dd15494ce6337885b0d294ac694a80dd256211f456452b1a2ae301a94ac363246d493623f94bea46f0d1c361830507121fac413913b28f6143c83b513b898e48da362c6c520ed4246337952888af115c277504d897641348734c5186c6061a4b8c5450eae144c20f496f90ba21f24b1c3ad2a49258606c8409256205e206ec0dd06c60d1c36183052a0e0e24362c7eb098e54b206ec0dd0d8a1c461b188348d8b037429c84fb0ad620c4413830510721fc43628eb116322dbc37483670e160e2476082bd05b23a92362d157163105361b1838c81bb037481e814c8d770d140af84ff060a3ecc83b87e90fd6134c3db88270e16545c0bb466f8bc213f44138711099e444a0a7c15f21c905361828b6112de25c41a28c1922ae320405284c72a3d037606e84fb0a7215ac41c87f1029a0c141a3913a829b4ce406e853909f615ac41c87f116b20d8c7d940dd8e061b7caa2933901ba31444b1896116b213f4609866f014b151c0af8345060a1ba41b392952a3e3ecc85986bb0d8a05340a787e70fd21fac39a90c70f6e209c3bd817702f21c3c2df813b014a1e3a63ac4f70d8e4242634c0ad249a206a06ed547267231d45ac854718260374337d15718f503761a2815f060a25844b186e906ce4a54a37838921661aec362814d029e1f9c3f48735218e11aca3187b70ef631a40bb866f01ba04ec3c755498c622d7299cc7030dbe4ce2848c15f027a0d1484855478e061b7caa2c6c31db1550e33c9538aa630c1ca9854ffa9fe54eaaa0c3af2a7554fe29f83af0bc221a2a9ec34728cd54ee27b853f094954bea978532a3a31bfc8e855398dfa0de43c355378b660f12434c4fd10d154d620483d12a67037c225529586ce1ba4a378389098e4a543f551cf8c6a3692434c4a5103e3efc4018869239d54c62f18708aa5f1d0c7ea833b0c4b189420a552d904e48daa95c8590d2d1096a8a8424a577102495d55298fd60e3a821c4ff2085549e2679174a2371ba488d5525826a508aa91c4ff26ee536aa90c0af1bc1547e374946ea4cf1e843cc4711904e1fcc388926707cd547631a84229fb73f6c07f551b8c621d42a8cc6fd0f01545e09a86b7208554561d686b72895544e1d6841eaa2316a4300550f8ca2520aa86c6c10ea9542e1b491faaa131b648734b7786ce2ddaa83c54528f554164068450aa07178434a55018e6e4d2aa39c0df28e5062e06f818b247a51caa7fc813103d53f60209496a54b15e495254fb860a2a12a7ccf5505a23bda71ece3d1de23d0415f8e44a9ef15fc2c886dca98b15e4a6254f58afe161c30054438b0e0ea42c683ab288553ce02a80eaa9e333ec66882bf1a15291e523806b132953be863877aa4f3012493c54ed80fa357aa75c86507894f3e83f93cea9d301140ea54e78b6250a2a72c045293d538e2f18eaaa9c31bfc37c8f9ca9bf16042c7865ea9bb078c0f280630ba9536e27f904323e2508aa6cc1e700c60be2a6bc3fb20560f22a6ac3691205534e1c98ec087af0f5c812532f8afa4cbaa68c1c705520782a45c36f291615d2a67d4c90b6614cc3a3865aa3bb0fe48ee54cd825e0ce28a2c4f72289532e22a8532a99316cc30c865aa98f00d42d383b30ff61f3c1a881cca98b160c32d54c38e9a3e0aa60c4db09ba0be2a5fc473082952f62bd858b0db952ee06c844aa973528c9c554b780aa01d2a5acabd075e2a6a8efc37323bd52ce2bd858b0db552c612e8660a95f0c1c524549d849a5272a56c6091f0552ae37e8786a953098c33054a789b214caa44c6af291152962d885b30981528e2be858b0cb5528620486711b221deaa4fc5b503ad527604780caa93708ac19d54998c6e0d443a954978b720752897c6e9225d52562d886daa9271cdc3b6549186de3eba83dc6c320f5523e1688e7aa0f71ba483d4fe589b63f9279cc36f07413cd679c8f34a4df49bc202548d81b24acaa45c4db24814c6e2d9931a9f830ebc7e0856aa91316e436e548788c20f4c24a4fd58ac61d0c7ea833aa90b072c73d53698af64da21dcc5010771520e35b876ea9030f94081547f8a2e061aa3ec85d0fd927262f085e3139151ee1a3838920ee1fa428b90a9068e1b0c3aa54798cda51cc8ff8692a8ef1ba4335941586ca5052a3ac66d28e647fc8f954738cda4d428b4d1690715) (q (ReplayFast.packedGroup 6 0x220c3f35319905a155e7ec90c70ef21dec28b9438899b0d9c3f387ef0aae431c03f9319099951462f29450aba3431c7ec8369099a436aae7c6f30e4d5736416856c9a3b03c47044cb1996234728f2c73d23c9572e2d886e2ab930eac1d38444ab8f1d441648756a9a30aaca6855c58c66570e3968756ab7f0da4adf55c1893e127415754558ef6133ca2a519f8de2467c38f85fd062556d606f95b4ab7f1cb489e9211111a131cadec07f2729484689e888d01be4842addd277089556e63198756a1d3140c87455b786d244f28f5c80d1fb203640c4818709a247aaa89c6292a2556d61b18188a5d3126c97455b38bc21a3a205c4450816124aad8cee71e1a08fc6db55af8a7641baad6c49d0dc156ae32c876e9f6b3ed43ab517d860a45f2ad4c6331ee1569e55991598ac24562957c80d1fb2145c28992aeab4b0efc25d527381b249caad1c0d706d219ac14255a188c61802acfc7f71089567606c9271a4e2134422753b18f8a3f64409882d2762112aacdc7810f06199c1b093b3030e143c28a856b24ee1132accc5390ad620b47ec880d2b2d443e2ca8fc9221d565e204959581b24aba9d9c7c51fb2204c41693b2ab271db43b5864b0dc144e6289944e8e131b1c8bf91390e1155de41787b72adb0d3c0bc529d8bc251420bac53d253a05d295ad2b5095154663389288a9f70f642775287869e4a1a8cac5e72329497e334925f22e9528629c94a09c4b55b44164ba38bb21a3a387c66916410f9e712847f07ce029439e8e251746057c54284fb0a7a15ac417883110661edc413885d29f62a1cabb85e10e1e1ba45348a8d2a32199c34a557788f629f2a7dc4811c491c3e387870705920b3c0bb5483801a007c09f4e25814a0f9c712854f0912121453f8a8714fa53ec54694832a2311cc54054838dd213f42f0840907a219a4860920124b2204431486350e56209c52a870706b6520aa7dc54f090a29f42448a870bc21cdc2d2903d09b62a0c23987812a7e2a0433386b708120f443b38629240138965d180a514fe2a142a384fb0ad620b486394fb151a1ba41b4877b0cd62a1c2438a7d014a2a343748e2508ea2a02a7dc0a52ac9466604680ce98eb1adc96e4ba3814a283a288d0c10cd210241e8881124b2144426a4b77a1ce13042808fee918f16cc80548c3860e29023e0c1cb14811c46859958307111aee0228146814b0c1405294fb16ee057c8cc84fd06c61aec2f087c08d770d8c24484fd159655dc63a86e921661aec55b40a59746466405285e1060a3b4410f8eb0814b53ec5bb919909fa1c4455f88c3118e2b14052950f89022a7aa77cceb0a653e9683f95111f4a1d9a93dc04724f52dde18294fb16ee466450d8a210dd20d9c889886722d653baa7dc703060a53ea5bbc3052b260f9c244919914321cf427e836314421ba4aa783890682454c1a18b77142e282c38585532a1d564e38194faab230f4471b958f905a20348ba558d8bce3b42ac4d2990fdd561e02281cea2d719ac50d4ba3a3320f848b584892b122e8c5258a5114860d9c8c24ba3a33213f42f383091746057c1b187c09747466418485e72b122e8c510516bab1a56248b58a492b0e29428b5d5892332179c184916b17462b128b5d16b2b1b5634381831b1d6156361848a08ab17357c73d81f11d155626381830522ae5622aa7c4fb2a9d562618a8eb0aa9f1f9c3f790c700fe553aac3c367106956160e381c305fd560e3f487b7230155ee1b18ec0aac72f1434a5199a3321214ab18a9b09122a54a3bc30528ed558e242915714d553ee8ab94fa8d77143435d54fb862e3ac2a31c6b7208546661f3956328c628641b1815f29f63ecc63a83450fd21fac55a90770f6e209c2a9850122761adcabd90e723322a7aac0d15714e555fe368927caaf71adc36383b71569518eab1957b06c6518cabec3050299518e3f387ef2afa518c03f80df107e118c50a557d89f61f9c3f790c700fe15ac2868539243a2a9aabdc30522ae05343f7807f107e2832abbc3451435518e7ec9463030e057c510556395262844535883522ae0d9c54d555d8692552a1f3c0dd07ce2a2a7dcc5210f050f9e38183e70d8212849954bf982e236a21f3cbf901ba2a0c23f80dd2aba29f427e8bf90aa22a14507853b02be4e54416882f106220cc40687b70fe62174ab19577150e17842348a8107a20f9c1d68fb8aaef12045fc557386d2061aaaecbf901ba419c2428135150a283c27d9395105e1edcabd4bf981ba2fe453f553ba152519a5fccbf92aba037454180dd14d21b0406e95732a760ebc2428a7caae7206486391572a162a32aaed03d17f155168ab8b0c97f3037438195732aba2fe4abb9545184155de06e84fb272a20bc8548a7f06a6519a621c5b30b62437a5fcd55d2ae6037461b915d0e5a310c8ab8bf8aabb55dc06e8a852aba55caabdc3532519557606e8a7f2aba55e68ae872d151955de06e8a68aaeb0da4760557381ba283aaa2c6311daa52e4aa2557187a2037c609556f902e1f240c1556d901a51caab5d15717ed492eab4954b24964a4aab4c54906aa18dcaa59567a2961d5aab1c09f018a558aab2d15714d1557627d9395105a431c406955d0dfa1e1c33386791502037c9a8556382f20d5452a556185122952aafc5e10bce2f3aaaec36106f247ec546555b8b061972aacc8270e0d) (ReplayFast.packedGroup 6 0x5a961b294a0923b150427a891cad4715e42e286e30e3d4fe629c93f8ad430d1494f569f886e4ea2b4ec45b0d0957fe2dc94e9066a4dfc35787d52bfd5a6e2dc94e89f731bc47dc8fd0ad33071c0e182f495db2bfc1b48ad321722bb2af0c59b2bc15a5e0b4874306f60ceab4ac21f0c0957d620495f508955a4e6bc8f8507ca3dfab48c5a90cb55a3e7b98f2f2d1b09cc78f568bab8214cab44c5e30d295a1e0e381c5067d304e06d8c12ad0b243c06e897698b31b2c62c438785aa0e1ab3ed0a52cf95a0e04b80ee9fc73f8c05d568187ca4e6ab3fc5e513dd556e2bc955aacfb257c365897c91df1ba447754cb8332532ab3dc36702be1cb41a690b309a641dab3cc0ad1b0d414630286030dea4142b3bcf571e0607bc78f54f9819a155404654c3a9863e1a9e7cf750e0a3dba722c737279d2136722884d29f13ba61698ee8aceb0af47764f419e820adc1668eea9e833bc41608f40ace70854883567186d63e42b37d3610ed100c61b78030a937008c80d949aa287150c8a1566dab3e17ba81cc02927d640e47c7562f842258bab35c259278d59a601c821d296f0434a5b47298e5253729b1c5a3048a4ae291ac1ab26c5489e33880db244e1dd2894c669225248d2a93c80d218e549a83cc6e920f1599e18686f505f12fae31b863117d556e62a483552b7159961b49116acc70da4b30cf5b1ed20b141638f0529d23962b2fc1431cad59761b583a0acb706c41d05659841a4feab2bc3552a9542663969098acab0e4c7b453f98ce210249fc565386f6474a41ac3651069445e27d9116ab1356241c55299898a4a62b28c0df036a37d291bc367246d593e90985948f13117c3c4564d80ca079ab25c6f1248d592637895e4a4530c0c1c744cd8fce133443890c7098a48a2b23c66b0aad171e3b587210e46171c40056459ee23c0c11c8f2eac87153c32896418e7a0d6c3b655338f6a2034a99516f86ce155c8b7464d8c9a1652b1fc54b2056536ab1ec5a90e411ece1d187b2ac77172c4295639ac72387c75e82cf1d4d58e6b1c8e1d0592389ab1cc2c705aa3aba523ca47152158de1fc83c4ac6b18242d582dd0d5e180c97b85010dc158ce119865eac631aa41f88608a03f1374173901e8e530b9c394562f84b20742b16c087280b18440df501fa03e07a403184eea0b31a9482c4db584c250126d8c011001201e26d6c011001201d238ecdb11b6a091c11e8dac87ff1c741ff8608ac573afc1c88ec0ac5314c40d2559786ea00c23c8c05526e913260b2819c82df18c420485490cd21cb42ad83d12182496440784c9100e42a43c8842302de1d5aa83c80d1fb2057cacb54718a8e410ca258135075a541c0b94dc181be0d8c0c38dc128e1589eb1382cb057e3d12b13ce4d0566390ab12ce29057e3a92b11d61d24de1252b10d6212c4638d415d8eeeac470b4415c8e42ac433c0c72b82bf1e91587e6b983e51ed55876284850709291c4e2d587130db9586e2088460ac33004c00c80eeac2f05f42e880f127421a143418be50af61cfab0ac41d26bd584ea629058ac2319a4b01560f8a6e14e429e8b3ca6931b2c9a4520982be48242b6560d8f6e20bc2b6520b89f6482a86ac15f21a9582e0579609a5162c5658a80fea10f421c821519b86f605a49208faf09da487c0d240018b360f94000919b076141e627d85e10ad241e43835607807654be2d781d4a5cb127c24c8146a25344a422751558aa64ed48aa87669eab013c01380f900d93d1e8bf813d10461efc0b94f4386f605a43a185632a5d3c0622f92e49ddb3c047768f47058a3d0a780d6071e020acc7aa560785620ae477b48838e5a0d9c0af834d0f8e0e2c2698882ac0b13ec1145603901a431c9155463826a518ab00d0c7101a19c4a93d5270ee957fe371942d0db957f602c820700f538b671682c31ded39ce73c8e15094639ca95fc5d5257d57ee39b90dcabf30c1453b5595901a3f64aca528b8a7215b22acc5590a724a2aafbc40901b61134afad1931f3d57ce2a987370ecd52d6a5a8aa6abe339947b382cb1e2104b6096813eabdf126424e86e2abdb0d948f055d587020f9a915c44f089a133c915559d8de23f4429086a30f0150563389414aadf567441695d52add1df60c4818709a2134c28a851708a244a43be55eba3d64ecc41692b0abd303640af81830f8a579e3d68f9eabcb1d0c3c0420585c20812af1c0270b321074af0c3e50761392e12a949e840b08140f14e459c8a392c1698e2cabbf04f41a78d8cabbb154c36a90f0a137131484d55db8c3640faaecc53d0ad5536617a85850df25362958c189030e131c958559d901a3f64ace53b38f8a4ecc40984c3089d55be2b682290a1655baa64c53b0ad948f68f5882d24793f9e36b85031fcd43161ac90c4a4fb1be493e442f885e5322988c4f5262123c608288f0a78b12649e2539f803e4e7a7d6c53b1f594a3e27e928ea17f4e4c85f55d7881a189aa5dc5032975574635786e2ab3720b4a3fc36928fd52ee36a9080a6330da43359318a8ff3f64a3f95d0a47b0364acd82290a1e142c2618187247a52eaab7c4c72add51fe06b947eabab143c2b6556f81b255bc226527181b2566c2b68361105a1e247ec880d0cce49c2ae9c20d0545566e2b691eb105950e606f959a90f3036427c856907a220b49d8880d10f14bce97987e89107))) (q (ReplayFast.packedGroup 6 0x35f280cd3a32641402680492be9cff057c06b8e7e9d9f0034a4194da830b057c946906d03093b2e37a84ee9d5b3edc40d4337866e0cfa750c67108a138662a08e189d0b3a140fe8e669d331bcc2f887269d2b15941b681690a664b8419d4e938e7240649974e8f9d3a44ac7534e8d86b259720c5c18b09a24aca744c02b2bc139fe0568fda9cd3005c010815b28c1386627a84a89c2f0b84a014deb807205126f4c2dd2cdd368e0f294030ba61e1a6cfd3bf27a21da26cbc1ab217135769e893a5039d25862a389609aa3469c81e4d438ce257da608c5a90d3219723cbc615182100963cb8e7b004a366476440259aa208fc3cb82331c3200946a18e7b042259cc8018da29a871e5c73d80251aa208fc119806f1b463aac02093211d9e350c74682b71d41350e119804126423b3c75582cf1c4501be1199672804b38646a8823f0f2e08cc01283e107ca35740378d970422400c0e7803b1a85365e6ca8d4d073204748864d5d9aba36546a6811d007e031c94b8db11bd209c47474d5d808a59ac6a1811d1a931ffc063406f804a0f9470c879700de3854b358d4880df1e5c73d802507ca3864314806f1aba59ac1678d529abb59ac6ae4025804a38646a88e99047e08cc8018d971b3e0e4414d829d022a35f413c86a31b4d365e137827704ea365c6d393d91af9351e08b80cc804b354411f8797046637ac012802b1d1e351c6ca8d4d022e4a5c1388de89a8f3a3c11f821304e2351a6f5ce690b82354411f82331bd608441018e811b2e01049908e89059e0adc70b8e7f1d1b04bc09f4deb8f2e354411f8e691bd61704747804f03da16841198d952e060ec420b93d29bd739ec2e082330406365c7468dea9cd33a5473481ed0b42354411f82331d32080c7498d971bd617bc020808b0212211406587f71d953a663cb8e7a9d2b07b42d08d51047e1e5c11982711d2a211442387f70f360ec420b8e8f009e01b407b8e99040603346ca4e99819a365a74ac1ed0b4208cc2f78e7b1d2708441018e811b2e1c1402093211d113a3e7478d4f04063532747c20b0426399a734c1ed1aa208fc3cb82711cd2351c1098e7a9a8f08cc6a68d431a8e3a360208d589cd339a473ed707108539a62d085ed0c6a5784b8387f49c33354411e8ebe9b3308cc8eb4d518f2e39a41198d5123ae3a4a6a8c6290f2e39a4b848e1903da084410a8e950b32080c73e85c11aa20f941d68e8f046601bc74c970d0e0a011475685ef1b3221143fb905c9c331e5c73482331c3259cc74a4e198f2e39a411995872e1235443cb8e6904663f7c7498e1927863664af187f52002073c00593d103a23a642be970d05863a3415782db1cfa5c3e02885c103f206f2b86ce19059e3a3a82ec02b07ca0eccaf084a1082e051c00c905cae1700ec0e757098f2e39a4b82c233278d443610e829a9f2700440634ecb882e0ec2743c20d2219368610f8719063535660458f928f2f08e474d406f84664f442dc932125be07b40128049007636846ac967304065c147698ecb1d0e1704028806f0f2e5c1e80093eaae0b08fc7498e951cfa0f94af180512e071ff43ce806e9b4307b41198da51b42350cb3982030b42368c6cb83e52e031704028806f0f321e743fb87e5076218d42f656f5adea36746cc823d1b495bfe2518ec8a0ab1a9482a56fd843a0c6a6accd59047e3542a20c03b28815bee74d82371cf536d61cc821f1b693a46b7d8e6904823a42b7dc23b046e39ba761c58b0dc53ab611993231096165c2da8eac967b3b0c59e566dacda02bc0588982acdb26440558a129d8702bc4ca4ead846659cc01380451d5a073c0f682032cda08fc7658ec31da63a1c2e080510bde211442387f70f360ec4057806cacdb3a5c74a8e931cfa578c1f285c12cd95be63b094bd0cc527ce4f980ab015e2d0ab7bc2110e413b4e76583e51d853ab61198ed3008a212c2d785b5039e08447564ed3808a08cc11f8e99109616bc0e78e9504221c147474ead9da63ab476556f5adea3a5c11d8eb8adeb091c11f8e90ade73b64b78ced10e0a3ac2b77c6c3136927ce4f980b113655bb62c58662add708cc066407787c201daaa6c0d902be02ac07f87a90f5656543db954cadd302ac6e556e782be4aaab72c15f069a14f4a3d56e39fbe12fab70c1a921715b7e1b38556a4571f2444787c510260364334922aadbb5abc7d59110a5ab142437a830f25a95b6e2d383b325934b240e656d980be03bab68d6d126214e9602493a4adaf0d749a545c98932140c18684ef05fa1c9c2e485fd10a55b568fe84eea40719c490147e38fc6205aaa7d54f07191f1e0af87c70716134c3f387e9218e1edc8c08776a64b15241aa9324887f154c24c84bd0daa3b943b38047087e4b12b69c1b307cd5b4640c880d25115b3e3789240ad9b06b47e856cb835a40f28ddd1bb0ead10963dd87bf101222043ab87530a261092a83c1690a6548861989220a5a702b4a8387a925a55b26368873d1f220ce2b63c1b91d7d5b1620b8494ad87004406456c183564382b5fc547015a3ec2b00c72d2c015af62a985329f5b057c7d656bba2962122b5ccfd925815ade262856aad6b19c476b56b38aaa1964b2056b181b6580ab57c0d72ae55ab619a833b02d640eab55c305071d5aa658a856c92c3057c0568960ad4f541c3da539981564e62955c3632555) (q (ReplayFast.packedGroup 6 0x54d26c8d75d12b5241e483943909f25644bae8d90a873121cb2493d7aeba253a483c487120d060624388bb0cce0604483c9092b22241a0c0c4870302252427c88bb0b1a161c6c887730d1136464ad86f10e8650e238ece372dbe20b20c0c8bb0b1a161c0c090970d11060633395910a72102424381812eb624ca0c0d59111cd03ee0a088cd1176224438e93d701f6036c0c0866711763644378924106c257ac484891326a249dca644d918cce22ecab789091226245443cc72d1b2106060c089132c925d744c04181ad620604b248914830314ecb24895b2d7e48f44988427129e13e443c81812b315afe4a2836324795ac6bae872d121219c46c8c53908123644a938775105a5ada07dd3d71122159c45d83a70752123428485fb080a01a406d87492d622424488853909e623742b580ad10721ec407d56b1874e3b943a496b12e5a4b4c4a856b19f3220e43d88100a7af159c248471d8282159c24888cd02825d3c1d38ee51122592cbb088bb07521c74b98895b11fe3e644178839100e1ec4b5f94270a1217ec202806927ad1c76466974f02820e9c772960f112222ec2b6882d0e3a5ac2ba7c8cd02825d84ba7892eaec7592c4a257619176592cba789252c0224c2bafc5090809580629d856d2c0220b2baec0df0ce20da49d9877caeb7057c6e05753837242e26dcc5391b7145d68ba84cf2d49050646681412ea622420a0c8cd0756126cbac88a5118213cc0a0944d237a234a6f3d0b91161050645d97591182003c0108141114a5d4c2b3801d002e03b445381b101b204f46f3474b8e964602baac34525195d4e45d85672eaa5cbcba9856d105a5d6c46d557381be55cabadc67106d2155aba9d753114d5d661d3800f004204fcbabc55128595d562c3858d0e8649fc2408682aea722ec2c685872ea6592c34490b92d6a24c2ba9c58d0b0e1204ba986f10d0643aaba9c48111760eac24d944d2ea6044c8af892eaea75d4c2b3972f0ada20b446588b1256649b2ba9c9312ea3044c8af57458d065d1291ac16924695d3e00e80172e9b03bc8af574b8d822572ba4c0df1c212436007801d082e032444e88f71176005c0d880ed1afa2432ba3c9690d8226029fcd43d1be525664b9895927f22602ba2c66d1be55d0e4ba974188ee2a9ab9fc1a908fe40f4a134df19d9a37c433480d911415ceeb9d90e0ae7b3c346f082371e75384e06c8e129a0308e4680528588120f44942573b89b64e848df5739a8464c8ca2553b18ace06ca8d7c755215246ba7e0c0db02013bde2798fc09c830f449d84e2d9dee390415b82c11c591c7633888ba8393072438e4ee99dda5ce47748f40ae733bb41648f40ae6f0b2c74e4911874e003c010801d002e242c7728910ae5f5cdc47b85490a865cbab9bc53b2e6d35f606c8d7ca86350dca1857378a7a14dcb965735900641a2b99c54f0a0e46a2851d0a31da15cc61d389691dca2602b97c3a712e63b944ae572d874e003c010801d002e01cc77288fcae570df48e957298a9e4ba2b90c6f52e414ba639e92e8a8c3140c37a9460ae4f06cc06e5725a2ae491c73452e98aca05a4974572386b21cf41d3800f0b2200842bf876b027e508c3705445835615d277bce41288a0ad415f8ef6ae43157c2839460ac0f0c3474652cd8436581a6f4c1a71bd1372637a8dc89fbb0e9c0078021027e508a6e4c56502ae51826dec36925991496295852509dd18ee30685a30c763f749b94daf9b5e36f411c8dc8962b2c542b5543f8a4650fa60ac73d18295c7e3368c2ea49f0574927571da6ee4a5ab8dc25927a15c662a990deae2f0d641ab8660ae2b046c06649f5816202ac4fa57138a0e1c7ab88c5b92ba15c361249440842f085ca4b5709805e02eab53d4970e3d10864048420acdf01fca6455eda72a13148fc54158cd23b5a17bc4fd05ed4c0e98182310b160aba358c6b1055d37a60b4873d22060db41ac81a107420ce46f4833aa6f719a4a9351a39116204c944443f8e7a10fa433d11310ce431caf6502b94a64dec8d14fa58e6e3e927facff5205601d29e9c1431c994e461e886692722488a388c6e9060a1c429bdca6527a65a9cb3789891416505452a8d9706d643145128a59019a0da49bd54158dd20c14a0a847114b55a9e244966f94162984b378a550dd257b444787f106ca3ecab37ca612cde11cc6cb847f14b6289452c94d581be5352b37c6e914162624530866b28ee29546cb8a2506d2057c3bd95e99f565aba9e9ca652bd24f4aafac15f068a44029e9ca63215a4f4c1c094bb02914f4e53190ad141612e40d794ab27a62982af4ca6514c6578609290aca957141ca2ac6f50bfa0c3c39353d3a7a6457a98fc365263d4f4e335868b0ee64f4ca2a4f77ad3a3ddaa2ac11505414f4e0d593a5ad3a3b5a388c3450e214bbe37c82ab05f13ab6756928a9f6f02b49458fb702e542eeb6f90baa3ff0f4433695030ee347fc8ba47338d261ccc39a8770a5c3431c40692bf8cd2515283bc15f068a41da959c0d322bd473606c95e909a257d288fc367223d469e318872d2b8619a48add52710e9447e334922b01b21df2584d13f0ef1295e52b911f08ee2c0428290e1161211dc2418661239a2c1a88fc47714b21214066911f131144ae3188f88a217442c870510d87a219a406c92ef25a141b6b53915aa0bb0df4a554d7d815a) (ReplayFast.packedGroup 6 0x57403881872c8640ac0a0889b11321024aae83d12a6524be0559448830f029424480f480e3120c23e88eb11ce01c4244889280e3223c0ae800f0042007400b80d92576205c3e48071030e455c1b388fe830310246e040f5803a22240bf801701ea0e0407d88bb2da60e040bf9650814b1cf444480fb117606046be8931006224bc4b5893d11f2029429e889f24e21bf453a492f926200c46be8181111203ec45d83e7125e24ec44b956f0cce54e4490492f926200c46be888902fe060407d858d07ce005c00e80ed1176161c49780d92e8924be44488bb113a24bc4494931830216342c3867f111205fc45d801d002e03d4a1e89309afb06046f38d7d01f6153c3819723116935f644480fb117635f41c088f911fe0f9c88f88929afb16342c3867f111205fc07d88bb003a005c6be95d501da227c06c93f89afb22241c0858d0b0e19fc2b3817f01f622ec007801d002e0f9c0768df108ee032471288a11afa5d0a712c669126137c61c083e70e0653d46f885e1129e447c44c4de7ae76060649488cb0b1a161c33f81811c4a379c44480fb1176445c334897511fe3de423b848512b647344504f79911205fc07d870311760e9c00e801729ea253c2f08f79225603b445080d91c1944ae23f8fdd284d445e88b897502fe443438194f52366253a88bc6e906ce4d0c446908301be1df20c0ce251bce03ec45d858d0b0e24f449d8f8d128a19fc3348180a21b12140d74181927a1c0c0c0893329ea46ca0c0c8e5001e007423b8485126a03240c088969f1b455c4904f7ba2ae29d2712ce251bce222445d8f7b22ae248449788e29ef722ec4448945125e23fa712c8892eba22ea6f9c0ab01fd379e2c68587006219fc46588db117619a4444817f003a005cba4811301d924be29e80df06c64352444c92f11122322453c0db1c112226453801d002e22c485c888922bd25667c689591efd25462769246911306a40774811902222249c8492f914e25444974db9a9ee04fc2604d91874e003c010813f29ee12fa4a8c01d002e379c0d3974d116124be453892911b625444c080fb117624bc4169145107e23f2497d0c71b22242448a892e9b23159c0dc8de69303154c974497b86ca445a4a8c92901f61c0c45d800f0b1a1644010801d0b0e15fc00b89510db6236c4c08d9111fa25ec0394d918dd220fc41690c70ef719c41b2877a930322ec07d892912a2236c2c887030afe1b6c2c68587127225044bdc6c10d1219c47c6495181f613ec1d5849b289a254449a88e512f624e24a8c3ab0936513449480fb1302364447592fb12a1364607d86e92d4a22ea4c0c3ab0936513427d896912b623fc4bdd1db275925662518e62929306e49b64929a2ae22c248ac6712449244e2c685870d0652420c0c0ad1bc503ee07d88a7119a244c283855f0302245449489450de25c92494c8cd212e236c48ac913122a15c4494492b855e451a494c01d1252005c07d80ed0ee622ec33888bb125624c606f8df2925716342c386889253244c4948773117616342c381ad091219fcb5a4915922a24a60c088b4922b229448988cd122a5b344484915801e244c466801701f60074b6680ed1176036448a80c92cf222e248ac8bb02be244c466847d08ee232c45b910d02965c84458418183022446458915711b50606466891301f6060448a88cb09120e0448888d2922b244c46688b111761cb41b3972102964842488c1af2159060645d836712262334458972102960604ada488f8abe0eac24d854f247506063e287c91026223c95f41418692553207dc0fb028224440c083812ea624a2488c8cd0a0e372445841818282233448981810a0e37244904181803a005c0779234828303ec4668141030224ec0b481a721a624a20c0c47f03022444bb181a9215a15fc2c6847f0912196c45d83a70b0e43b433f897b13021214b9f866d0c623dea488c95b21da24d20c0c5071b9211fc45d8925035242b428384891b921214495892f11c605bc491414181f6233445d81410302245448885071b9242b4244892b125e238c2a2834d234d244648a80fb122124560d4891381f623220c0c181035223220c0c181122342e449441818a0e11fc6e48924828303ec4668141030225d44ad89018a9a06a47e8414182820606b2588cc8283105c07d88cd117616342c3857f12ea12240d4897b0cfe42b44c0865b0cda44aa07dc8cd01f606040a0890112135d4485c4901ac9624c20a0c8cd028203ec0c08901117614e433889072d4a52841b0890901a6243eb0195cc9213457c9b681a71241241e29c84c5099e563c2b549019202592c4ad49019176241c4aa8487129224244808934921338dc416880d218e19c41b291392279241e45d8901126a19a43b98365120e15b4492882d22be034cb0149078ace14d4286853b25d22562480c1a7217224920c0c0fb028223340c08901120e22ecbae93a112b654e44924907919a050407d8181120e24249d0953914e9242645d8901120e5d744bd4907917614e44808e250ad92406010800f002e0074480858d0b0e243c45d8909120e24143419539122a36e433489111f3220b44069174920f243c45d830d06d6425c48a8db912260d6409283a0830303ec0a088cd117606044838d912c9219c448a4d91917623340a080fb0302592424393d709f236449d6882d101a))))) (q (q (q (ReplayFast.packedGroup 6 0x9bc7455365861a4d9484053cb8b5a16ac86f5169a2d21d5a9d8c27f1e3d4e86378850728ae4d962d58726a6874d0c78d535389fe4132979d2f3071d46ae2a4872b0a421edc854817723561d529a5c0452a5d3c7613882791e394d0e0ff8edaa667402417e5299871242cc94c87eea57b050c95e531785920b1c42f52e9832a044c0da52d98b5a58da90bc3fb242d4afe28e852b0ed94aee6658d37094634aa95bc1c5093a126c30d85b50b294ad63a68d3e9f4349f43e5469b8d363e8293ec7d72809086610c952ea4eb126426f84d7080a10dc93c52718932127c35d523b85b20cea908c59d03e617042f6520b87c201f2904c119037147ae34e91e58c2a1a0a8edc20b27f944e63b09138a39b126424f8deaa373126424f93bca367135ca5351a79fde5a6c86f5195a0e646e4424517582be1cb4b6e51398b6257ba898c5790af61a02895c017003a03aa839c4f522613d06acd8f989ddb213418e8e2c88bb158426f845d0a651de61c690730ef12136426912b27aa38bc1668e549dd33ba47a08eec9dd359d4774504b8d02418c825440b88161252895c84d27aa0b141648e32a2530e5c0888195035d1e363c6884ea23f14cc39e8ffe8b87170c81c432f8a9a153c7d0432d865e0cb27dac2290a763ed288bc16925b1442e29d84fb262e489286ac6c12a8142961f283b2a133022c085845b2db141b63519352899b0d9c266501f89da407a000c02b0001404629e9208a01b070cb0b4d858a823612460c03511813f9e0bf93b09fab00d4b6d4f7989fe58fa6bec5551af93bde29c8ef6876b169c1da4edd84aa4042763c1ab22153b0e3789712982318546084e6982165a7a688c03b2bf9083e1078d108e271aac38949758e8a25d206ec74901b93896a2180709c2711cc03842178076085a601c25b285d09a61348c028c4b026c3124e0f8aa23f9a6f8c47500e1379e23280708ab7214c2c1903e83c35a640f045118ab614426e0c4f72569361e06d94749b0b13dc9994d7d86b24792634c4fd2329316606d947898a305b47ea49758df255fa461c305118525762a7934a9297152ca914931808a04fa1dac035076924be2a3892f0a2a144cab3881a925f151c056842318d2202428b887d0ead24a605685450f6e42a440d81730a2e04d484349218f521eb47ec88332561246e0af9398922701fc2b64911806e4a5a486c74524f9236e9e896e29197184404387f50fae06fa460c5a726ca073245dcf831e1a07fc6bb48b9857e0b0c78848b78aa25692450cd6f03e23be244ec5650a66138c0cf489b8af63b0a44cd3cb1c69223e0e28009003a02540d148898d863162380c5a326e51a2615f97368ab314f486a4505a22a13b487544cb86da03949b6418786ca426207dc349071503d620e8f6a814b13cc8064071917603ec4448071114a057c05280f5107e20b47ec8187028225020c3c0fb114a22ec44480a501ea20fc4168fd902be061c0a08920830f22ec07d8889114a029407a883f105a3f648ab81872b7e25120c3c15f0283037c62840f580e2234c05288b501f6222403888a501ea22c48ab88db214a1f0a07ac0fb1112229403880a501ea0e9ca2586b70f86244207ac17f2e4e24ea052c8bb111201c405289291192234cadf88da81db5d2c4b940a580e203ec38185910afe029436d96cb0b2201c42bf80fb0e0602941d386db284604d435b8889114a22ec07a8913114a22240af807101f622ec07684770282226444f88a109fa178440886e92ab1050646d88cb11a60364894922b09a24b42076c8a5111203b445d40f5874e508c09a847d01db057c448906d1171029603888d3117603ec4448071014a03d400b817f003a120c24280ed0afe1b040a0949108ee3e84709889f21ee226a0a0c14101f62224052817f0e0614142af85910b0e1c04734414181f622ec44480a501ea005c0bf801d09061214076858d0b0e453433f88db0d82224406c8e0f0cd2232a07ac3a728962302052c8a500e203ec45d88b7074e512c05290a5117211f438194f5119617847c340a5874e512c99e90a511820e9c1d792b71d8e02b40d6889080e3222445d807101ea061c0a080f500e2029439e888901f622ec3448481111e0d6401884cb12a625d448d86512dae1da42a986b712ba19c424394ff1295132e45d80fb1112029403880f50d12223c29e84fb006212040af856b105a037cbae920b255e256c2658558911f120449d893509f610249d6882d101a037c93a920a8d1322240af814101ea01c407d88bb0d1224c4b598a548d1322240af80a501f622ec01890c50d1213ec29e856b105a223cacc91eb06d2256a447c0312eba2282344c00f003a029486280c90062005c444817f01da03d445d858d0b0e254c44e897501b202b434486711b09050607a8071014a22240bf80fb1176007400b8233028203b44479431125e24344a9492f925e057c27d853d2aee15aa498c93b126a225c27d9598911f223c47290c511d5223e0a08233001e007420b80cb112603640578d86830f239401888f72eba23fa0a0c299116903d60528489111205fc3a480a52c8640ac241847d0e7a153c03880fb1176007400b80ed01ea23941ac90f10eda3f7435b86291db903d6b2194370e9240ac23e892f01ea03646c340f58a9e1c0cb91889680e302943a48889117603d4447847d0906) (ReplayFast.packedGroup 6 0x1b0c8d74b9fa30e11f450b91870a9a2e7cb5983590e7a1db41c08149035a2654055834f174f10f46ea4b9f942e2adcb989187035a26540d59737175a141c23b8465173e2e9c1e88b85061a1bd439385d918255cde5389187157645340d6899522ea2af2b98ca71142e461c0d58a311576057c8a681ad132a5abc55e572790ea431ca85572582be5abeb578fab2a155c8e35b9530a84357a48f0496f8cd225ba8c3c4170d922ad24b7d5b912de5082081c173230e040ab90c3971ed15c4e2a495b922964e62b72c5e12dc70f44609478989f61e22b14c78310a658a24b4c53d0ad9156e2ad82fc92cf25a44b38022adbf037c37256dd86e65b3a326c6450c995ade1a2836507161f9c3f790c700fe5adc8f056ab868a5aaa8bec83f068a45f2a69c35b29a55b6e1b29590acdf16bc2dc8724ac8f0d8c8414c7ba20231eaaecc2c705aa4b728f1c46100e122feb37887e8d931b2450b48bd8ce2580a454c82f2bb11bae2bc88a90e411b265388a9d0d921baa3eec3632dc91bae2b391731506591c51885570dd62ada376c82d28fe2652375c345029e12044ca46c9953a29c48f196d903b32aecb2383532172069c4ca915f01a6055c1b588bd117e14f4396915d15721bd418682fd03b25b6c55b866b29925aa4416882f015602843ef90c721520a0c91c906f0eae1844a0286eb0dda1b243ee56dba1962a4471b882f215241bc35b92610e4217c442956d9957628c46de9647a2ae2af26dec53d1b79478eb2396b10a7a155c85c915f034e034c2b6899510721ec46f98d7d14b9155e3358a3106d2155c41695d9098e13148f192c0ad7f4e6428b95b8ad7b138c90656b9a3365a5ab5ac0ab02e55ac60188abcac8f431455b556d815655b2867c3692c8d1e26867822889d70dec3a1816909d613a426f8789241925464a89114aab31d0c78055278c663b52a6dc15f2d5d3c060b4856506f6491c7808faea1cb1adc2ec8ec2a1b719ac8b7508390e23db61a2838a9e0f057c1a290e49b9f131c84190da9b673c1c6e78efd048e36ca6e7c243048a373a783cddb1e0e09047b6480589fa1784aac8810883f19a439685450c621024a93880510ea107a638c66b0cda31c29d1c0090ffe536a8d3c3270c4a14ca5bbd3a3234e525c5bb56838a9a456222ec06109be14cc22e9682a5934b241da569f886e508a359c565055e57043599506a86350c4507560f9ae63c0c0ff8f6eaadf37547b8823f1e5d3c9e0f98f1e9deb583c2b54ee191860c0c5264daf9dc23c9c6d782371de9132e0d384caa33312649bb91989e8b55bc7a28eef059a3d3ab3cced905ae38a2ab7d56f1df20b047b351c98c96193c77290f5008e47249625675a93e4c843b45651800e0044067535980a217049ac563f8e7a0cf2b1bc5230679551eaa38a6cac4f4c040e950738a7e41cab0bc5530e721b443b555fd86b250ca77dc3691df539e61678e78abe31264b5e4fbb827a45fc7dd9286a033154c8eb90192e3157b62a984c0abd704f455e5045a032437a34cc6150d324112a1cd627287238d2ae6c0ab147956fe00c800b018d56ae35b92fca6ab00e409f4f59abe23bce77982cd059e38d2779ce4d05ae3be2723cf591c8e0b5c779522f8b724b7a87ec0ab1e8d3a161ce8ed48f0f425c1b78603200a1bec3c34e8185b60cd26a7cd4f1d0a3a026a7cd4f1d5607bc73a4d4f83e607dc7364d4d9a9a07cc6a74ea786da0e8274fc0551b5a03ba747c16906752f2633695f688274d541b5839117920a1c15e8e8f082648bcb1c4e8f857a59c4982857d29d243f215ec2bd1d1e3a7cad582c5059239acb4d8ea29d1f0acc15b82b1056a3af4737969b1c3d0af67538e9d1d1e0aec15e8e1d2d363abaad5ce9d1d3e0b1c70d4413ac72525cad540e781ce104a80ac58520294cee19a933b067556aead58ea71cde0b2c70f55abab5639b41688e1cab570b141638e14a1fb43f4ad582d3059239b2ad5ceaf058a39e2a69c73d274b1554ad54be390fe1ef40b94b7996f20da45f1535597920d5c1d04bc9a9a60a1c5e4935514a20da45115355a2ae425c18c4bc987260a3c143935526da42e453a8bc90cd64e92901c0db240556d62378682ab4b18c42115599835242b2919c82f2515202e05687bd101648cc40d559187161f9c3f790c700fe57b2ac7c365227e47eaabfc549015a18c4211881aaaa355441c255779b8e3bbc11b8f24aadf0acc15b8f10aacf08c4971816d0a653b866d7823f048a3b82780c4e11e0154262a99508aabb0c0c1c2475986221d6439051f58a9247d286bd44b21ae410aaa6c345027a55068a195359f764c4288bc37b222d043e02a845b021e54ba649c68d192554ce2d0802f076154be04a80eeaa4716740ff8f8ea9ff286c3368a14a9ef001c80554078af2501aa7ad1310f2d1ad636686b4a94f04249ba4e97804a369474b82371ced52862a89158a8eb140c27742e385c613ba807c5af042a181202ec05d201d51662d782150c05099e2da8267109546ee29e960d02e5108e28a85172376108a97fd45925fe13cc5605215a42a19742da8ee8a89313fc9c054438f6a131cb5c543d83ce49160039244a8733be415a8eeea68718247b74d65a6863592a1bc631186d077e0ef82fca86304f454147ff80121ffaa17d00905fd509e2ea82fea3a347442ca53f98a064f2c36b871ea7af)) (q (ReplayFast.packedGroup 6 0x2f9abb2d1bd2eca5d527bbc3771eee457a229cccf1cc614cc2298684aecb04f425081432b320e04150835b068a395a8c7d18f22bd5d56bb286912eaa2b2c27983650a860d14ac45765957e5d5634885432eca5da42798f99105e20e43db87f12ece28ec09e9754aed35d8456257658d225d84bb2576786ca0e3498b9588aecb0e0456283451f3220b4417880d0f6e29ec8a1915f2172145406981b9213e039455957639be619a4b0187a8ae9b2a9caa68a9a8f8f0d9c3e3564d89de1754b2655f78d9657da8dec6912e9a46f456486912e9a46f45689761868a04f4ac151bda37a48a61b2909aa37b0d348de951f09ea1fa454d922925aa2942b5ac3492d6a40aabaec54d04da111423b8fecad8702ac5f195b8aa3f04f4a8f552dad8621d284dc34d0a861b2c84d924282b305647e2901b2a595d6e0af9142ae9f0d14ac1c3652c52560c1c5574d94f25d14ba4c34d2e915d2e396834d2c515d26396962914e95d163488a7aa203057c8808abeadcf1f7456856df86ca3962b68c66b06ca1cb458456298cd60d9458455f786c621ca998c35b26615796a2d9116aa3f1b2c8fa418b8f060d840c554bfa4f23daa637c46508ee31bcb6f8c5690d713d4435434986920d3481553d384de36ea348d1570d2204f41c083172bf212849e94ebd88e22abc4a892950352199c4cd847d2bee2a8a1bed05d02ae0df437e8ebd0ba258a2a15cfa7055d43ae088916e9d7b1bf41be942a9c3f387c75a84a31d793ee67dc90eaa88717149ce9004a69b46fc324912ca52b0dec7d7516fa48e3ee61bd84ed241936c601b8db101913906b078a3c8d231a4472085071f72455c1a283812d9e0d848cf86b710e53ee63a1927f0cce11f423884832c9628ac5178fb9145945a60dc8eb09c8312840a186f10702491c0d9934c8283037c7208140a15742ac9ca4fdb868a21ca7dcc13d2da121ce0af9143288621ca7dac5851f691cfe39f927e8e97452c3a9469187021d2c8b486911332592c0d78a351fa2057c06b83630a9a3f6c0568aa08d23141c1c0964b035e16947dc8fd106c214842a6927f0cce45bc1a6838b0fce1a447ec8a2d2dce26428b7ca39133a39fc55251698e96592c8ab854314e613cc2b5882d1fb2262cb738a26a1cb036c84f5083a73a18127dac58b0d051d2eb25874a9717179434a474b8e962e2c1c08ef5836612840a1934c971711fca8f48358cda513a0c5c0df03151d2e3a59157144e455c0af8835090a5534535483582be474c1b08543210656023a5c74b106a3bd48ab8b8a9deb1bc41a68a3514665b3caf283610cce0e2c348c6310fd21fb4854885d28ca43943484ab98c6245a241ac83522ae29e241ac15f0a860d348ab8ab902ee29d41a68363071620d43f44ab986c61edca5f474b882e12842798ef510721fc43a583631ed9297627991bc8e97128420b84f31dea20bc85487b7147228d41a6863128ca1d2c41ad0a9100e18c441a94648e971d2c7da4835894625c2376cab9106a4464b9b86ed157a455c53846ed9462076494a8abb14ba06cc55a95d50dda20fa52eca312c8629741a4814f22de2654338847515515d0e3a49643205520d655c91192e6e5d0c55a86c9107e20b44068835157a29c48af953901a6199c33c935115515d0eba18abd06f611c44a88faf155206a4333847d132a57dc54e574386ca5d0c55d84892c86265452e8349015603ec3f387e9218e1edc90e85170a1a05e2ba1c34d2b1d5cfe33691ef81b647bab9dc15f28430da4a105737ae6e2ada886d10d231547a60b4873d0a9e157c1bd91251e023ebc27086fb08ca47a2b9bd119157229c48ab947715795b3633390eaa2330764541444d8d26215c42c880d2152446422656c3a18e061ab58c5e32309566e76a82631b51536e31a8a64a5af01fc94552d3ab364a2a8e7c757173f4b5c43a41d9942e07645cf8d9714e1447639e83590a9e2fae353876c973f28c45cf8a9d03b22fac2448483239e11c45544e49800e5b0a5f5c1d925a6365c53a8b9f153a536c4ca80ad25a607640d5836d1f3613747638beb06ae15d49bf824d1b512fae4ca8a9d015a19840668e4917d64472a6dc1d925a652b608a9234a5a707645cf8a9d25a6153c5188ab72d6252b44ca94d586d239faa56c4732d9a2aa4a6a8ab8a5a707645cf8abb14622adc969899522ea2af48a68a70a5a728c455b8a9d157618c42a392d3157a1cb4845888721520d4c3ab52d3956e2a7455d8631212e2ae4242828d0526290c33094aca39f26549698295148d16262c4858f0d05392633080cd239e40aa2adc6f11c9250920ecc1d9142d155e1b6873d06b205a419d915f02ae0c3437a828f0ab507665cf8a9d156a155c14c8995015a0764538915f01a658220eccb9f153a2ad40ec855705322654945882d1fb25ac4a6d8a308aaf2ad45cf8a9d156e155c53890b922be069c06989952e6302b4b044557956a07642ab96b0a90f521c24856d9824a3a320ecc1d914e154761a9892f8c6224ba0ecd51d03b22ad2a8eca712db22ad2992d0a90f6e595c28b9324a67b11848d7c51f0a5e1daa8c3c0b12a39304e39086ef0dc52e7e8c38b9f0a9a304c3a4873d06b211fc3b696b3132a10f48158da90156285a609ca17230e2e7c9318ab9230e2e7c23b933d08fa1534a458abb156e2af4548872d0bc21ba45d6c54906a6) (q (ReplayFast.packedGroup 6 0x4dc4ef413b9fba152c24c85070aca0e0453c86f502ae0ddcac2918f05fe4e0c36b8fc90baa0bf418782a2826f301c6a18c0a814f02842a58499000a141c2b2834d014e11f42418471026e1bd40ab837727f2402486b82fd0d6e0c0485b41378e5a11c4241847d06ca29b4535913d14dd0356b0c8fa6814f0014050834d0a96141c2b28381014e055c1bb82ff10924e0a053d749000902860508abb132a11f454e80ad069a29c4a55848300fa291c6a28d7304be0332050cabb000a5d2c55b4005a1a247e4b258ad1068a15240028acb08fa120c5538471153602b455994710d6e4a1440787b72152422440d40058a92592c46b88d511b2152c7ee849902d2141c2b2909b154e383c23b8a9b02c21f9c3f480a7101a1edc85491a5026a04dc09d90430d6e1b3c3a98755238e18bc31585170e561cbc2de81792d0621040508ab3000a035490c41618aca05a446b91ab071e0e2c180836114f6055c96a40a79fba235c2a4909b154e11dc24c854b1c1e46ac46a88d90a0e1f9c3f4880d0f6e42a48fa91a502e646040bb87570d6e167c35e80a70142058431590432892004c09584ef232a0f3c1ef8ab3089616f406a878ea5ab465499951f9ac96267a85ecea101f642f48fc5277ae9e29d28c7c1690aca463a85ed0bd070206e485c8a70a19343248d051f99d420e040dc90b914f23a848fc9745070206e4914d0b914e5212635b884911021fc448e4f97815a4a2c756882f0a2a201c7cb518f8dea463a8fccea123f1484e2ea91c6a3f3592c1c081b9217229ea8e3c4991c1e15448decfc92c9d46ae37990f51f92484a77acef526a1469624c8515080e46ac2995195a2b21d1c7e490f529f545ee1dd84bea13702b4ad2946a9d43426c750959909125b84ba48a789d43426c07d8ea122f5432635b8ffb86ca42ba750d0bd068a469429e8503093215947fd90c90dea055c1bb915f09de593406980e5079e0bf4180836507124a643f385130e5a20347508ab0a1930d94ac88a789ff7140c2b290c90dea055c1bb915f061e3fec0729194a1930d9453c872d215e58a435b8a750bfa4a6418087250dce15b486491f8a34b242453942ff8dea140c24c82ff05f1468637a830f20d542f64c090bca32b140c24c86f509de0c3c96a91a107bd42de42488810fe242da89ec671234644f28bdd17b153a2ad4538915f01ca2aa4483c671120e5a928bdc4170d92242460650fb835240f2868d64b157942f625e90a1a9060ee625e86d50aa612642b281690e7a10fc3b5876706b63ff48e483b885ff0bfc1878728a137592c4848a7a9deb49dc2b64eed84e23cba739c2711e3d10fe2b28169087d1a460928ed682073ff432e40fba1361d247398eed0d22040c09e83652ec23bd407d509b82062b349148eec9fb704d40b940fba0565ad48d280fa9ce739cc081899a9ce70d1409e8eed0f8e39ca77ad643158d39ce08186911ce6040c51b4e73adc229da348c3451ce61a441b284f30a865622348cef51ce6040c34896a1177d3bd61a28e731dda3e6441787b7105a431c1b28103070229dc8a190b922be145c0dc913d01ca2aba776c69102062b3a739c1031581391e29190fa90e7053c50244b9863e0c8417c4103a37a040c25c83812e663bd225cc4b9060246f408186911c8e39cc0af83671dda141c23e967b154a3f6c37a834510e6553435b91c715313f6e180967b14f13bb68de8103097239cc1b38301068a426c8688ac29ce728e452e9243146613d42418a2a9c8f28ec568834d2bed12e68de81030d2212841c091950e7a50d4b9981b30286428437a90cb09720d9c7ed86b72dbe45ec9988721220e17dc1e28e73059a3bb47234fdb86ce3f6a25cc3812e6606cc85086f5219612840a1873d217a1adcb6f917b26621c8425c91070bee0f1473981cb144542f685e8a32a143428453954358e7a29ec37a90cb1476057cba68a9b068a50d48bd5195a37a040c34896e7232a3e6441787b72d7628e4ba2c34d2db5465634891bd02065b9cba286f52eb6141c23e84830e461adc8ca815f0f862a64aa68aa4a32b150c51c8a2d232a28aabadca332eab220c56157458d2246f408196e7144e220c53c56e7ae8a2b14b738bc194ba2f02ba2c47d090628ec0af974cad770d14bad55479f5a29e2a9ac7c3158527c605889f0a40f0d6c14d513f848a367248ec36507151eee89f877a820746f4aa387bb08e2120c3a4848908fa590c1a4902b2cda481c8af94ab01a6040c48e80ff0f561edc09e96b4820759b4547899102062912903c47d205659b41a48a6d14d604f4a9a491d8a86263c4c984f5075e04f47d89207094d1eee8de9547091211f4348974522be52ac06987bb09060d1448e97652d76579e4c784f5248524761a28aa5151e1cb409e891c8f770d14553899f027a02b40b995e70f755d168de954709125d54ba25765933a2a6452780ad020701ac09e8102aeab11f4536834514f2262cb5dc13d0d9602b4b5d8172aa6b54d40b956df861e4982aa3d1bd2eaa1a4425097652ece050c8508377027a5b7a850c13d1f3220bc3db873d21421adc8bd9331068a551c0b95767870245cc5395765870245cc53d57558d220e04baa9765068a29e4561915f217204f47cc81b9105a20bc1b280e5218e1edc558918122795d96914975595a2297456251bda37a5d54bb290ad0702) (ReplayFast.packedGroup 6 0x1f0c2758c668f8700140b081810316055c030854b0abe1f0c2758c888f87151c3e1818b02ae01840b0854b0abe00143e3909b09d632123e3c18b02ae01840b0854b0abe00143e384eb8dfa13ac7e947c7a1f628123e1c18b00c205840028ebd159d062e0c08005159a00140c58aa286930d8c1a4418b8316058400287c306c60d2456347c3800a28da1a4c54915720e2c28b87e90f6e42a40bb946328c9062e030800503160d240a787c8869300143e1418b89120582030c34500c20604002818b0f8e1cb41a4962918c51f1e5de90db19050d262a3800506ca1cb455c8883177101861a28161030200141b2818b207a06a41c587e70fde431c1a4806118ca061c63143499406061c4ff40618a8e058403089631015062e0c08161091200145518acd13361cb42a38161015a24743f487b721523f6c8434181800a03ec376816109fe0d243e3818b068a06023eed1ad0b4906060b0847f0301062e1c081610f8e35441a484ff02c200141c0818a8f93455c5df418182c200141c081af0b4a06020c5cacf158e2a8c51b85a50e6e1bf40af81af03164cd23e3c349000a470c567434982c21f1c3e496b306911f263e3836502c211f40028ac7123a1f9c9708465155d1f1e3e38345000a1f2486d8a368f930e040b08d51000a2b1a3e3c7c702c213fc0b0854f000a266c0d485748f8f1f1c1a28005158e2474b1487e90f6e145c40d8aa280c30014ac18c63015a01840b947c782c200142388489155e266c0028d4315451f0e8ab8a0480c31edc030478f8ce247ba3bbc44701b654a2397c5610dfe53ea35ec671121d1ad622e840d0db23ea222cc45909dd19de3388ef4830321cc5df4161800a19dc0b08ac1146e2b3c29e818082c300145608677159e159407d86ed093205841c081690d6a154c39e8533068a1af4531835b0cea42e41bb915f03720cec07284810c491af61b2853d000a0e2cac487e70fd2131486387b70f761ddc557851708ce552c55146b5800a19dc5678365158214f4566834d0e5a42bc94c8a77056e0b3416783771e963c1472c82a9126119de8ab8675800a29da317c3a90756478a0b0c161000a18bc29e87dd146d18be0028ac08c4f1b643434161800a0e040b081b9217229da0b0c1610c4e14f40028acf2d6e2b1a313c0050e862f9453b4161800a242460b40158de2189c3678674800b03ec002801502c2141c1c08d512e661af435a86f50c5e1c8c35b8677146118be3178a308d7b0e046a88abd22ae1ad233ac6752c911ad61c08d5114e119de3e18aba8c5f0c04b3d8aba8c57410ca2580470a0e40f438f81af08fe4772225cfc9066e16521e7d01b238d058600a8161000a0e042a58be71fa1058600a800501f60f3c85681610a9e0e040d7910d08fe11cc54e8a31156e455c55e836715222aa41e890c124be205c26987c925810f3e07d800502c20d141e7815f22ae112c63d8c788897220c55e43cf97562ebc1a691572da22ec20b0c0fb14e1005600a8161079e3b941d385030daa45e42a99109097a520c8e4873d22a90f3e00280fb14622ad429e8a71070206cc0a19157068a2af41b384cd1d7e3b047148389063a0ad47524161802a001407d8161079e18ac2258a3522ae0d1425e81352b0628ea315c3cf0c56455c25e8135068a1f1c562462b897a04d41a28bb322ae560c5db43cf8c561af41e7462b879e14f41a2856d10721fc48ab891d17610f3e639915718ee57d45d44161800a005407d81610c560f3c225c53d097a04d41a2960d25190f3e22583cf171918ae1e78c1b089712f409a9276879f3b941d384bd0daa154c28186f123a64a0439b95f327f21c7c3b5861520fe0c7435a94830b29058660686bd1709005600280fb002a05841e78f07000a28e4002801502c218ac8ab83452db628ea1e7c62b22ae0f3c4ce8fad133d0f3e31583cf22ae14f41a289c313821cb4317844b137118be4e090c913850f3e1e7862b9466455c78389fd110627ea0b0c005068a289c0af8a730a7a18ba00ac00502c2005439746278a061b5c2fb871e88eb189caeb851f21de439a0a0c0710ac2518200ac0150cee1e3c0a084750a7a18ac7d68367099a4544527462b88ea14f40af83450c56294223ad755158905068d086b7108214f40a0818186ce13347b641418a7a057c0a0847b08de2a9c0c08ab28283057c54d84f9028211d45594841aa6a2b123c7c015068a1e3c5198a3b147214f4396844b14451e3e00a867723421adc5198a3b14720d147fd4677944e29ccaa38a7a802b455c1c096490cee19e46f886f10ac6140c24c919f0d9e1b5c33a8015003e056c277848707bd1d5e19a933f06751a3e347920110b2144c879472f800a1cbc3ab853d0f1e1f760af96468f1f28e41a28a352da228ea3abca33068a4404562472f800a56042cf86bd82be14f4b23462f86c651ea2cfd157144d0bfe281855121d24e049c1812b05fd061694681850f6e167a315c36310e255722cfc4c71151112e18183652531058607d800502c20f3e51887dd1575058607d8ab4826f0d348fa400581f63a8485e8005026e04ee25e8fdd214104de5388381026e590ca55829a826f29c48e18abd156e029e1b2866b1eed001607d8ea1000a42f2050c4991fe901863f4891c800b028400280a7027611f42418471026e1bd40ab915f1fa601849d180ee826f)))) (q (q (ReplayFast.packedGroup 6 0x50123eec1b51d611c262f187088f770424704474b815627c23a2c0cd0aa24f122cfc59f14751ad639695b880c343ac4a840058e9600141c086b503661d1403095d5000a3c1c4cb474b8d6a0014519874590e620e43f896ab00c11ad6002838122e601848be800514e519d653583af14d90e16af4921c868b209c40841378bc204da17bc0cd1ba9062e5218a4a812f18cc3a587c8800b018404b80050dda45fc41187f12d5505861a68d9c826f19a434a8857101a431c9c840fb8e7a37546db87611bc208e48d38dc2814f4a0c19d4097814e152c1c0910d012e029c242818b00c2152c27f955928ee01841828345154e03ec4cf4097814e12140c5809713322a8405685470a96556456580610dd20c141a282f6814f029c09b87730cea51dc0304137814e058409b84ff070a04942d241959ef62b2a0b0c061060a04dc27f8381035e169435a40a78316025c03080a7032a058498f96e114d5058603086e908e62a8454a81611559065609b84ff035216942398061012e2a9c54d8acb23fe2aca053c18b1d9e025c09b8fdd09fe152c24c80a70e6e1694079848f21ae1b4496387810f0a13a4896818f032a2152053c0a700c251dc1c240a7870a062c04b84ff0a962a844cc8061060a0d141b280a6870b01841828345012e0e120c5c4770e8a062c1c084ff026e1f7423f87ba8ceb025c51a867515951eee4c28675133d1d160308305000a01842a58137012e062c23f83811332263c2f08745133e3e948e183171ec11d163748866831713fc1c080f7031606bc87081368d6b025c1a287450cea0e1654d83851595062e0c5815701ee04dc7ee84ff0a9612642af81690e7a457c1bb8975289a5a1c35a87c6831703dc1c0818b035e499409b418b800a0e0418b8061060a04dc3a48499289a5acc21696e92055025e0308305070204dc6a8818b091211f42418fdd1d9e252c04b441586ca375a04bc15708e213fc23e854b09061d2424c855f02d21cf4b21915f06ee25d429993b52056406404b87bb0c4a10542c186191b5e0b7c95484ee831701841828137070200140c549c380d629424a5c4ff0a964ddc06487ff1295062e27f854b08e243846a8847d0e9212642af81690e7a590c29983172e2a40ac80c8625031527060f8903893730e0477049638b32324a083c107252d247637a93649237166c85248dbab0e236a488c11520d92366271901e91ab00a4a9148a9883a54ca441c1051221081602f820490ef07645914873907e0182002c703000921c608a91408b931bd42e444258a8a1092424c7192c6921062b094ca84d746e4135480b9d261da23f5c5b12df11f262a4891a826f04dc81e47c38a9228d484d8a2c8e8b28d41c28a2a8e233e8495c434d811a54521a4c7b7273104de1a481370e2228e433a8ad0869306a409b87c90e2201841828aa5133a0d145688547015a1ba417bc36528da554209bc0610d860184388813706921f0c1a6836310ee28ea09bc061060a018436182f7026a04dc1a687e9071d0bde0b481a90f92152c27f80610e064e7c6c8871105ee157ca11904326a61adc95294bd0b6e1d14357910f060a1fac1b0833f08e218923f5c34d071201841a685490fce1fa486387b7215247ec3aa8aa70a2e206c4cf47c988fa0bda3e3c54b09fe157c24c93832892243499c816b02a61eea3e1c34d00c20e243f387eb1fb2431c41391fb22764b0451d477b8a96157ca1190430ef60ef495294bd081d1eee22586ff284d103e0b6840f221d1dee2a584ff0abe12648219353116e1be43578fc5285d1c4617b874308fa152c1c08f011aa119d61b38061060a1c447d99077026a1fac2639043104e31d21c2c0610a9613fc8484349860a018217bc349070a19d417b80610a9613fc5528345060a03ea33ac2f70ef60d3433a80608ef70d342a4909b083f5b4455342f785ee2b2403082f709fe119423b854b15622b4454c83050cde204217bc41f05ed19d6ac78aca85ef018423b8acb05ee2a5220fc477069a15242a584ff00c20c1436196ab25e61fac396866f15350e161c0834901ee06bc2a580610e060e14aac4349824a26741a48125083e11ac33a441f824a26641a481250ef626444c9841f133d1dee4ce84770ceb01844cf898f05ef0c1417b445fa3ae5ce21a4c381069206bc2a5855f093201843818385131605a43a1915f08be54e21c2c1af06f61d0c0b4855f0a9612642999159081a0354a2492a50d064a521a4d15708fe29e48ab8a7503520d34513834914d9062e3538dae814f02b42a380a70709060606d84ea82c319c48d1877a80c3018433a414fa6ee3524b4f40fb815a151c1c780a78fd21fbc3db880b24aa05ca030c00501f61bb40b08061029e11fc0ab854b0302157c002818b0f7605a48af80a70dfa1d0c22e8fd2814f320c0538c888f770584030814f08fe055c2a5855f0f761bf47e9816922be1d0c22e47bb869a00140b0814f03160184232915f01a62b3cb688c6b09d719c41b2891d0f762c243f384cf0a2654120a7c181000a053c5de815f0316320c03081610f86280c95587c5102631ba0a7c34d00c2058400284eb02be053c3e1945308ca27da3e1c16108fe0182275c34d031600145dc96d10f910f6eb4183db2035062e030847d02c101860308181000a062c1a691571911062e03081610a96157c002818b02ae) (q (ReplayFast.packedGroup 6 0x3cc3a286f914fe03ec54386351bc23ff432f40fb89fe1cf407984990a9e157c241847101f6435a37cc47d0a2311dc2328a8714fa04dc54044ab800a2a2454585490e5a27dc361875506c221fc3de882122fe2a0c81e854b000a2a2c2a4823306be06a44c680ab273205cc0ae813520864b9c9a94097829612ac04b8ac4892f18dc6f042ff82be03646f987a90f5656543db850b2ad9025e5548497012e0e6c568409795520bfc0af8549012e0764af586cb02f61ee43df881d11023864a4c974115350bfe05580b1133e11fc55340979552125c28382330a96025c35b944b2706475c17f44979552125c288855d86b227ea288c54f046613fcb65899f06b202ac6ea814f0199125e5678aa915a21b0c04b86df2bd6050c7324097ad96125c4cf80971595109631b842489572b145548a3b1b2e29ea1cdc3590f190bfe87c839b1e8905869c1938102a6599a0a5c14b14be05840a582ff06ae29cc1b583db87b62b120b0c14b02b30014542414b85fe05643a4902b029612ac1ae89fb06ba0dac7b496b30e7a153c2af84ff2d9605846ea8369268e267a255c35d0e7a5acc2a7855f13f613fcb6581611baa29b4056898a829721cc0a5834da15a153c0af817f000a18ac88681af150650c453e847f2a8229fa0a5c749029640aa0b0c4990699052e002817f1512057c5548161131a453c5418d51150e1ba42a7835b08fe29fc0a58a7d06d24784445881328e611bc540414b94fe2a1c27f849915121ba42af83e109fa17847b793cb0c024bdc0a585112a2105860af817f000a03dc0d7914f1506354454384ff093203dc2a7855f000a1cf41ad84ab02c229fa255c6e929a611dc23286b714fa20145404161815a05820acc2ff02b2157220cc3692d6105de02c8d4e82b31064002815902ee299425581d90292490c27a8a568957141c0af96cb1312294c84086b70eea21fc3de881b14b2119423e8a5b09a629820bbc1770df10f6e1b48f6882ef42d41ab817682b310640ac8a65148e298a0acc15907b6076436f8143027a12ac566912706ae39521edd6cb1336291c4ce415982b2057c49481d912960f6ca6a8aa487b70dac1ab854b09fe4e7c6c887c7254a52f423e8ac90d02280a0acc15f125207644a5835706d605641479725154651ac563417786d25c820acc5490a9613fc9cf8d910932157c3e386b70eea21fc3de8177026a4d4c83388b70d5a1aac155877b02b20f6a494ca911251252e53c815f2d5e29da2aec2ff08322b44533855d133e5b2c23f848503b2050caf594b50d9639949518e5a8abb1be407b84971296119455980d901ee05fc1ab8d1c89570d5c9a44497ad96267c23e8471154e258455944199552057c2ae817f000a2a2c2a4872d156e2a0ca18849724861b2c27a877514fa21d443f84770a321ef44108a7f02f610642554ab7800a152c81e8d51221a06bc239847f150e29f453f816f15012ad60028a8b148e2a22554c00515190f6e1ed84ee95231b2c8a18a71a2961dd2269d22b0cd24b4493984d31026222c91c4a4ba2ea29d2523c36913ed18ae37a86d50c55290e3358671185928c60a1873d06725b249c14a038cd63dca053cfc9014d27fe0d390b893fb49148c649f19eae277e1cf8ebe92eb126490946f986ae27ea22ec4691855114e37c82ab214d0bfe17f845308ba0014542897514bd117617f84531466297c5608005150a0d744fd836d0e7a0d740b4833b045a0ce42a996d7157e117488190d326ba137481d938288bb05a42b2873d2be212641b68339118a23240d3899714e6457c0ab82ab08ba2a4c847850123a11176b7284551555114e3a4902b08ba114c4bac35d0f1b57744fd4453800a28a400288b3151a22d42a7855f2c861cf40b483b9150e050ca18866b08a511763a4845d205518fe31f878d03b51176002845d14520d7451d854f2c86590451a866b1ee61a1434c846b16ea3dba22ec45d06ba277a22ec005151a2a24374964306b62a1c335845d1506050ca1885430d8e370472985e10d0a11ac53e445d86b605a439e8005116622d42a7855f09fe29a48af81572dc20ddc4ba845d06760ce47e9822d27061bfc8ce42ff85fe297c17f800514aa28946cb8a529253453c566488789fa17845d647af8d961dd62a4906e85ff27c417f8005150a2b145618a3306ae15948af816902ae42e406981a7132e1dd456089fb000a2a141b5966705560c3437a82fd0a92231446484990a0617242ea8abf238e426c54f477595861524361906f10ea21fc86387af244a24543358aab157e119c7cf8a9e85ff0bfc1b58d9706ae28e451d84c5146e0c341d081ad051e261451a87c30cd611943428f72898b1524361906f10ea431c91289150cd628bc2388a3485ff157c00288b515162a344598a290a921cb4b70837722be05a40ab898d01a627f4544850713fe2a1c335909b14fe15344438775098a490c541849905fe383c8ca86b7150241bcb018874910f0014443888b2a3e204c4948a8293ff001423e8a7f1a8611c454049fd800a2a2c2a486c320de21d48639225122a19ac5408471150d27c64f88a7293ef1b0c4fb49fba57a07624fbc549226524a62a490a920de1adc002892914fe3714232878f150127c64398357144e277e0d58ebe92972b444cf8acb125e2a9a439c00514d1219e211965683bf1bfc0ef48559fe2) (ReplayFast.packedGroup 6 0x7b410f821d042208247b78d731e063c7c2ce937326e248424b0c98d14fa01ac520494b945601ac51148c5918a035c06f89e4918b26f406d8b90914f2314453492984f23cba464c99700d62a4a462c0f11c12035c06f89ac914f2b7c4d080f1114d22de56e8adb075e2b82443d55314392206a3e838a90cf44a4704482384f2382240dcb690cda2d4a402c2371ba91f269f88f1e8f8f2c1459f89af019a02bc6ea439b873630ea3e1cb290d8221da3e0c6970bc6104a3dfc6610a863dc23dcc5452b851ed61068f1e8f5f19ac4db455d8cd628822a1c511160e2d0431b8b668a2312ac8158635168912ae31992ce885b3d5c781967703f64fc46b94103820631f4a6d8c5e87b72d84aa48b3e873750dc610410382062fb43188be885ef15f42c5865c82f7150c5ed8823103a1efc43d817b0a2e54320bcc13f025a53320acc0251d71052e75c913f1cdd040e319863718b503ce6218102812f0bdc0bc815901e6025c0a583db13f629cc4ff8a3306d61bd4186850329762b0c2a4872d073608cc52481cb1df659bc0e843db85ee05e40ac80f3012e052c1ac8ac30a921cb453989ff14660f6c0ec92430f5e4bc443a8427218e444455f43db93fe28cc1ac8ac30e5a140c1ed839ba8aa0e6c8e78abe87b7140c4ff8a3306d608cc52488db03960da4782439b8c6618dca878abe85ef0bdc079815902f229cc4ff8a3306d60d641ed42f782b205e417b89ff01e6025c5608ac3148e28ca1a6c57d2dd90bfeb908ebe82f3052c1198179019a03cc4cb80ab02b210b40798179153e025c0a58ac3132e1cb405586370a8e108cab4417981e6265c0ac8097029605e40bf81b114e60bfc560830d069a3a34561434d94e60c3437a815f02762a4435b906b03b10bfe4cb817f03620d3456183591d7d05e60798a3302f203cc914417981e628cc0bc814b132e02ac0ac809707362b0c17f81d9027a2f8c3d742ff81e628cc0bc8e0f0aa2140c24c8565118a23240ac814b270a0db48d582ff08ce0bdc0ab830d084e4cca17fcac304662afc08186331d0a3dc217bc0f314e505e60a580f3132e02ac0ac8ac102f23d1c0ec417981e6265c5608179158615540ac82f706b21cf41b6935d220642fc26e86d127010bde24c80f3132e2b040bc8ac3012e052c0ac82f70aaa265c39e90c5270a457c8ac8abf01a65d8c55542f786b212642aa873d218a4e141b69159157e2aac09b8a930a0228c48334179812e052c05580f302b21b0c3ba887f104245fc0ec86c30eea21fc3de8875101a1cb42a486e902f205cc28a813520ce2a4c4438abf14e6119c8af8aab01a648620acc0f302b1053e1b4921b2ae503ee0b980fb0f6903ce04b814b01e60bdc17f839b0a22157423b847f0a9e08cc27f847d08ca0d64255814f1baa02ac4cd898f026e264a0a7c4ff029d12ae1198999155a02ac06c8dd52e3a382217fc2f70f7208cc17f84ab2d9612240ec81430cc21eac09e8e60895708cc066966d1baa1f040ec8143027a12aa3e0c39d21690bfe283846508fe1f043e1899d05fe2ac23e1c15f0e5a18ccadc9713131621f44c986f5061a21743348ba30e4d1f0623f847d13322b2409d95ab14e91ee63c687b904665b2c066966d207a0e746ea47b982be1ee449481d88f735b2c23e87b908ee11943e082ff15620d3455747c1933626744c786e90e5a221a3dccac913322b1c1a6c6c302750bde1a6839b069a0bdc288c55d04665b2cb3680cd085b0d646ea42f785ee157423b84ff2d82119421642f785ee1572255c2332cda03346c942f7846613fcb6596c106b2261451a80ab08fa0bda1a6c233069a07640a1878d0a221ee433084ab1daa1eae3d58ac90c6e2a82255c1ad09551ee6288823309120334b3692ac8a2311dc931847d08fe06ac2888a39146a04f439696c28f5718cc31a8aa48f1b076436f8143027a13147324511abce2672262c6cb224e2b32212d24314710d361a690b5084a06ac232847d147228d4517872d12dd12ae0d58a390f862612212d6cb2cda40f40d58a39145a152431b842510cd10b651b8a2b026e28ba1a6c4ff0a96511451c84c5146d03ee406878e81e7025c0a580fb085a03cc1a6887281e710b40af84ab0a2203ccb9b800515123eec53f40f38f1a08cc27f85110a9e157c0028a8714fe18d4058873d2332375427f848501e637843b090d68f1b14443bdc233054114460bf8d51000a2a0c0af8005229e2a22255c47d000a1444544442d82be05fc119800506be2ad421684ab0cc205743bd8005028650c4728477b846605fc0af835f09561984002815d08be3bfc545887314fe1f040588425061e4a1c1658f52895700146a88a8b15222a0a216c00508fa2a2c543872d2b72433c43a413b94e21f2207dc097029604ec07d415d82ba18cc31a8c2682bb310431b8c22827708cc0028a2902762a0c0a1943102ba42b41af8e5682bb001411981a9095626343df80ab11021ebc5458ccf1b260334216944c8277152c09d8fd1035200144c680ab04662a2c1af872d05ee0014545854b0932157c119847d1c1e2a1c319971302ba040c7b840fb829603ec04b46f9800a02ac05889e281f700145148a8901f62a0ca18917f104629a43df90b9095700140d481730156263207dc4ab000a2a24932823309fe40640d48005131a02ac27f84990a9e157c11981690e7a))) (q (ReplayFast.packedGroup 6 0x17521f8c91127e22a4a1d8c02f1fc60ec20dfc0a30ace0fc47b788d50f9e1e9455b8e0912224d8475f8f731e5e44a40df43f18d4e1f1c05185671a46349c2d494291e5e123405987a30f9a4dcc0f681f103f63c7c7ab904f0b96236438b83f0891b03dc07c84911c12116c8248b0888373c0c6b9802f083a22a412288c10ffa583c0f887a71e3e2adc8248e088437171410d91b687c7184479742ed824612520b1c59b273502163458d730146159c35486a31ede3dcc0428447091a03dc1488297022a382404181291ed63fbc17641298b321074b4040858c1a3dbc2df85991ae6028c6908d250c723dac7f78f032c1e0914380935f0c764b6c3e587cf0fa214e420d8e3909f20f8c41287e5105a20c433985eb218e1ba4396950b09aa1464094808502c518e630685bf0b32009c20e83e52bc6251c3fa87fb0f66209442888470ce618e42f685e90dd214ec10086b926191f1e043808314e23cba3dfc56709291afe2d9925a8c27047c75f44eb84f23dca07ac11d1ba9028e05180a9824a3afa051c0a301521f1c24180f5014602a40668dd50f8e11c43518f730d4e3dc403e8213114e3c0cb5c8245160619c458540f59ae602a40668dd50f8e028c23886a301ea3dca176cf03048a390207ac8a702d25ae417680f91d7e38248948f6901ea0ece13b8f2e81eb4b8c07a42ed935a19c44db40f59a46349c07c8ebf1c1215c481f87470a6502a605180a9167e26bc07a83b309d637541768e0901b611b45a544eb89d6177620e88808767028c054828b119103d61458af71ae601ac59983b31baa03d4275c6a71ee10ece6b9824d04b63cbc781960f03f607c43508f571e3e3dcc10781be81eb35cc14780f91d7e382435180f525d23dcc0edcf2f037f09dc7b440a98146120c05480a3051601f2054c0a3090602a2064c25d2c1d02a605186a7014602a46ea825b01921aa4b0740c98516268c5788a471c124ea43548a2a815335cc051828f0516222412484710d461aa4453960f252a268c5778aff15ea03e427540a39a4603245ae88f3167e23d44d787c7092208cc24a83e103b62bdc3df83fb080610047b58f6f0b3617742f18b5f13c6093c131825d1e5e375478180a3015207cc0fe8f1f1eae4fc47b98613037e1f647f0883d07661afc2508f750e2a470416e81432c41278e5ae8af7167e3dc41ed841d0d1a1da46ea8f7329fa4fc47938f028f7f2bdc6b987bf04c609746ea8f032c1e03e40f88e0920923c7a3dfcd7315ee2cfc6918d271ee20f6c39e8769287e59042a980f5067a1efc6ea825b1e06583c0fd88491ead1efe7b8809f083a52fc13640f584920934b078dd507f203d20edc0c90f8e0a1cb6340c981921efc06687491baa59b481540c99646076c12780c913c62c14591c1db04ba032403e8a9114112c26b468f72952335cc781960f03e216a47438f1e865f07cc7b741eb854640bc1cb96770825076e064832f03b607ac4f1d37f05460db423588a683d72c140edc32f019222246ea825b1b623c0c6b981db1ee20a8c0f5937f205e0e5c7ab81fb082522267978f710466027c043826d280a3fbc3ed8f6b0f4a1074b84432f81920a8c197846b114e43b46cb89e314e922061fd8f6a865f09346ea80c9054609247b8807d1ae6076c20e8f6b03d6152c2b892d92c1e104a0f5d5fd143618c44da8afd00d62ce20edc9ab15e601ac59740c9846607b414380c9049e098c12e8f2f1baa3c0c04381db160a153c2a5937f298a220446385b3000e0cbc7b9846b04e6229c78f837703d522067b5846b039a47ac3e58f730fae184c0df41db9e5e18a40f68d231a4e123c0ed8d7311123dac9629537000e40f4440854b15223822440c0f9110226c2548d12925360cec39e94ce910303e413c89a90d2609d44404889805a021c0e687cb0f9e1f5c3d281bf156e184c704845b1ee5076e797820b1e3e09c4704845b2d1d03267b881db15222aec58285210a46153c2a5833d0192084410a825b24f25c447ab8ee31baa3dac7ba93cf16d6107444440c9957635cc7978f7103da08cc781826d0e021f2c3eb9405010202240648e09000e11aca534b0588d6229caac868513c63dcc5a6867116d12a460ed83e11ee207b41198249049a3c0c6ea93630f9e1fec3cd88a91ed60fec6b98f551c122a441f0846b114e54bc1fc955900be08944f1896e952315c475f4989821e38220edcf711522123c0ed898914352a4612d8fef1baa3dac548841d165d262655d8d731e5e3dc414381ed04663c0c136870113121f2c7b987d7280a022455ec45b1c112aee7978213041609b478f82ed157309c470441db846609241268f0303b6375255ac27d1ed1076e0f693630f9e1e943e59001005a123c0ed8d7315563dac55b8e0914362ad422d8f6f0d1a3dca55bc08301f202ca55ac21f23ba3d5c02382cb1cad2aae20e8a1283b707b4110820b1ede3c7c0ed8a1a955309ec70441db8d1a3dcc0878e0900a6076a54fc2db21f1022e0458e08952739cc7044a918426085451548c581e223147044a71a6c23822530c45b1955296e8948ebe948f35cc06d80f91baa096c23886a92c1e2bd2464c07d149223246b9470f8e1e2cb2519cf1f146309fc7b94a2f81b62c82515d61f1edd280e2a7949293ef093c49449e38d0a3dcc40dc66b103526261318f710d1a3dbcae9968c92df) (q (ReplayFast.packedGroup 6 0x35cc0df8f6a8bbb12341198f7104723cbc1228dd5011e08c42c685830af607146918d27041a502c2b781e71f8a01943549050891b3dcc7b8802f082e12347b78963109e3f842ee85e91ae618b4b47803384265c3412485b90b763dd47b580332b0e395a316c03b04263fa47978279296e38222f4c5dd1ee600bc20b896310a21e944278fe11a46349c7448f6b0bd23c7cb47827d085210cc05145e9805e105c1018fe91fbe3cbc12d8dd5010e009c05d45dd9ee600bc20b896310a21e9442787cd1e0623546b985dd1e5e09e470485ed1baa17a4b4645ed805a40b22f4c20b00aa529c23188f08bbb00bc20b8963109e1f3478188d51ae621443d2868d0c1a177478f81f326c609fc6ea8e09049a220a2eecf0311aa35cc01784170416417c9ff85bf1baa00b49af80bb03fa020c7ab8e0905b659a4b1045bf849a4bb2246c48d0a333dcc28c82150492441a246cf730a3200bc7b98f71091a35cc8ed8f1f0836088408680552a5e118c03e4577822e00dc7e7448d9e063dcc2468dd50b7e15dc78f45bf84fe09f470485a794b63da22bbcf030052348c6939049041a172c70481e728162adc03280630f461f349b186a903f641447ab85ab153d12367b9848d0a333cbcb4784aba092208a246c02f1a46349c126848d1e3e09f47b492e308760cb2246c24d209208347048a3d281607ec7ab82e105030a047b4441b84fe38221f8c8831c11081e01d8059040e01d210dc403043502d601380831eaa499c05a42ed88c61a0a0dfd61f1d12567c41e40a3865a3da2017c02f037e18e4781802f037e106c6ea80a30ace1a9c09182ed09220fcc1f88661091a26c44d589a5046e3cbc9b094290b62423c4ca8f991066217438686672679123601786a71e060fc433081bf0146159c17683fb1ed6106c6ea848d046e02bc79794290b62423c7ba8a9d0946597a246c3f1037e028c2b3802f0d4e0bb420083f3024612443148b0716021234333869325ae2182246c6611ee61234230961b0a3e14bc068865e891b4d842468f2e87e306fc0518567005e1a9c1768401049e3cbc1f88f73091a208a20dc2631a8d06fe01781bf04ba475c054802f0d4e06fc2da825d0f2e028c2b3841b296259cc7b9926f09b646fc28c84ab0f5e26c2255c02f037e12ac6ea85b504ba1e5c7b980af168219ac5a34519837e00bc2da825d0f2e3dcc583866b161512ae2da825d0f2e317402082691e5e35641018f1d1c1106fe6b98f03005200bc35383a51baa106c1f087171ed6169c0df8233046e17b49978f2f0b6216a49b08f751ede583c7048f550f321e743fb87e5059a0b5c48d86c721f23d5c72b85ef1f220b6c2e08f1e883700bc353863b01450fa601493f711a90e9608e8263019908163ea8f6a83b71e7c043927c810b044475f402f914e37547b880a30ace021409188891ede16640ed8f03042648b47b5802f083a23a403e83e1115214643fd8233047e211ca208f2f0b723fa47ba87691e3e2d142e084ab0c5a17a435c87b283b7028c2b3808511123dbc4538dd51ee209140ed83e10bba0fec28c8f6a83b7159c4448f6f02460bb434586a31ee6076c0f6807c83b716fc306824503761664034936325b64d7cb0a87cb0fa213e47b587930fca4eb401e91f1107617ac4188f750fe61ae41f483a50aed0216054841b114e37546b98f71010a0f840ed8e0901f226ac20e8f6b07f23dbc10281ed0fa908162cc80f9004e3d544d1879904061e8478f8ab70c6a4d620edc41b1ae6028c2b389111ee61a7c7b787d7040207e47ab8f1f040a3fa40ed47d78146159c4888f730d3e3dbc2df8f710b3202141f0841b1ae6229c6ea883d1086211480087f711523dac2dd80490fae08cc0e9820327d63c7a3ebc0850d3e028c2b389111ee6106c7b78f710b320f8441e88430fae23cc51e82031d7e3c7c8948ab491e7229c6ea8f71049258b47974085914e37547b880a30ace021424a469f914e37547b880a30d521efc1fc8aab1ed5106e4538dd51ee2028c20d80850c7702a43df441b914e37547b883e10c76106c7b5421b8d3e086a453c11d1ee2028c2b380cd04b63c0c412808b914e022a412c0cd04b6093479785671ae61e9c4128e0904ea3afcb9081b8904b0334119825b1e061c043e887e50b46093479793a912223dac7b9882504e6125478f83e1209220f47b748d9978a4eb2464c2e11ed1229e4448f6f03e6471478f40cb85d213ba045c037022e527479782390b4622247b7808b07c20fec7b583f1039a3dcc3e887e51079022e01b8117293a3cbc176808b11e201e470480591ce5022e01b8117293a3cbc105828b1e3e032c138808a91131aa420182ec910315e40f347a79e0635cc6918d2703da583c0f881fb0d523c7c7ab8491092a172c1ff88d907a61e9c277483d8d1a4f92412c68b0d521a8c7b78f7307ca4f923d3c2e929b90f8e1f1863c8e2f3c0c6ea8d73004e16cc1f085ed037e0fe42ce8f6e8bdb3c0c6b98233046e1e5c7978f730c364d84a1490551c121a2c7b7960f0b3a16fc7aa93570bd919ce0f9921126e24d8a31dcf03048a35cc01383e10146159c1fc8f6f2c1e23543e787a5156e38244888f730d1a4b6a31cc5b504ba510228cc8a90ff621442d080a30ace0ec44b180831ee6244470444d58492487a246cd231a4e09cc78f82770416214c6798f6905e2) (ReplayFast.packedGroup 6 0x1e8677e8d7103e23c6a3cfc49928e91e46478846d0f211e7678d8edb03fa3c5a3c5c4ff16ed0ec620e83b08eff11cc84147178d9e41aa380c5850b9a5a8a35cc5af20091a7e2b296d48ca7455c41540bd8076506a05cc04100921112001c0b9000602f22f6c71f0bbb1bd4189451989c214ac3c0448da39601d2036c02700d909a668f8d19094633120e6c3e1091d02062d193410e0101361f083c8806b03dc075402f810200d40e6863904ba16d46b996731ede00bc0f681f903a63c7c00393ee805f00d40178435005e105c0408035039a097431c8d730d3a16d430a865d2ce63dbc0268f1f04d237543e38d271a4615541028f2f1ed6587c2cd939b04de03dc17f82a084d318e46b984170882300c1348f6b1ede080c7448f1f0fea1704b8341cd810200d40178f03039a07b41768d7327e23c7c0f98f6f08064082176c6150d3a01a4b078a910b8a0bb20e6cf03006a020401784171a46349c21a843d08723dac6ea82051e5e08dc2f693270399081630a869d049e559c39e8743226219720ccc27107fe3822094ceed1c1102ee797808984ea3da201ac0bb010200d46b993f11e3e084c09186a30112382477680a384920a7a044c12308b63a7a01ac0351ede022478f802f01023dc410d8dd51a46349c0cc8e09010603e40948f6b085210cc138827b01463cba0ccc0810d4600bc7b880351ede086c6ea80270176105c6918d2710e25a7426a8f2f0bba1e8c7f08e8904de3dac7b48429086606643bf8532811300bc0408f71006a3dbc10d8dd50176080c9ec8fe91c123cbc04480f90252081205dc0351ede020478180bb2c1e07cc3e440bb805e02047b880351ede086c6ea802d048a105c9b187cf0f4a17b405d8f2f010638241f8c6a310e22984b4e85cd248d086e10d8f030082096c35c821b1e06096c0dd8f2f091a35cc9f88f1f04e20fc2246c21b1e06096c0208417009a3c7c0dd8f2f04e23564704404d80d2174410181e71fbe01347b5961f1d1200ac3fe879d00da03dc351829e843706ec7978239027235cc9f88f1f03763cbc1388e0900aa116ca534139882e23543e787fb1d1210dc7b540359ee2020409c8f1f081e37542468035043602040f685af0c763cbc11f8087005e105c01388550bb900d624681ed010204e478f840f0d423c0c0f88d73006a3cbc13682711c12043414f403582723c7c2468f0303e235cc0178081081e37540168f71048a07b42e286a1082e32ac5308e0908c6014c0418605017616b43d180351ed5123604081391e3e103c6ea85c50d423dc42468f030b5e0854807863b1e5e146410dc21b1ae514660178417004e14643d185dc8c77092431096268bbb021c11f80ba8a330f847f088a907f23daa246c02f010204e478f840f1baa17143508f71082e091401693630f9e1e942f680bb1e5e020c093cabd195500d601a8126881f06ec7978ab903763cbc1ffcebf22520ed61378f68837718842df4139810217143508d231a4e0834a0181e700ca018c82885af22621bf4b2683ff085a2822040cf73091a020478f80b584fe38249b0968e810302d47b7848d010218e412e802f082e080c1348fdf1baa3dacb0f87c70b364e6c07b86a7053d02d628c8081891a00bc7818081016a38249b08138816b28cc7818081091a00bc05a81399e5e08dc5d340b582723c0c2ee848d26c2382412b8dd5016a082c3538123053d02d67b7802f082e35ccb0780f9016a10d4b0f41399e061774246802f02725a3c017848d1e06177409c8f1f1ee64d8420d41398b521a947b990491d0e382423180711252413c2e5820d038616a4352861b21c64fd4a05908512190206781848d005e105c09c8f6f0b3a020479781bb1e3e07cc21e8dd5074717b499392b8837712340dd8d731ee617741058a3d03fa3d5c13c8e0904ee232467941bb805e105c46a87cf0f4a1fec2f68e890375020678181390bba12347b993611c1202049d841bb9ed611046ea40819e063dbc2ce802f082e095c7f98dd50022002400c8081005a02ec3d187cd1f1e07b40fe81e31eae0b6c09f9620827304e4797968f09563dca09cc48d1ee64d84704840f23b64ec2093cfe103760e8c1da878b0942049c09c8deb1cad103e017848d1e061774352861b21c615549b08e09038a16a47b98d271ae618ec0f88a911e3e118c2e58071081e3fca31dca3d04fe1ed22eec48d1ee600bc20b823304c6093c3298dd51e5e17b43d187cd04f25a3c13b8e091ed241247b7859d11aa4ae46b981ed03fa04348178f56891b3dcc7b8848d0466177431d8f2f04724f1c781463b846618eca208fe90af63c7c81f841a8c773dc478182450aee37522eec48d04663dcc7b8802f082e177431d8f2f047e37540208c031ede166434f81bf0d7307b40e7469f9fbe080cb46463b9ae63dc401784171fd23c7c31d8f6f0b3207e40df843325c63fa478f8d231a4e0cb455a463b9fd23c7c10a86a90836045414f45dd9ae612341198f731ee200bc20b8f030b4609146ea85dd1e3e07c431d8f6f0c5b06fc316841a8c773dcc7b8848d04723cbc1228dd50466106c01781090bd2087c354829e8bd3349c69185e88c5b010c6ac45e9a07e16342c585830af64b8c08481c5011e1aa421d82a1065a46f41d080c7000e4a6a2eecf71091a3c0c1228dd50b463dcc01784170bba3dbcb078437037f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x401a0ccc20d05324fec029c0071f2500ce1198230804f009c78f8f710066014c7b781291e5e06643468f7307e2382413d82fe833307b41438293006e375414a81991e0606f426a8f7304fa0bfa0dece0904f617ac7b44199805e09149b1867313aa1f441f080ad0f263afc4b184932e423dcc22d8aa8806f166483280cd1f9e3dcc20b8043006e06fa094c10f1e3d049e10d80cc821f09bc17f4053804e00cc1498287052a3c7c7b881ed042a088410f8f031ae6168c0cc8f2f00a6375412286b91c12487c2e18f7280a741940668f730bd2106a013cf71024e3dbc78f85c1005e001401981ed025237540138213043a3c0c7ab824526c629543e5828b051209b480081eb0d1a3dcc0878e0900a606f20f5d3630fa21e4c12285990f5e220c0f58705015a4d7c320860f2119009e0948dd51e3e049c7b78f71006635cc1ff80270d161a347b9862d1e5e09c470488712d2e5a72316c68b0492103e05482a0804f35cc0138599005e00140f6840f1e5e092452a80ab26b20f84b0f8fef0c5a0a5c23386a313ca23147b98671252a27b2316c0a903d5103e1388e0904de1cba1ffc1291baa049c7b7802f000a3dc401981ed1e0609149b18a550fa20a2c144826d0f261ae470483f11ee61a344b180ad03d504a60938f6f005e00147b880330252045c10980371f9e3c0c797823914aa2aec10d968e82533c7c094825b0082356420741299ede3c7c781822507fe1a347b981bb0436244409443ff87fe18b479781bb049a3dcc13f8e0902120a82316cd73005e001411c827114aa25bc09c8e0905124ea4b0f43ff8b3207b414b828b019a105c10d862d1ee5049e78f802f000a3dc401981ed042a08847818d7307fe37541228a5505160a2413686b91c12049c7b9827d0e5f3da49748ebe8d734d8c3e7879b0f4a0914014808287ff3c7c35c868b081e04241ff8f2f049a0a821ffcf1f07fe103e2078e088d73027c01786b91c120424354888303d614f4b5446b99e3e103e2078a3084a7023c12992f88bd70dac53a4083810603e47aa80b707c25b122dec73726b50f8e12d92f8876b0f8424a41f79b3a03e46f741eb936200144f441278b8a298202dc05700b5043601d9496806702a4019810d076a375478f8f71005e23a40198127021a00bc1da8dd51e3e3dc46918f03048a28f413682a303d6104c7b4839f1eae09f47b9827b0c420b3416582b313f638240d896cf1eea395c7a4850303221a04342872f260900ce086802f000a0ed46ea87310d16049c381810d005e00141da8dd51e3e3dc40fb8f03105623d47b785c10b3217ac42288290fee00cc35c89c68067166401780ab015a00cc1f141f78d161c0c12287af1085049e08683b51baa3c7c7b881f7024e23cc3cc85bd0ff91e666ea8f71051a28f411f88891e5d16f607b802f000a2f442de806d0f321fdc4548f6b1fbe09247978271022a3822479cdd51e3e3dc401788e991d2092479782a31346104a474ca3d1fbe02ac05889cd139618cc42a916d13a1049e0fb810d005e00141da8dd51e3e3dc4781824526c628f43e7879b024e03dc1468bd10b7a1ff4036c05100d916f6017800507c2557c9a141279e3e04341da8dd51ee23c0c1228a3d04da07dc0938d7303d63da413e8f7304f62622093ca3d1e06168c78f81eb1ed209f47b989c104f616f409341f7821a00bc00283b51baa07dc398c291053229540588481179507de7b883b51baa04340fb8f03005e1cc441588f511d200ec7ab9497279d20ae3458dd51e3e3dc40178d73004e1aa47b7859910560a3c51e8fdf0156587c9ac482b805e00144e380ab147a09244154731800a2f444e7828f2b9907de345802f000a09149b185a3147a1f44148828f0f262f345e889c7015a4d7c320873122b9043678f81f7021a246c6b989470c2623cc48d8d73119209247978ebf0546268e1379720928f3c7c086891b1ae659dc30988e8925304bc9aa491b83e207e40fa8f031ede3d5c2d78ebf11e60444704827f1ee618ec77648f39d7e23c61cf82a2821b3c7c4788d730c260434b6386b9851e5c2a0fbcf1f03ee3c7c4788d730c2604344948f1e83ef07dc35c87fd8c2635ca35cc1f103f23c0c7b786b91ee63afc088841a83ef3c7c48d8d7305461ff44798f6f03ee27c2479c5af0d7223ca3fec7fd0545246e0fa891a925323d47b781f7123723a47ab48f58d4216bc479d70d2d1d23c60fc8842821b3c7c781967703e207cc6b98f6f0d423dcc13f8e09021a23a675f839f03712326a208c910b721c82461ce1f03b1229e42a876c911307440e7857b26012156290925290a3001450d43b590a20ed40dd8f1f1ee62154126829e876b0ed478f8f2f02122ae2441cc37000a2d721dac8511e3e3cbc14f825b03d60ed2428c82b03763c7c7b9885110ab042420d485183763dcc7b8808f049a033497c80c7082e3c0c02180370b4635cc0f881bf10871aa47b7483b87260c349a7482b8d465a3a3fec9df2ced1fee03190508fe7455ca0147e58a1201f23d9c69f208d1e763ce87b31ea207bc77e47d78f923bac15a8e2e8f930acc1658e3e8f671ecc3ce47b58f6a3bf46b082011de11ed63da81fb03fa35c23e3c8c313722a223dacf5103fe35b23d9c1f703e63bc23d7c5c10b3a17ac9b892b88f431e846b247a383c6079400894188f431e840f981f91ac1) (ReplayFast.packedGroup 6 0x1e6c0414001804e3c7c000869d0169000678f802700023dbc08780b5816a3dca087c02702524d840878f2e825338246b981f91a4e348c013827b04e23da4b908f2f082608141b7843929e90006000802705024d84094968e85033c7c7048a311c12000478f80270b5209c41d994291e5d083e21e83a48253009c2d487870d310006000802726c204a479740019c123c7c0008a3081a3034433040019e3e0a1c000820f1c12349c6918027050210e41028eec85030a1c14987970cc20a042da91b10449083e7048027146216a43cb85c52b4247aa000c0270622048414382931c1207b478f85a314623dbc6b980270f2e083c20b84351baa3dac07c80008b47009c51882870d3200c460844c9840612ae12e93be86e718542e8868106e605f224ac61520a5032e17380ca824f3e74093448d8ba2405ca01442d9bfe08dc6fb44038c2a1714ada9020880330fc0028b6487ff46d474443b38b8a408423191ea850349ac847849484374e14299420f887a588c2d9926a83d7054426441bf8c361cf4ab341bd8e7a57c20cec03b03d504e66c68dcd0946374a068d4870272147c29780d083331b3440541398cbe1864a43412793b63e8c06641218b6258f207ace911b39022e01c848c8113050c46140378cae4d32013c02701123fa401b40818806048201bcf030112009c04580810ba200dc14382950ca6418a01bcf71011202040dd8dd5048a009c2e8820b1ae608347b781ed005e001401b8a5520c60a242f486b91c110206013820d1ede07b40448f711ee6183434680f501020a1c149812681eb009c1068f6f1ee23dcc346860d03da02240178005006e30dc0cc8dd5048a4d7c96d8a55082e0f8414487be806f07b40178005052e0a2c01b80bd14a9022e013808901161a8c26a408b81123c0c7b8802f1ee61834045819d01ea3dbc346813903323754122935f147a02b414689cc8333093408e803682730a3c14c8a3d024f00dc05e40f5804e02247b88d271a4641248ed940b1c1235cc07a85c30af6106c2df828d0d72375207ac28f033228f405ec2451ba9022e7b9802701123c0c01780051ee2022c05e868d0cd63dbc5e99157281502f67b88f730c1a00bc0028bcf017a295412682911baa271c056935e817b08cc12280f50535022e0138f03011204e47ab8f73005e00147b88d271a46022cb07940127fe417c2e982e70b7e59346ea824514aa02f430982a2817b0a44200807c8117412410782811c110226044808b0d163cbc7b88d271a46009c10180bd1ee617449f893d91ae618b40f38e091ede049c2d181bd147a104c13a9720837b08044f84127840602a415140bd84061a2c6938d230d1a18b47b740899e06022c3458f71004e02240f6820d04163dbc6b9868d1ee602f41438293024e375435c8e0908b6403205ecf0301123cbc7b88239005e001452a82892d8d02267978f711e0608e401380bd011228f4209826d051a5c841d98f730ba206f40f38f6f043639220cecf03033a009a05ecf2f1ee23c0c11c808b0d1600bc0028a5504da047415140899e5e009c05e8f7327b210b40448e08817b3cbc7b8808b004e1a342558f6e8117009c05e8203017a022c7b88f2f0c22009c7818239010307b4017820b050e0a4c14a8d7313aa020420b90d8817b17ac0458f2f1ee2349c6918027037e0ffc2e893f127b2079c6b9862d1c12001c7b785a3039e0a3412d8dd501f2273405e82752ca9168e119823f1baa086cb2843ff804e3dc4797808b0bd606fc7b983ff0b46277c05ecd271a463d5c307828d0c5a3dbc10080bd1ae518b62d785c32815183e7ab8cf71ede08046b99441119216e49e78bee87ff3dcc7b88f2f046608fc6ea80411ab2208a0dfc611051e0a647ef8cf707fe06fc7b58f6f1ae63754af185a1047e10743fc45eb9e5e3c0c0458d271a46009c3078f730ba24fc40f381e500c617ac216960f061a0ba4b1845eb81163cbc7b88f030472183c7b9802727e218b46b98611147a2f74040826d051a17aa316c6a1051e3902307cf710472009c0ce85a3947a0f8e209827984ee5c820cec9f1027307ec0fe819c8117009c045820301163dc4797802f000a009c781823914aa09b4106820b05160a247b78d73186e04e4412419d9ede4ff46b9408b81163cbc013819d0ba24fc49ec81e703ca3824032806304f23d5c044ce17011109e66b9802f000a349c69186a3179e0f8c13c419d833a3cba13cc2011edd06767b98ebf04ee09e44338f6881173dc47978611005e00140138f0304722954136808b0ba218b48ab81e4811700bc0028f2f1ee23c0c11c8a5504da168c30880271ee6067431e841701163d5c30782a304f21eea045c02f000a022c5e782a303f6045c6b9462d9e0600bc0028d271a4617449f881e703ca35cc316960f0d4244c42e1462d94aa2f3c0408291082e3922307c02f000a3cbc7b88f030472295413682911c92078c1708e808bd7105c412408b805e00147b88027052239249fd8f6f03fa022c4128bcc833b3dcc7b88239109e1f3413c8e09021241241518f6f0f2223546b9411b823606722f4d15702f907de0fb8d548b87172c9fd80650ff513562e887f320c5106e2bc857b2812079a1ffc203288215e4a0043e38b5e41420f5d3a72d4d06fe1f19411002222020dec20d0d42500c9fd811d1c924594898868508c6)) (q (ReplayFast.packedGroup 6 0x81415095990a0e153c8d48341080108165108205010a0a841a08b2b09122c9c17180fb05d908161a08205071e100650d90db140d0e3e24482a0840b0a841a08489071e5b8458c820514e90e3e15080fb2dc22c3a1c4c135097a50c2150c38f07120d6c150438f94420e2413d8a1f0682283c1028a1a8713260c507847107122882054c54501510e261a081811429059e0578496819307cc6b340bb89420014a18408589aa021450e40b587a23ef2054c3af09ea1b2c98784a4810b02141ac8085019202a4b658982815302a404280c901f60d044c18a21090a02d450f40a981920214a568982810b032407d8341010a02a424280bb024a40f205dca21141e1ba41828a1301760d9c85985170d8a1b1c50b40bb95b6459c57040a9935626844db89a906ce1ba40548305136a153c2f490b30712265439e85170a1a144c3f486c5100e1adca2595130ecd021606480fb0682260cb708b1b090a06a481e8167071e159c05d87c30109059e0d490e109ba059c2a7903d02d21cf48d9924d26d218643b3438f96562ce45b78b4516b20c1489a40b5870221dc36084f7016a41bc43a887f218e2084252950b116d02ee0d480ba81931354064835701f603dc064838f019a09ec20a83590a9613fc2008483141618dc0578de118861fac86b440181ee033420080af141510561ac8a1e871f13541c7440f9c525bfc76c438f943a03241ac84d5144203240ec838f068214fc20a8a1f0e5a1b0420744158192287c360932b0356281a200c6610a8637821c7c4d504f703ec5094085812e2c7c59588770a7e4c3c04240ff8a861052064c0c9000a287420080fb068203fc182827b083d03fe00280f701f60d04182838f0fda1eb4307835b019a40ac50980f7015e372c6d480ff062e4acc0d744158cc25482200c60d000a10542008471169d1056306800506821054ac78610882b1834002843f06b61054308cb5308e22da221fcb5108e210fa20ac305000a03dc07d80cd205618440578dcb1b520c5c0d78377082918465a084711675183e0028a1e8c1b0d040028181144117ae8ab8b808bd30c141b38b7311dd174e51085a3a2ae283207dc47f01f512365b58005188910fe620800516cd0e965cd800515d103ee2a683a50a0e15d41ce854d074a141c2ba81af2c9615341d285070aea06bc2328477068212343a485a3141e263453e8a81151a5acc21f902b286202ac07d45a388ca001450a8a210302260a246c5670682025c23e8a0f143e2884b688a1a874b11941d2848d0b4613543a191df14ed168e24685a3074a13543a185c3a3be262a2d1c3a50b46169e1ce903c8b4712341d281d90b4e0e042a6834106ae522c87e8148874b11941d284770ace123400285a3035e438426d898d14fa2a0451484c907a2057c39b948c8b47168c2d3c4d5091b11f423b848c8b470e9423e91e8891b286c4c18a11142a221cb7143a588ca11f42468477131a0e94543448d891a455c2a0c0051419123624680c98ace0d0406444eb8e1e2c9a26ac56709930d0404b448d88ca123424ac00514411236002847d143e0d04246800508ee286c508813714291236b688400816b150405a42e395b2240417143ef8abe508c7bc83ef204910e65c9800515c1106e4de80051341103eb938754880759b46d243a5874a2a221ffc57b26f10f8e521971e8767354c6cd80f91bd903ce24c80f285db0bb458f43a594fa5b945404373973e570a176cb9f02510b96058811d1bbd0b8e58f8b2d08e618c43dc872d16421c3c8ad42a5a54a1a0a140d53922be199c902427b871e54ec3f442798cd22852102d52d025105f640390a912e104a631887b8821f19c4556410985ca0b8a068c85b0d2d032604b8a0e8177001485c8a0c816b151454e40a9800a48dc4d04085963e435458e40838dda21da027c005130500be4cd806b152d00a64e18bd8804f009c0148001010a0a8a013cd731c12013c0148001005e0014013808301520a9406489c6810735cc0138e09009e00a400080831ee602a44fb82a4810700a40008d73005e00140138403054a271c12e82ed0f4d00a601480f700025b1a027c0d1004d00a6013802926c23cbc02787411ee609dc2d3404f9e3e009c01493611e5e00040178005022a279c29e804f04e63dca027c11513d2034c314866708b6244415089e50cb211344f54029817602d478f820d1ede080c781859d1ae600a470481ed004e020c797824f0152013a05dc0b51e3e080c78182091eae3824013849501763cbc166827505960acc7ba8f691cae3d2417593048177093c3294083804e00bc1078dd503da00046b98005010608dcab040b59c12000401382711e5e093c2074001804e1a9c0008d271a46009c05a810f1e5e02ec9ec904909923dcc781960f02120f8c14f410982120a346ea8237147902ee0138d231a4e000405a810f01763cba087c61b049e106ca14865d0aaa06fa05dce0909d602d400080270c2a135424680ba816b000401380b526c23cbc0878f7304f23afa087c02702fa12541b99162816b35cc0138e09016a034607c820f1ba902d66b9800104063c0c014820d1ede0a1c14981ed016a013e6b98e09009e009c0688417086a3dacb0f83fe816b3824000820d1ede080c781859d050e0a4c0f68d73004e12543298f2f010700a4013820f1baa08dc95c87cf0f4a) (q (ReplayFast.packedGroup 6 0x81e103836d02d205441ac873d0676457c06980a50aca14f420f883f105e3efc8bf81d90932154caf892e32dae0a0c35e8aad22b25cc4550428386da05a40a883590e7a0cec2b280a522be034c103841f107e20bc7df917f03b257c497182331066217441c87b1105a431c3ef82270e9219ac87f92232d122f0cb9882830202177c39a80510c7d107e1ac873d0676089c2538ac7218a107a253c53d12d219ac416883910665aa43ef87b110ba02ac141810121fe298c0fc82871499081e0a881690e7a457c05280b5133620fc416882f1f7e45fc0ec85652be2034c45e8455132505460a88a7b02a2029453c916114ed05460528169016a457c0698151133e1ee45688acf14ba20fc8ae86c303b220b441785170a261cac8fa8499101a3ab409a8aa70aa2419c8ac8a9b24322aca0a8c0a502a22b3441f883310ba20b486380b5133a457c069853d0d7a2ac42538ac908ce081a253c4fb11a2233c4ce97310c820dd20a8c0b5014a45844cd835322be034c29e8151158e1af45578467083f5cc455142a5883e1e545518467155d054634587930cd60d5cb4e8f72814b0db40b48005014a0d64aee873d03b2050c19d89fb027a0d3c42f8e290d6e0b4c0a494d30ed238d49988d8a814b029453c80a506a60a9452e81d9094e29d4147815114ce107c3ca8aa708ce2aca0a8ca5d03b20d4c1b68a53016a107c53681510d6e22fc3ba41518a0615440a8801f2701129e4b4882f215220b4406892f01b212641b68169016a14f425388d7154e15440a886b70eaa144c39590e52b4d129e1b680b50eea1adc5298357272629b40a8c503093205a42a88e0f2eb24e040a8869901a90a9605280e08283140c3778e99238d038605a898a814b0db40b4856502ae457c18686f501a6114cb4c82fd014a038446981410a0625d4103d7311549050605280e10dea0db40ab830d05fa07640a184f3027a217c35b81411592109cb6f8ef30f5a3444527806b1a9505060ec84f30a7a04f485c8f99105e3efc25383ad1066217441c87b10f6e217c35b8143014a038456886f506da055c18682fd22be034c05a8005054a05241ab884d020243fc10385d907ca3b8c3d640e186da055c8af856506a629740ec85c90aca0c3422981570282140c1b6969902d21bd417e8975299220bc85485db15962a843ba8fb701c23e5a2edd4c9105e1edc0ab856509321bd41b6830d05fa140c2ea845302825a640b4897501b255fc52c8357014e1b5c2fc964c814b1bd41b68157061a0bf4b4c845322be05a405a8565133a267c44883530e5a02940ec850312ea17244c88999025322fc09444cb82ae0dc42b28503061a1bd4a2a8497892e0bf21bad0ff0cd6177c2ed873324450a96ab6924f1be502d605a80050f7629a2070c3ad1f8d02d614c87bb01c20dd4b6781a72b2e0a9428284cb26da199c0698a7514f229dc5378a6d06a602d2152c0e106ea5b3c0d393672b2e159423481690a0a445426e84e3089a154430e82a527011eee83080e0889b076484e844c81c30384484887281c30a64070444d8a7a159c0ec92ff098a4bd2070c0e110e600140708a87151a19ac29e915f01a603944878a8081c337a40d3853d02d20db414689ff09964d740d080d301c21ebc1a0844c8f730d4c568444d94f2294c53a8a7b14de18cc335844c8f5f4c0c99d47ad9536490c54c47a79bba372c3828de48f334f3c7ab417381560d540b9479581b614f405596a88f27298c06c8acc87c71a2c1f144c5894213123c8c0851edd1e36a6b92168f1757e453447878a961e2a398c2c50f911cbe2cc883c8e2f021479c443983b210e2377c6ef0e2d1c3e042895c8d7f110435f46c5810a57ea35cca3d052a295234cc56123291a0e27091aa88eb15ec23a46778a7219da07dc0fb2eb9108e2878422866f1d1c19b4673847e232a1dcc9810771194e21a92788c8314f40558b148c7b29e406c898a889f31c46364285850a1f8c22744cd86ce1332316c8f7000a24ea309cbf7000a2c4a308caeb000a2e72307cdc3048a3b9a306cb95000a2b8a266c7e7099a3f64863850f0a1a50ea2f4d319107d169e624800516dd15260028ae48a2b21445434511a1722b9a27bc005163513560d98ec089a72db45f880d9140906165c081851619129629d90aa892f1264281964c887f18cc058924a8843140c38f441fa64a48ca20ac17f2da503662a480d8869315248a28349105d1006280917a871f0e7476c40ff804a3b5206cc969105e1edc85496be810b03fc042909701fe0d6407f85a701fe1e3406c427bac9606ba102c005151503fe06c8085000a559206cc5a3010902d6a33879526a102a61d7853f0169021626a8a2109aa0214102834101fe40f40ec827b0152036207fc39d0409021626a808501b21cb42418341143604a443a937b08d6285206cc41504090216102848301f62d0424289ab06b202142358b3a810b03ec1028b45010a2b741a080d909a649b4287887506ae1444ae1408589aa021410280ff03563f4429190d3163503fe07f94ad04090bb640f851508410b8e3358f8881ff13541028085035640f428380ff05c65b041a081d9143e02a60548a1081ff260c1028357040a02140d5848307c20b8c28396c101f6033407f8a5685c708140d580851fa2148c86980fb161d0a868af942a840b13545108a0f010a) (ReplayFast.packedGroup 6 0x178c3fc87fb03de07d40fd8f2128b23b7a0f7cd671aea07bca2c8d628ff701f4a79846b288638323fcd49110e238021beca791316289c5258a7a82a305541be873502a2125c39a80a518321cd424b837d212e1fea1bec4970e6a02943fc8c7f02aa029460b837d0f751fe624b8735014a1fe456147fb814a1eea3fcc735092e055405294af06a63d5a2acc0d70ab11cd60d885f88b4707bc6b144978bf20e5c0aa85f90b46125c0d58a0d0e6a141c48e87f39442598c5034735835628741838734892f174c2fc8155141a0a3c0d887f302a30dc40ab86f505fa159424b966702a2457a3f9ca1f143228748a2882d218e45ac91247ed860e446a3f5cf091ec207ec6ba45f98bf21f8e1b583570fc51fa61b883a08fcf109ca7647c996d251fc5724717943a0c1c3e445f9941a1c5c0aa85f9051e021453d8a75131629e48ba8ea7144d1c5e0aa87170bf305541ab8ea7141a29e453981550bf2289a2acc3690ab11f8e0aa83a08f7338046fe81ef1bf11e161ab836f0e861872384c1b11d7d055614681548c4f050c207451b95821c2455f415582aa0d5c28d836b061a0e7c3ef86270a9e40f415596408c4f0a3c0aa851b073e0dac3ef96b308260d5c39e830d050e0c0431384990aa61b64b20942904ba0cd419d82db0a4e21243bace8b0eea07cc73d462786d61f7c209828f0e7a00c41ab82ab0eda4dfc12681430c4e1e12155c657049e1b8415583348f2702945244785943628640ec87930f0a1ba4510451b82aa0e4c3ef83570e7a5ab41278c152076002c0098287051e1db428e851b1092153cb59839f06021ee4369807513f2588a3dcc7df0e7a00c41ab876d182a154c9bf930503b209343dc8175054a025a3dcc7b9162d1f7e1ab90f1181e1da21eac3d507b2123a3dcd25722a62c4a3aac66b16b91cce51087b9012d055639987550356440c0aa84dd246a4d74882836d050e365c0b48357051e0a342ba8521228e4dfc16e952f08d61f7c18c47e1805e357a3efc71f107615f42c296948e670a3439947d18ace1eea399c733061a1d548a6836b0ace0c0439a839f012e1ee4aba87ce8f971f2c04b47cf86a628e23e5c35313391cd64c18a1d143e281c510950b06d222346e7912e8e670e7c3aa8735216a3f4484b839302860d5c9bf8227049a0a3c31389a7143e1ccc51047c3a25a4902070c16d003203823dfc57d055d1ede00982ae8f2b2f148f947558f7e1e543aa87b68f7f28643cac7c30f2a02943df47c38f2a1f0c0528a1f014a0c043e4c53b143a13ec83d93b68f871e543aa87ad814a28823cac7550f2a1edc50c87958f5a1e54186875514f229ec6de8a268f2b1d541ab828d0f291eb63d687bf861a28323d6c755143e281c510966514391e563ca87ac8f770d4c04b47ad943a1eb456647958f2a28643dbc09706a62b0a3cac7950f6e28e48b08a3a8f6f20fc41687ad15a251fc4ce47ad86a6277a3caca07143e451441690c72a1628820bcc03902f11e4e0ba8a1c8c3b00740088009003218723c2c53721611d568ab87548eeb0e7c7684755a12e1cd614383188e67281c50d908b0fc2568a375c36d170d1af69c1901327011ac675f948f1c511a668958e248c830aaca6c45f98bf20d5c146836f0c7f159c052965a8bf317e42b380a5051a06c41ab965c892f1bd424b463d86aa5492269c4d31909189e1528ebe8c3b4e4ca4d418b831629322fccdbd14f511368ec8bc52991109673582b51cd905862818160872b217c72682c91cad05d60ec8175027a02942b385f882eb0a640ba81d9084a3e64416839500624bec56790cf158d0e562268175884a0764279813d253e29740ba885f06824c5c169809f0d6e18740a18a791c9a43c43b482a51c6a0c441ca89c526fd187621281d9253e0d3c186861d27b63a3230ec1d9084a4a7c7cc8a5d212e20b43dc90cf159110960ec8425027a029442f86c7146d109614c861d084a0d644fd834f014a0a345bd461d884a0d642b3830d1d1a4f6c08f834f004d109684b81d9084a02945e0442583b213cc05284248bf3050c0d88e288be70b3470a45df85921c1a2edc06b1f8117262b485e52ac5129e1cc89de883f4f247524407939259fa152cbf91c510a0e6a28dcb04023772052c005014a29a405280b50ace5d4a103c9810aa63e74313859482a3017c42993fb0dd50386115933a814b05441b680a50e8602d40708207222e5a5c53a93370f0a45bca2d8679002654ba103c0b5014a05444c58207107e20bc3db95970a7a0d5c529956d0a2e457453c4207816a02941b696cf02a203844c595970e862b3456393370f0a0a9433c8a6301aa0d5caf240e182d20544052874306da5b3cacb80b50d1603844b4882f21521134103911705060dd4203841f06a629e220fca7928ce29b2203cacd2a3a2a8a1bac49929410a0e06a86b0840f0d5c31e8a5281c303840a8d157014b081c53d8283040e02941b6815106b205a439e833b0aca0dd453b883f105e3efc8bf81d90aa657c497196d714e90dd63a48969105a20bc4188833218e3efc413885d14ee13ec8bf81d92be24b8c119866b115e22b491183750a2e02b475695d90be50a0e070820786da05a40a883590e7a0cec05280b50aca457c0698207159e20fc416882f101a3efc8bf81d90932154caf88407133e4b8cb6b8acb213e5cc45599159154d)))) (q (q (ReplayFast.packedGroup 6 0x39ec3f381fb0052274a094c129014a286c0948371014a5b7428186f5061a012c1438b0b0cd604ec39281610bb215442268b008277012c09480a52dba0a1c585872d02ae140c1b8830d0dea0bf4b4c8dc90d9e04ec3188b010aca140c0b48974850f0a3435b88bf2aad04ee29d86b7117e1d42094d6dd00960a1c094830705de04ea183cdbd14cd0bbeb6e82870252057c1b5853b06aa18cc21f88bf0c7a570c35b837d154d04a6b6e8287146a012c51296dd0c6604a435b863d10fa217451d866b0d250aae1aa88bf2b5d04a6319835506d65b740b0855102522e9421f80b1084504a61aa8129145904ee1aa815f06d65b74565872d2ad22a842a881610d6e04ec252899909f211ec54a42878096281c505828714350a3e39684a4850f18cc1a8828714410a362819080850f14ec1b942078a76081c1a894992b5e2d1a103cb0716162c04396951a80970a340254155943a4514418882709f61fb45104153959654c45284151a7024e0c0a982f881ab14f49f940a19c7a1cc416382b11c5502062d083b0809702840a8820706d61f7c369835d0e7a1874143828f0dea425c6be95dd060e05540a180d50a9e141c0d595fd0e4e020434c8649049e0974131804a840f054439e80a1060e0d74375854f2bfa43c43668397080d0386895862e80974b6419a804b29a103560a8873d06ba0c1c9c2941d014235f40aa81b10aca0a3c1b6936f050e18743ef833b0d5e1b4c116824f2bfa147406a86f502ae0bf49fa961d0ba903562b2903b0026002c01080d51f4e038487a83d92c3a1eca050c2ab014205441ae8155092e081c18381ab0a9e452439e836b2c861874afe86990cae1924127833529a241d451b8733159d0aae0508307040e06ac4df8151092e4524502835d02aa0da42a7836b2bfa195c1439660814305441ae8155092e081c18381ab0a9e157c8a4873d06d64e4cb21861d2bfa5acc3ef86990cae1924127825d29c20a1c15583350c8213fca688f9d014241d41ea8fd305de06ac3f98413083228d43998aca883310645118a4529aa294220cc5e30f721fac304846b0c3d104e4cc8985133e10644c342078826081c0bf85e8845320049c34207892e104c114815122922b141478abf0cd60a1c39e837106ba05a419d822d02aa114c8af828f157e2864b4c81570f2652bc2f1851b03b2081c37f82fd2c7617447af4229892e104c0a89149051e13ec052860b0ab219ac114883310ba5a241438a08892f0c1c24b86eb03562e2418381ab15ae26ec0a8854f0062590cb599641171a29d45c186290cd602b4349885710b2431c403929324451bae20986bd941a029453945e9958217a451b460b8f5a2b122f4c0a51439156655f80a5143514460528982892f054401896b31316283453694d514f5104e0d88306880f093c3ab430782a20c1cb03815502a20d7418390ad0742104c20386ea88270544209815506ba3a9a209c151060e581c20395dd02ea2b5a183c4970a220c1c20990b9182d104e24b841302a1125e0a8835d0a2205543f4855902a20d7428881550fd205441ae8155092e0544288959714f5104e2a7918b08260a1c03e87e08a2314440a881551d191446203815502a20a3c1ae873d0a22153c8c5876d08260a1c03e86090c1609743f54511860e101c5c34307860e144485c8559851e29d2288c307014a101c2ac8511060e029458b85598bd20c1c85c8307014a0544acb8b1a860f101c0a8828f06ba15643c28bb915ca13ec3748175107e154c41888270e7a29d41b58413060e31a43858ba10d6e140435e47858ab2101c51b85e98cd65814419885d2d12104a2acc40702a20a3c2ac8bbb229229d22acc40702a215648a48bbf15d605d44b488311066209c42e855306ba1f042094559880e05442ac8031177d15662038151051e0d745c68413050e178c7228ed0892f15641b083a0880f17a40a88785080e57743e5849702aa0d7485683a106c235f4b038b131cfe30023e5c35d02aa0e84aee8361215a1f2c5b18e7f1afa31823e5c1d907420d8417f93171d6117a60a88407215a17a4b0389d88bd3054420395dd02ea0544b0389a6880f1f8c2034559ad62104a203c15502a20a3c203854f2316104c143860900fa590412e87eb14ea178c3f04407851e29d420984070f0a05442f48c1d182e156458b45e98bd2057c3e593092842306a3e5c35d02ea20fc2a988311066209c42e87c18f8218a4b9186868bd3106458d440782aa054414785e90a9e462c20982870c1201f4b20825d0fd6101c53a45e9851e29d43c289dd134e27642f489e08f0b00c40a847358bca315a399c0d706d2382a2fccf191ace07ec76f4151850e054224bcf4103b10d5e2fa95ce855b304c39341ef9a7e34b42518cce81c303847e4901b00460ce415680a682a3054452781ef092e159c1ab91650f75125e39a8357014a0544524437d8aa205821abc151141107be51f815186ae05440f7836b229a17e40d58567092e05541be8507123a1ccc04b96630f9d0df60a881ef051e45341be85f90356159c24b87330f0a28e45668ac902be1ba4a10478582a207bc24b8567229a1eea1bec49702a207bc8a685670f9507be2fc81510356125c0f79097051e0df20f7c5f902a206ac24b828f06fa17e40aa8151072e0a3c0d587851b46262c84a86fb2922289c53b8a7501ae) (q (ReplayFast.packedGroup 6 0x282c155830714ca22ac3dd430785561d248158a5e8557282c0028a550052294a147d5b71f561df2146c3650e5a480a13ad64504ea3c3411e8ee684eb08d41218f3a840f071494141f19aea07c479041df99f634d40ff8c9882f32dc40028ad282e70bf418e82fa82d7029404b416187d6552a0aacb2d06d22b620a9d40d19f5052667d8cef196d03c6078824304823692078cd95048e39da06cc5f31c39033611d8f28805f090411d8ee6805345940178293019a0dac014835900964f449df868711124dfa066c04b01e228f406c802f061a0c04014873d05320d641b5838102a605242a980cd0ed5054e73d8ebf0d620ae40bc8ea505b6562a078c0d906d60e7c7608e7b01e2072c57640f1869e129a06cc0292db200ba066c6b714160c1c5318831104e03c2014c02f052600a40178299143e012c5328567019a4efc444834f051a03fa066c029005e27fc50f836b0ace0a640258a65069e0a347608e7b03962de2017d16506d6012c2b380d902a60d6401790c5019a0a546cf8155073e42e43848da91d8239ec1208b0b06d22b520aac2951d1a06c42ab8160805f054c1ac836b0096159c0b3830b005e59cc10182f51fca40640a1925102c247540d89638805f059c185815302aa00bc0b0c73d06b20dac025856502d2457c229833b207e4d84971857b0ed257c4370402f86160d641b5802e82ab059c18581530e7a0d6406c836b0096159caee960703b2050c9c281b1072a0cec8af8155243e286c2ae8f6482ab4c5c948415381b200a450f40d986d600a402583810ace05d4052849901b206c40a98a6506b21cf42a9876d1d1a33ac14a86a5277e06fc35c833505b61dd20a9c0a50ace06c406c81750932012c0a983590e7a43142a9876d019a33ac14a93bf037e03d20a9c0a50ace06c492e80a50ace06c401483412c562b441b48a3882a3107496440f189f64b740a940d980960364185829e81b30dac31f8399009600a41ac8a65014a159c0d8817506d63ac414f80d909b613742818fe525de12e410180ff1cf64e2c17740d986b20dac02580d92ce6494415540d999d63ac41ac804b1cf63c5415982cd0ffe3a941c79231064612d40798286815702ac6ca402981b2012c0148175141503668b2802903b205d47cc882f2152288436583512b5d00be2b3965a805300a48b2802f01e2012c06c8a0a81e3012c0528a0a805f00bc0788151052a012c85c836b11b6073c0e880070af2079c1cf8fe482a300bc14a80f121720e7c0aa80f122be034c052802f22ca00a44ff898302d2159424c804b08a6582c0b0855102a205ac0e4805308ce4dd20b5c09525c63f34299416195e61c5c5a3415186a205420aac33f01e1054629d87490c524e2c0a883b710fe0584ade40f1805e0a540784151ab861d4c3618b6c81e3459401480f102aa0d5425340f1805e0a648b2802901e20552094c4fb0d860a3a078d1650052012c2b380f1019a06c46d489f522c227ca078c56703621544014836b0e92012c07884dd09da236c0a894bd0c8241349c587ff246208c474b40f1805e1d24014835506d60e841b592ef0aa21264b158ceb01e2530417a904d0baa50f2078c32106460c9474d80ff06ea09d413b869d01e23842017c02f014a012c5059165005e02944ff94c9105e42a48af80d302ae04a4185837125de5a640ef80290e92012c2b3898306ba582c103816b1fca082c0b9416b809605ac1b942078692081a1b9cd9102d2159424c804b0aa246f4826857b077a1ffc91888551d290d76017833f873a42e2094c02f13fe059a017c02f052604a4014916502ab05545044307907e298a155d1d70316148429182ab097e1ffc4988f95025e545a155d4bd29124c84980833e825300bc14981288317475c82241298052062c8b2812882d719842a8816a8317062c1aa802f0ace0a3608f839d004d05ae6c882f72ab64e2c6219383270216547e4816b0c360cfa0c5c355094e0dac017802900960e84758828d09b6137428084b9031603fc9df8e7a851b236c3a48eb11cf6062c23d866101fe0a1c04785bf219a033ca5e84008317182476881fd0315059e025829e81eb3a449e680f4805f4594014804b005e282c094c04b01b30c1c5be916116fd00be0148567036214ec025802f2992260c416882f06d642a406c830b07420d043e495c51441036606c850102ce236caab8e7b03962be206cc6091da20a9c155402f8052159c0d8804b06aa0dac75f802f0a0204a41858eb101b239ec8eb82032cd659cc9b5828c8253159c0d883550096236c73d80d9094e3ac206cc2cd059604a2017c5670362012c06c802f06163ac416682cf056e39ec7148ea5025e24c2017c07d1abe1b0c0178a4c855714ec57d8b3716ca18cca2841678e921adc15583b70cc203340b383498d862d0a177c2cd1db10aaeb7789b282e70d44013412986aa47d4417883f09a656bc43f87bd251a05cc4df40d981b2145c39684d302524512146d12305f90a1e73d8ed5048a36a209dc2cd1cf504a64178349215218f450040d986aa129484684f918a603644f740298252132c01486f5061a04a4835804b0a0651549e88567053204ea0b0c4f9142104ee18681b11d6239ec3f381fb141100a6025916500520c1c51240298dea0c34094906b0d6e012c281945527a245942b382ab0532109c18681b11d62) (ReplayFast.packedGroup 6 0x3400d8581038e0e441cc81e1125a02ac32e8a750c663d347b182b31e1902ae007858f003e0e44006801b0b02164c1cc81e1073a012c15581c105320a5444a89170396031c05588e080e74e4c0e281c1038e0e4c0708073058a0ac477740e18382071c7818f4905660e4c7ab40838af24e72039c04b05563be47ab82351e5101c60148a74803b003c3b481210a9e141c2e3400f801e0df400e83d511ed003e1be800f005222c2007c00f06fa00c4010c04b0556005e1a78096801f0df4025801706e20e9c007802100e2363c2a88db880e3012c00b80710b1a15fc0398551067d01ce025800f0b1a15fc33181d7009609b402582ab073a0a1a00ecfdd002f007403980050b220dc42bf830d0db6161c12688fb002e18046028f86802f005c235807080e7005c038847100e60c344a0804b002e16342bf865d1bce247c122407380e60dc404186c1119901ce00b807108e203b4039859106e215fc18686db0b1a24d432d80e081db379c00b4073882e007400b807101da11ac03940ed8afe0c342c6865b0b220dc436d80e1809624647c5407386e224fc49c89332aaa24f200ec07108e2005e186837100e203b40bd8231002e250449f8939126a1b0477b893308da0c34076801712820dc449f89390d8208c449a85910afe1b6c2c6865b21ee24f200bc005061a23f403980e1046205ec00b84fb00e24e544168925218e0e54aa1895a802f01cc0bd80e109f600141b98071027a11b42b5882d218e0e5400b824d02f6007477b9539124d0076a9c8922802f05ec186800f0042007400b89672e8e3bdc4a7439586ca47ea09ec07300e219e433380e1000a05ec88588fe80e705ec07084fb000a08c40398667027a23ac47c837591b247ca09ec005027901ce002830d11fa18bc1b880ed061a15fc118858d0cb603842c886db00e2161c03980e508de044c300968507ce393c360890a80e70dc4186817b06e603842bf82310b1a196c00285910db6003c010801d002e01cc317912b09f615ac41690c7074e1b047c08f8b06ea25540c3929512b50dd631780d30c621074b54889e81c308c40bd8371061a01c41d3858d0afe257c4be895709e60dd432d8977275a18c441688331efa431c42e83af030e47cc4a6897f0cce11bc94a80e086eb05ec1b8895f0462255c186807108da2534b3e8ef6846301c4233817b01da0dd411888e525f624e2118c0ed046218a40bd8373000a23e41ba8071253a118c473437586e223ec002893e86e70c3429b853b12c908c620b8231049a05ec076830d06e2001436489410d8224fa126c30d06e2003c010801d002e23f447d86c100e508c61b880ed061a16442bf86db1f1608c41db8233074e3e042d0841702f6093479f83730546097c12c81ed1bca3c44043871086e73cfc11983a71f023e2c1b8858706e60a8c0f6837504b651641098de51f0e35ec3398e8886eb0e9c7c083710b0e15fc0e48f11013e230496483e11f32180441c8f870f625202126c37101da0c342c8857f0db63e2c1188233074e3e0420b817b00e2161c1258249049a3c44ae4846908c614d4151860103da3e1c46092c9288e0f947cc8d7b105e08747df8f6727aa12a2118c371061a03b42c8857f0db6163400e82ab06be3dd411e82311e7d05ee31680ed81da05ec47b42458b220dc42bf830d0db659f47c5417b81da0f5209ec30d11f903b602582ab061a05d44b9835506e225b407681d90b2215fc36d800f0042051c0eb917f027a2074719817b10f609143a9430d86e20e541d48005061a25b40ba893e861b0ea40028395061a0eac1ba862d120a251441f882d219e51fc49e8df106e50dd61d48395061a0eac02582ab02ea0dd414c896b06e201c42c685870afe11a423789530cbe363c3008c090c6a02c46ed437586ea1a621d4c395061a0eac0078021003a005c47f807311ba23dc1d483d58052238a1d4cf4111260dc447d88e507ce42ec33381130c5d0e561d583951c261a64186c30d009600742c683590e7a0ea2186c30d2e5218b2186c3ab001e008400e8017014a23fc0398371014a23ec27d88e51f3220c4413830c87570f541d5807111c6417422d915e87ab0f541d588f70042005c007801d00e600c44728f9910721fc446e83712afa23ea1eac07108e20dc423586c50d6e0eac0078021003a005c47c88fb00e6239ca9f8de711d50eae01880051f190ea6118836d1d1d0dd603883ab07520dd21dec41d15390dc61f5909706e10ede234807086e30dc4038846907aa0ef431688b506e201c43a483b7000a23e4475972d1f3220cc42e83eb0de246fc33386950e1a0aac144846f11be179447343eb876e0dc408a8e2487ab0ef4b9783b706e201c423781150c5a01c41d583a908c2199c1f5800511f2239c47583d511f90fae49e8935126625041eac7950ad10ef67098370876f37c41b8439588e201c21b8c37106fb22d400288a486e7224c002889686e3012c007857f03ae0dcc2c6804b003a08c42bf837d0cba0dc21bed09706e61a642c6804b003a08c41d5849b0afe0dc4a26865e86e3012c007801d018e0dc41554375a2561a8c23043738b1a012c00e8231001e031c155857f0d4e0a540e9837184da0d761ce8e96869305d404b433fab92119c32e426d8b1a007411881c984da07241554325ac4a39ea186c6e9226d0c1e1a38f568557))) (q (ReplayFast.packedGroup 6 0x8cc917475184664be239fc2332acd1cd611995be8e67412c15541078466041a398c23324291c5e11995868e2308cc883470f8466576a386c23320a91c26119926a8dff08cc81a46eb8466356236dc2330f2d1b4e11994408d8308cc9e846b984664b7a35ad64105551ac6119919a8d3f08cc971469984664c82344c70f05551a1ea8082aa8d0708cca4f467384665392332c233265d198e11994de89b7136c15546618466517232fc2332825197611986648cb308cc94b465784664efa328c23326451936119903e8c9308cc7ef456f846615ba321c2331ff118fe32482aa8c7b08cc7ca425d84ba0aaa0ebc23303ad098613082aa84b30964155426584ca0aaa1adc35b0555096e12d82aa84bf097c155426384c60aaa12ac2550555094612882aa84930924155424f849e0aaa116c22d0555092e12582aa83a308cc0e841d38466074a0e7c233039d0a6e119829a853b08cc14e429f84660a7a148c29105550a2e14582aa8c5f08cc330462d8466198a067c233019d183e32b82aa8c1708cc32e435f84660d7a144c289055502fe05f82aa845708ac1554605a74a0aaa300c659055517e600b85f3ad660aaa007c00f0555179e04288650db2512a062c0c5055500860108a1a899748c48dc93c10aa20232063c053018e132c047833a8bab045c8c445c78a9e1dba2d1ca09016229122cacd731ad208ec6a245938dd24e3a212c04b06b2367a200cfdf277e4f0c20042e581522b1411480a9084a2b0c02582ab0b2621d41724593a18e422c55f442581522862172cac30d6a2afa114c22901522b8c05489ff162508a60548229176a27fc60c422980961094155410f821e0b92007c00f0451081e00782068b23003c9d5458d801e1f0a0a0c00f0281049e00781268b0f003c9d74581801e1a7a2bfc00f0e7d029e00780a68897003c2254015801e00522acc00f0d0500de00780368aaf003c3264543801e43d229dc00f0eb114de00786428a37003c8fe44f9801e443a26dc00f29c1134e0078fc48997003c80d44c1801e3f0a0d1c00f034512be00792c68953003c40044a7801e421224dc00f1109125e007912c88c7003c7e44453801e21b2226c00f1f9510fe0078fa2884f003c2ca4023801e008a172c0a900960aac172842514310b96054804b0556005c5b0410f821e00a4506916114f10b8e14c82a7873203ca09bd73d2b6208e4307410f821e02a46408029183d043e054804b0556043c2128b62821f00a453d40a9853211cc09b80a9021e2b2a054c137090a0a642398685015206b402582ab054e0d5417182930532182402582ab06aa5b2c0d6808505ca11fca75811d02463b347628d5b1b4e0f940588c4a85cb18245f084271d990b8e8568ac8854f0a642398685010a06b475d4137890a0a64239868501520a4cb6581ad010a04dc856847f29d6047409182a7215a182402582ab1d9a3b146ad8da707ca02c45ea8c4c854f357ca7591911d920f94335866d189d04de242829908e61a1405481ad00960aac1718ab118e22b4454c8137159a498c33087ab054d0b8e23f804b055618cc0548355053206b404292c2854f0b9455240a988e611fc21f848514420a6414996cb03b206b4042804b05561a1417190ad0c120a9c08e8ddd1ede3e14123866b01510b8e14c868508fe121451096cb03b2012c2a1866105c602a659a8b41169a19c4054443f88fe2884149829915f219ac2428af12d96076402582ab15e618d4054847315e9109e2138c830bce3152213c5e30e6910961aa80968847005c5af441983fe39b2209c7eb082607f40ff8d6e8827465c77c4407823a1112200c85528b90a9e0f682a716ca179459b434980960aac1aa834887d70d441a18b2a87b7162c2be804b2c2e198a1cdcb8f000a2b72081c10307b6012c002839a87cf0f8430243d583663c5206cc0d907aa0b2c73c43d59d5e0b5c73643cf879e1a2421243cf9c3638741598e1481b3036471343b78b6257421cac1b5083d0e3e68b8cfb0566342a177c0f304c20d7a133ceb105de39ea079c04b05ee0e7407995cb071e475c133839487574f5c7604395881e07621c7c04b05ee03ccae5813f82863d6209dcf11046e3792079c04b05ee09b42a8813f01e652941ca865d23ae186c1d440f3827e09b42a8804b0556099c1d580f3095e0e74758813b071d03ce62180f30cba186c0a943ab84ce04fc19383a9873a012c09e82aa874f377478482371e6d0e562a897572716130209fd31504da11042a8804b05ee0e549c584c1007e04fc0978f44872b09b42208551073a012caad82f7285a33ac007803f003649141e74197a6da22740cb8f9a87231364273872286fb096c101941086e74d9c18e813283eb17e445081f50b450dc61b0804b06e20aaa0a5c14b046a20120a5cf03047636da05ec0bd1e0636dc1238f0c817b052c05e8f708297090c0a54371ac560d7673d82351d350cfe02580f10555052e1208de081e303c40a5430d85863aba136d7171d0a0d64025808502060aac0148a750c6a18cc603424d80960d74155424587323d12118c08521b907867948f63047e372a076c2371df1006e076801b116505ee32882aa827b3a6c73d82371b5103b600288a281c339ec75282c11db102ae35381c880e722e444c401f81421f5a00dc07306b2003c039804b0556164c2c781c1003e) (q (ReplayFast.packedGroup 6 0x1c4402545a3852a012c2d187c3035a11f402596eb0f6b02143fe47878b721e1ca5987948b4744741cf8397052a06b423e804b010a1ed43cc84832bfe168a3dac295035a11f402596eb0f6a20ac32b883b9b8608f611e8de09057091c11d86571e751ed60d6847d00965bac042802f805e052e0a58dc2805f00bc02545a380fa5bac3da85a31ba91eae31796eb2cda1eac6e8482981520a7a412c61b0e711efe0e781d100161efa411c43d2dd51f063e0857d1f2120863cb80091c950d761ae8ebe903f1cf4b459344870b0da41c2481d89a6424c011450f83fe33e21c2d47f105a4edc287850d0709206e75f8ed5048639ea40cc08f0065202e07b96ea894b11f4b75418988120d8c06f84a503124ac426895ba874708dc1d1415587020552126c24d03910fae1a783ea81430d0405048098dfe09822e3c0850b8d0b8e1ac82e28e7300cc02542df85be4c1a0e3c1c70d5e109a315c3991075029e9c980a68ab352ec315453f89ce156227ac81b00e10a36241880b000a11f427a8471142e284c4518a11142a1ce41e8828d143d13d623884831016001423e88031012285c5098a11143a0ebc27a853f21a920260028a1f100b153c39e88049007001450a453f903e14fcb9a473989ea0ebc39c84710d6e41cc40f8803101241a450a4809942a14fe40f8809103220341d7853f1f6203e44bc480b8912013a147c0df0ce20a3a39cc507010a08c43b491790e7214da402c08517d52006254876c8ffb1a9c05e44538a4258da029c05308a5169e2d387bb16591fee03380228ff302144268ee9028604bc9c4474d9ae635ec3a68d7686130c2450e438187020d8c1b286108fe72ca40528c388fd70c143f547ed84665baa3f5cbf7014a2c32364c005060a287205ac3270169130e14c826c8253012c0949157098504a60949579151104a61a08b2902522cb2261c04b14d112967ec882d0f8a204c9d684c323d9102e3f0808500962a140258a29051606543f5840b0d0609841a08ed11daa4a7c3468a831dae1b3c36a84a50d911fae0258a0e894b021454286b700360d0429e8a2915164a7c54186d7095e2a0406f856d202220b426392af09491fa651486c98d922a323f3c00503b62b5a3ebccd319ae0acc66a440b8bfe17f414480850bea403c341825f0e3209843f387d7079e12d425b840a8fcf0214341820d0496012c18e8e9b27ae135220fc41f1d611f8e3f094311c511f8600281db140d1f5e0a183ce8d7b021435e4771810a06e2364cdbd15151ac60a185148d232cb45958b1f164a21e45904683810a012c0d945f98ec201ca2e9cee71c760b5c79f419f85ba0c8c18e819e87570eac74d456984e63b7a22bc56108ad0b066858cfb05823502275ced71d3609cc745407380e63bbc2758f4e8a2b59e473d44eb85ae390a266c1db164911761a0929f0d910e2e6698cbd057e33521a9c25f004a16fc190857b0d720c9219bcf2505823cfa114c005142d076e04281db000a28620edc0050ba60d041b384cd0715065e6cc844482c75c6c03787208237130c3b841138b6a182a085c6b12d2d03062a08b0c816b0cdc39f400388d2000c2408684800702d423f848100e2030400280a5187a042c264800306a63dca085c66908b903062408071018211a440d40c1890211a4342869080070704060847f0216120405a851516de01c433581131bc6000c1af8f73048e08ec7c48edd1e79000e5b7866b1bc603dc20b825d0492000c7c481db1e79044e2348684821711fc0858259032d042e08580050902044c20b82290e7a046c2348d9900e203dcb35806f0d0a206c6f18f3d1efe3e14b49808702c508a608584810f0a00ec1a18026832f1804062879310aa0a243ea410b816a042c2fc8b248217120408980b503820294085850d0a261cac2f984691b32065c3398683001608a4af6847b0ad108a60b487612c7e0cec1bb903a832f01c40528469165a15543b3847b0d6e2c742b4907907722ca208dc753262a45da085c113016a12040e085f31b32046c060c0c10186146c085411b814a01c423484eb032e2ca477283890286364c71d823f08f6046c349419789f62cb42758b212446222c446881300fe15ac285847b289e2c72089c5f30aaa120434f873d289a11a4271868502261dac3b68d230ca2095c0388d3d199e32d40b8881a82271a7c18f920d0226065a05acde908d212040bf8229016a1a140d3807110363b5a2b4c7e1164a2c8458e84eb1b563e6208dc85702362d8c5a5961101a61f5a08dc86100fe215c4068f9916b62d2459886690ad2142ca27410b82d2042c08d47e190ee029461847df87c6001440d479f8a861e7a3ebd15f0c25145600280a51875132e6e38d93058637920cac1950ee601c628a8071004108ce11984ca818f08cc06345d584661752200c23308011f3e119901c869b08cc1a642ab84663572103c2070555062e119818a8c3b1874155404b80960aaa3d7c2330f5d1f2e119955a8f9308cc8c447c384662222029c23300a506fe11981be833308cc0cc47a384661e8a2dec5bd05550bde11982f68f8308cc42547bd84664f0a3d9c23324611d16119874488bf08cc22f40a7814e0aaa07dc0fb05551eb6acd82aa806f00dc155479784663fca3cac2332c4d1e4e9ad82aa8f0b08ccb3a477d846659423bac233280d1d6611994f88ea7) (ReplayFast.packedGroup 6 0x10b20e7c081237206b4601849900763fb427084e31a564aec6988c950b720f941be82fb14d506b6b82825a82e302141a9839d2411020604082110f7a096a040c211095605c412c971b2cd61c5c3888081035a127424f84df09c2138c26b81d506420c7415782db19fe32a41378ca08103126401d8fed093a127c6958081192a4aec69882af05b60f9467e81f917ad06b60b8821104b2073c004962f0af608fc0198cfe82e308442558499093e06b435d8170835b14ac28e85b9035905c6294851d093200ec7f6821109561114296852b093a127c07d8171055e092491d40fb8a3a14b424c803b1fda14ac294844502e20dc201dc03b0faa03ec3a4803b093249e42dd849d0ca6084c23c847704521b8c01392b51a710956047802281f700ec07d82299b32096207dc499007616ec24e80fb09ce1b8c01d849924f214ac3c940fb81f600ec10887d481f7139c114824901f508a61fd803a81f7165c11484e7093200ec93c852924ea345407d8479004e0b2469f42298076366426b85970076126493c84e10e4a14ac025860504aa08a429b848d2de233922cbc3f9007514de0d784850365139e6cc803a876300145a2437184920cf20b8c52b0a3a1dbc0b8837104d24aec1d8824719650dc624c8a9d16b221dc31b834b1a3505c6295851d0ede12640b883b103b20dc454e43b184d24aec1238c9b094632b21b8c499000a02c461a8355194d0af615e826882e3333465981711a3d0af615e8ccd058e344a15ec2c905aa330a114c52d0a56127424f833b067a0ddc15741d5993632cc1618ca28103332c69b82c31a0d00ee24c849f0d7608a426f84d700761014354806f042a012c12c824904ba33fc0408125054502061f08c9d19be337466c8cbb010e05c4040403b84520f8401d86392e0a084cb35804b049207540918cff0b2e0af464e8cdf19ba336465d808702e20ec215ec1b909060a8a114c4df09ae300c12d9705080906b63b695ee834b07641148a828297085439340f581ea052c0d281ad2cda012a0d2c04b057a03d41cb814b00960dc40d2839d09ce08ec9dc8f310b6a109436d82031e7a09f478944e78096000431c93b887b72d840148b1884371d2c59f80af135d052e35380f5072e012c0a58709034a0dc46e18de304ee375a0a5c04b0b6a069407a8371073a052a0d2c0f506e2012c30d83db02fe06ac10d84e7034a18bc31685a9073e4bac3d385e8834b03d41ac84e7235e391c01883db06da069c0d5856500960e7c9b081a509c614dc387864a8a6f4d843ba85368c97012c14a84250f2e4f0442644e787b60db42b2861b009616c4316875f26c25af40df421b81ea0e7c30d804b043618b42d885a90b6a03d41ed81a706e204844f9839d09cd086e07a83db034e186c1b8804b06b2192c4f9821b1b1658cc2d485b1073e139a10dc0f507b6069c025864b13e60dc41cf821a8e1f154c0df421b86b20db40d381ab0aca012c34f870f0e7a0a54352920d084a138c273875f0435192e1ac836d034e06ac2b2804b0c960e7c9b092eb0d3e1d7c9c2915f103d192e30d877d00950f6e30d80f500960f6c0d687fd0c9627cc3ca877d8efa58ca3cac3db0ffa03d40d6804b0c9627cc30d911d01ea012c316877d873e0482325c3db0c96153c025855f06e2195e65a81be8c970f6c042861b01ea012c31685b50b62192c1cf884c8c970f6c30d804b0c5a16c42d9944b27821e5a313ccf919f614ca1edc0f507b606c229bd063290d139e3cc87a704823be478884c38e0a3c221edc12501e90eae426812f1dd103d602580f5057b1a9c31740f5809603d430d82bd2c6616c42d983ab0aa6189c0ec43ab81ea1e5415ec0f50c361ce404d8099057a0d6414a80090c96195c1ed84c307560ccc96544c387b603d430d87390012076446393c1081d0f6e07a861b0e72026c04c82bd06b20a5400c875b07561d7c3ad8393268a1abc31595928757071402583db2be214dc27384e50d3a1a941c985d7268a0b6c3d142bd86b203d414a83a106560af207ac04b09860dc41d580f48caf075c02544c387560dc41d443ab8756012c14a86568757012c136862f06e24ee421282932cda36a21b8d31506e109e613c8a2086e3095c261804b2dd604641b8804b104a012c3ba96eb0efa0e4c1cf829304ae079c1d5483f85b6321a1b8c3710741130e13084c32dd520f61f28e8900565c0a0cbc69f1042065a3fdcf9b111e146a02dc05b00e910b627184df093e1fea11ac42d04691ff6025834d0c5e153c3cad4e721e11e1e68d8caf048233d211acd811afe08d46c1402f80964e5c017804a8e073ebc3c1865d09c23142303c0850a9e50ca2d1c69f06590d362d18085107a0a6423e804b2dd60d3430396f30d4a03c2303c34d0b4620f430386a52de5181e2d18085107a0d3414c847d00965bac24182950e065bcc30385af0f2a5bd21a6c5a3010a0a6423e804b2dd60a54241903d0e061ff42128787069a5bd23fec5a3010a0a6423e804b2dd640f438187fd069a02f241dc7991076091c11d8f34907b1224353808508fa168c02596eb2dea168c81e91b100961f0c2d1847d00965bac04280f090570024019482585325baa1a6c34d29291ff623e804b010a1224b7580ab21c211c42a7847d0c4a57f4412875b013246ca2d1c5a30d4a06b423e804b2dd6021405e85a3052a))))) (q (q (q (ReplayFast.packedGroup 6 0x21400b816103b618345738611241e10e20b0c49d1651005e1a08005002e0bb40b0842c8a53084438b430d9d3a0c3470e451180560f9402887d32e1d117632780f4872b283c0528a848137046407f408d82da0234299809b026d0e3e24c95ac84df0e3c69d8cfb0642340212dc35b010a012c28883951e8a0c74190825b068211747c8852b0a5205ac4a484a31e523d6c824826f1e3114ae2c2857d05220a24301445d872a012c042845d2ea614a60da826688bb24347a2845d0d06099a22ec31d217204441504395872a021422e43958b563fdc12d86df09421c4c952905b254e415c1f081ed0a52012c042852b214e0a241ca452b80961e2a294cef91faa3d72288c25b0e8613c402580850a221c4c923851d8366107a288c25b0e863d14278c12f063a516c3c1425b84b63d6222ec04b05160a443e3916884b716ac13094391fee1d8c35a40fb81f6001412d416188ba057c0b0449d810a21dc24e8b2c85db2ca41768c3289cf159404281b519ce334c1668cd689931b2450744a3abf22c3224ed20f1649125e0428b2502522caa246c085187204a424642ed800a02141a087f305da2e62247cb57000a30ca0c2c08506821f9c0c28bf688af1ffc0194145808a0864210814488a352447278070888b14cc31382d7199d10b60428b9517322b6497d843888370f942e0806d0bdd0ebe3fa85c103f25c1a176d29f187103ee07d89b6816b0c7c19080b4803b02b42a3886b26220ebc176400f8a9e141c0428357003a1b340074403a0625a7a1eec01b0d9e1b5c3cf83dd084d0da69b486e12c664c72032c06500c63b2ca6e413b82763cfa147c369051d0df6254843f0ed90dc607b896103b6252a1a9c6f9135202bc58f43458dea141c393433b9a4633e41218d3885ff125c3c040cd819a1e9a17ecf63048e372a17dc1f91ccd0af60028b1084f73c2476f81f91ac500960128e9719c21d12134c0250805096e07d89ec847f3c3c79e82371bc501b61f28845108e1fdc3cd8e89015e01b2114c08f019d074e84a86fd0dee012c042874306de52440e9862100661c0c00c892a83a702141b78743212a1bf437b8756839f012c0428274838f08ec74d41739f161c147c14131823a5baa027d097047e1d0c93f804f039e006c378854b27f21b3c257404f83a6013c15181c7061e08fc283874324fe073c83886f102e65704357813108ad05ce0e9804f054608fc283874324fe050c378814b010a05cc22b82292659071e37885070036074c02782a30e8649fc11f93a1095e1bbc0e7867b0cfa071c0a580850286007e00f8e3c829708440a5423f83a6013c042877b047e42b42de848f2c9614da0b9c17304b633041688cec84b70aec15c8cbe847f013c0e781d30e8649fc0418fb504f640f43714229ad9e064c0d741ef810a280a0e9c50708fe013c0e995e10ab5074e0428a03039e013c23981251fa2148493f8fb5207a020c37141cf809e3b0ca2b81cf043e074c290927f20fe12143bf41d5902611420e9c1cf024a3f420e7d4571d86013c10f81cf0a4223c47e841cfa05e41c20b9cd0319e20afc662404f809e03562448030809f592c84b80f7035e5672018c173039e03544cb804b00622674027899f0e5a03ec4c1835503a600843d5866b2b72498c43a85931335074e02580fb0062267423e899101ea18dc7b841cf81aa265c0258031133a013c4cf80fb0356260c4c2835506d20bfa06ac04f133e00c44ce872d0a2226141b480d51305013e3a1804f0b862632018c173039e00c44cf41cf839e260c002898d03a6266c85695dd02ea265a0e9c983000a26340e989970052262a0e9c6e90e7a073c4c18005131a1dcc2b3854f0aea462c118834d2bfa13c44c786b7004203d42f084650e0e0d144c941cf8ee6260c0e981b10ace005c0e741d393060014052898d1d8e265a0e7c04b02e7013c4c640fb81f6262c0148085037242e420d81db131905c64dd81db13ad03ee0428773099226ba01dc03b09320692040c215053900ee04080fb02e244e424c803b1fda07ba04ec1250ef5020667480fb04ba0704295809d0d3a02040208119018e0e5c3bd408181f609744108080813b03ec12e809d001201043cb808182e203ec12e85b50102126401d8fed093a138426b8cff02e61b84037872682e709a411d8cad039e326a04ec0fb0c7209742da81c10a5a14ac26f84e103a6085410185d7256e0cec894809d0232208a0b8c17101f502762968529013905c6339825c81f7126424f86bb01f5027604e842c81f7126401d8fed010205c428e82bd0a5603ec3b6971082e305cc07d8081093200ec7f6849d093e1384271825902e20c8418e82af19fe0bf411f8203195a326c36081cf894632ca0b9c0fb0102126401d8fed093a127c27084e324e24aecb8882af257e05cc101971a835b1d4c12d40fb9a7206b4296852b01f6080c7f48cff067a096438b971b047e075207dc499093e1aec0d6852d0a56073cb3580fb0b725c3419e41cf8a52147424c803b1fda06b4222852d0a56073c12482590679073e04084e109c60bec24c803b1fda01bc0e78d0d194a323c687841d07ca2a3a0e7c49900763fb40e78229056a19d46824229893200ec7f68cc71992322c20e83e517fd073e24c803b1fda19d465641ad838214b4295804104b646e40d681cf02e20cf47f4808f0dd6) (ReplayFast.packedGroup 6 0xd7c13092c91daa10748dd4139808a00b434c840a826303c4012934b2d361c842ee8420804b021409c802502621472012c025260904e604281b304ce04c6012831281e312f400280850fd22a12075c045043102ce7308e630d1a3972040c08104b9003e042830f01464a8400740a984221f0a051c30f0689027639e8230811342b4044801f01390226402847d02620222050c08f0f5d02263da8507003e028438880888143117c28382110bfa0ab42dc926081131b0402ec5ed0e4100be2d880b6803f02140e980a9003e00bc931805d00965bac07a833e80bb007c01790ad0a0e40f4051804b03a246c403782ac805f0224025805d069e0d4400f80a1005e4484a428afc805f007c81e81d30152012c36f802f08ba0a7a050c01f207a46c4044805d003e40f405181430ff23f5c0504089809601741a7801f207a028c04281d123620e841b58a0c80bb007c81e80a303a602a40258085016602240eb81d10da6001c00491b1074200c40fb80eb00ba440a044c0b3003e40f4051804b010a157c04486df071e00bc2a781bf27710226042801f01e203d421a903d011103c6042801f009603c4059c0a300961ae401080b3039d00be00f903d0146006c36f86e10b0a00ba05cc275009502ce2df801f207a012c01086070dbe028c35c80850b1602cc77483a12ce22132059c01f207a012c0e980a923620a7c0e980a9094a012a010c43d01e9007e00f854b09fe02cc07a843509761ffc010804b08be02143cb93b88167007c025845f0166008600f81d30152012c39a84032dd5007e05181d30152012c042856703b2050c00f8d9903a202e414a802100de056c016817902c6256409c846501ea08147274179a242056e051804b003e07440a180b9010a080c1cb806f0d720a548d88d990356153c0bc88a70eb6056c7f296ac83571b7c28382ac8173028c02581d1052a028c02581d10d7202e40d5854f032e05e20d5c0a30096075c004889b0e7102e60e980a3009607440eb80091b3202a4042806f0cba1e5c0198451017200b410240b98a9a02e20adc2310146012c00f81d10d720a540bc80851b32153c453864708ee46c40eb800b000e06ac00d855f08ca06641c786e123aa161435583df09de0cd41b5815a83330d5c25341798a9e46c4051804b0036021407a8769005e0da4283835682c7074c051804b03a246c435c8d9903b202a404287cf00de405434286e308ca00b441d81628273113c1a484f4803f0e7c3fc801f041e007c09c804b03a602a4b75854d2bf904e602581d301525bac2a68397014602142af889b0dc65744af786ad0e7e0cd2017c0850a9e200200fc085003e03d40e486070146012c2af889b0dc657bc35685710e7d007e05180850a9a007c36f838f26d250cc3ad854d009602142af873f005d007e23e854d073e050c051804b010a141c09c81790bea007c051801b0d5e574421f860682f311f402581d3105104e600d82ad0e4e0664379837c81b3226c01940b78c36182a051c04b016e117c0a181d30ace04e401080d9010a02dc2dc85b50b5e012c6cc845f0af202a40e581f303b25bac0bc91b1014609a2102c04b2dd607643b486c702c507ce0e985670272008406c8085016e16e42da87690b5e012c22f857b0af2119433f8e4f098a07620e5c1d30ace04e401080d9010a02dc2dc85b50ed216bc025845f0af615e405481d903e6072cb7541f3809602dc22f81d903a6159c09c802101b202142dc85b50ed216bc6cc857b0af202a41cf81790397119433f84c51c9d05e63b481630d8e20ec8318e4e8273036404280b70b7216d43b4804b1b32117c0e980a908fa0d340ec96eb13e6050c09c416393e604e609c95df06a22daa06cc085016e16e42d7804b0afa15ec00d92fd0a0e14ec39087bf073e0e4c8a38574816f02dc07a85b1003615e42be852b2672074c054804b0ff246c414f40b78af6012c04280b7103209d205bc04b0167021405e4063890a11fc1e4402d842a5bda012c02500c60e6406c9157217200b41af873d07320d7c0bc81cb1cf6400c3ea87172e3612ac6d4840f1d923b948bb83bd1da900b607b826106b60a4412f824b04b201c473d8ed51d3636a401680872c5a1f6c3d280b7016618c410240d980c60e6401280850222479a031c025010a018c088839d23cd018e37a816301b20daca6082f905ea1c9c03193fa82c70c7401296cf01b20d6414c802905c903660b1822e804b0aa429b90b9004a0e641af826104be092c12c80d91daa3a6c6d481f32c5a050c3ec84a11fc220dc76482ef896e12cc9c180e083e70e64154840d064a39ec0bc8da105b63b440f98e8a81b3140c38d86b0804b0aa4012850302860bbc06c816382c60962177c14305525c6c78a402585521bd40128722855302141ce81b8804b5c6c0128167045f42e4042851d1cf63ac478a8179055207ec9aa8d5e804b42e429b86f50e4e0bbc2d5971b22ae432c2f8807d004a012c07d83711abd009600d846306be0dac32084270dc6009419084b9045e0bd42b784d285df1a94177453786b2481a295c55701e9103604281b50a2902e620680b8899b1d947fe449d86be102a186c6d10db2109a0d1c65903450ade18682b71c4e0ad475142b7856e0b3c70d445986be0942216c56108b1106e04284cd0c1905e60bc81db14810bb62cd841a82c3)) (q (ReplayFast.packedGroup 6 0x1d842fc866104220ada048c08d01fd01d6048807500ad02460018039010a02441358565036633aa048c057023200e41af93150ec2145203dc0a9018614ca001c03906be1cf42aa800300f64c542188761012217e419180a9206e030e2228d3e8123000c03d803906be1d8498a805701861cf48dc9033025a0b0481b407b80ae000c03ac08d0135018628d91f68007015c01c835f00ea11a40468003026e193c01c835f011a04dc3b0873d00ae01ec03084f102c501ee01c808d00e21a143ef823e80eb000c01c835f011a04dc3b0813502a6155439e85f9064610ac222400380720d7c02b808d00061d8400bc12501fd000e02b803900060d7c2aa84010422366439e802d0ece195432386732bda01d418e8016800701840014075810a06cc15b40178072015c00d858d0006058400b84c88073023401c82e300af0aa402b405d84023e0a02dc4171079015e02b8025011a36a474d8d5f00b601d407c8df500ba04f473d82611daa58b43ec87cd26c62354ac590491da1017602e825880eb03ec4a8915702e1017602b805b011a0d7c07f8d9900de0a6c3b0867304221c84af6840f2de6123a02dc08d00960d6407f813d073212ac14a80f280af015c02587352062016c1ce805680b7012c04680ff262a0e6478a4057811a02140dc805700b6099498a80fe80b7023474d80850a2a3c54192819f063a135403e8147062d015e3ff87b304bd009602b825f2cd6015c02d802500f6017408b835f0baa5bac137816d0e7a02443ac85550466189c1658cce80bb015c08b966b00ae016c012807506be01743b084e680eb59ac02d802500e901eeb35805700b600940468d171e523be411c8f63022e017403ac8091eb101761af875d0fd9015eb358057004a372c6db82cb0566364c4948dc680b7009402b808d0036012c02d8cb71b9659ac6db824d059a0acc07a8de52aee1d84191938d076e0504079405b804202340258039873a03fa012c3990072045c012831d00fa5bf2012c0390ee251bc01283248073009402b821d073200e410b84cb063a01f418d403980ae009403a8399043a0c746eb808d1b860c4c16d93d2804b009410e8399063500961cc8025239a00e4067805b206249140a180c10256140c378871f09de0fd403d405b80ae009410e83130dea24a4a2f8db7259a06740098144804b085c01283110286030403e837b026100961cc871b0e2a473401c80cf004a047c02d4025a39a1c6c02b8715042e00e402e8da9020a40c40f58024819f158c060405d99d6016a02bc123019e012c06c821d00ba1dc4b7e8ceb00ad017602e808d019e59ac06c821d0096048c04281b51d360c9418e807d1d820c540a3c2db27ad017606c821d024627f406c805d010a033c02581230372067cb358324827712dc0a140d9819e012c091966b01b21dc420f40d9819e012c091808503720174067826100960364091966b010a04ec78a8039025e408c0a387dd09423b447648ed51cf607f40a8413b80ba42e481d930506e50176067804b01b2048c09d821d00ba0c6a09dc0cf0096048cb35877104cd033eb35809f011a0ea40674135811a04ea067d66b011a027c09b8809013e59ac04681230536082c09b81350d3a08fc06c80cf046e15a209ad66b011a027c09b80d9024604d440480cf046e1dc473d4135813e59ac0468123026e052410e813482930a6c1ac82a681b3048cb35809f011a036409b82210d4a36d414d813586b203ca06cc04b0442048c35482a2819f023477383371e7e174c09782cd1e5237acb7e82df084101763f2805c816b5d4418b408d811a092a054cd410c4e0b5c668408d811a02d437f80a8816b02341cc8821019e0c841ac8e2d016a03ca067c08d0ffe1e5a046c321011a02a40ad8244811b03641948327063e1a7c04686990b72002432e80331f5e162c06086dd0dc21d8c8d9818a811b1a7c06c8329064e0c7c190801b02f21d8c03e91b3011a023c2df857b0b06162c9b4838f08964ddc0678fcf080e046425b838a811b0c7c06c817900fa1d8c34f8329064e0c840a495f126d200cc9e094f1026a02320bcc35f01b302d41368359073a0e64190841f035a065c34c85510012036205ac32107320e7414a86c1016a00cc3ff83ce816b0d642bd95ef11360a54360839d07320ca419087d7079e12d405a407b844601ea0adc0a9073202a4190839d056e02a40bc804a81530c7c03e80a90642072c15b815b02f209420e5c15b04220c6a054c15b04a202a40bcc63d08ad02a6092815b064209440bc8fe9063e02a417a81cb1b320d7c37c8085068257b41a98b3d0436128ca0741cb82b609441af8179013e056c12881ab8aaa065a0bcc15b06520c840d5817922ee4c5426541ab88b2056a0bcc15b06423174265415b864202140ad917302c702140d980e082b70c8418b8f44811718842c6407dad9e030203acdc71b6e0afc6c940578072012c03a807d0116015c1eb86f1018104e627285cf093504d66848cf9057e333a060c085026a45c4060413581e2457c35e40c1868203c40b590b9018103c604281b301e2050c3f140f181e21f845074131810a06cc09884bd093a1452098c085036639ec0f6850309420bbc7648ee506be098420592c91daa038420e90331b5103c628184a1010a06cc1a080f1026a04c40f68097027239ec1778ec91dca) (q (ReplayFast.packedGroup 6 0xfc020804b0e7a031c02bc2a500ad031e02580f50c8e051c2aa81c521e2066426b84d9037d00fe01f816680a70484305403f8082012c01f805301ea048432286a508ba006c2a187270a0657440a1943880f7012c020808c80a701040258053218a015eb75808c80a7056c020804b0002015c0464051811a012a020c01f004a012c3de805106d6012c02982530ea205b402081a70c860e5c10887c104a101060288053009601041298397052a1d1c08980fe80830104141804a80eb033c0b9868d0401014e00f802480a3007c012825300a6014202ec1b10309014e11c804b0e6a01040e080c70a5e068c03a80530d6501461088185003e06c201fc7210d4a00fa012c04b2e0a0004012805100ba012c3df805b8052021a028c04b2e0a00040378d9900b50096012804b2e0a00040378d9900a2012c15587c3054d01760259705000201bc6cc8050804b012cb82800100de3664012805b884a0146101829503da012c0958227047601ec1368129022e36ec07a805100b500960ec804b2e0a00046cc8087005205d401297110f7e0a54095823b16321b2c6f240258096009433984ab052a084441081130346226c1cb8250804b012cb82800100de366415f808500f63fa402e829500490afe025839304221f0c0d140038006229a055c0030155028600180a0846b000c11a42b780060c1a15ac0030f410ace001833a855b000c3ce42a980061d32153c00308a50a96001916c8507000c3c2427580061cc2137c0031455042e001810a84db000c2ca40c78006031a135c0030d0d09a6001861c84cf000c3cc41f7800607da0acc00302b1029e00180a684cb000c6d942618006583a12fc0032c2d096e001949284b3000c39942558006445a128c0032c71093600196208497000c7a14245800632c2121c003272508fe0019312847b000ca0b423980064dfa11bc00321f108ce00190be8463000c718422f80061132111c0030ed508860018e028437000c7b5421980063ad2105c0030edd0816001876c8403000c7b941fd8006381a0e4c003039107ce0018d2683d7000c72b41e180063aca0edc0031a45074e0018cda83a3000c19c41cf800636720e5c0031bf506d60018e828367000c6aa41ab800638120d3c0030679068e0018334833f000c796419d800637fa0c5c0031e5d061600183a082f3000c6ea417380063dba0b8c0031ead05ae0018f7482c7000c704416180063da20adc04b06a20d3c1ed410780063afa05cc0030171014e0258107034e055c029408580060214ab741538e0a3cfa0a8c39f0293000c1ae4147800617cc0a3843d2771051e00182750be5009e0018026828b04640a0c003277104de0019696826b283c00283088263000c861412d80064ee4199802f21f101f600193b90f2e026434f85550e7a189c1208cb70cad0176095804b00ba3fa403e405d884a012c0128717073e0a9402e8af92a4e2bf202ec05d048e37746a281f91b7501766bb8f8303f23c8a012c04b05fa0094141824700ba35da012c04b025a091c36080248257012c0f68215040604ac09682471aee3df47c18f2300a220f40578510825b37646f08ddd1a8a00ae6dd85a107ca00acb80412b809603d42da8417025606ac05b412b800616547998f13022e0ebc74441299bb208ec79941179e6e08ec6ee400180060002082c0031ae503ee001832f1e0503ce0018f1e81e3000c78140ed8006174484c8a61039103661f0927a819f000c7b840c397be00a45e340c1800656a205ec0031d6d02d6001941e8163000c3b440a980061e1c1218247193d0246001881a810f0d3c1a88b60807f00fc3904067800609d201fc003010e17f432f884d007e0eac00d85fb0be217dc1c8907d0122140c83584e90dea150c23187450d421bac08b81e508ea019c12a4091800617f4043865f109a0eac9de4087810e023600180bc810f17f4388408580f601f679d82471b8501ee11d823c80eb13040d140579b5a1f2201cceab0832354a012cd771efa3e0c6f08f2302e60bb2001c0390006012c03a80030096015c03d84c9004a0a2418d407b8072000c0258085000a0e5203ad64b01810096001805701ee00940468d6f1e52097c12c8dcb04b63be404383e91ec100e6001804b007203c403e836122ae0614001804b010a00e40d9807d063a3a94078915705860ad476c8eb108160c4a01cc00306b6000c0258039019e01d456c841b074a25ec30891570fcd01d6001804b0072076c1ad84968073000c0258085000a00e41a0956b012d00e60028003009604a401c835b074900e601c80030096015c04284148073000c002804b06b61232001c08d00720d7c001807500f602d4054809101861d843398153026a3d141668323063a33e46db84cd00fa1c3426180cf000a02c461240cf95ce076c59440c380f601d401c835f0e7a023409b86510ece154c0a140a980f601d404680a90072021403d80b5036601d40468673027902d603d8075000600e41af805700360d0406181430aa60ee4aac816b099202d404840c3807201ec03a834112a242e4060816b09460c5c04840a98a5204da048c08d03c2372c794867301d901ee0618091018601d4001808d0d4e01ec30c96330b6a04f203dc0c3007202a41af83230ec21d9439e807b007653ba061c12500ad02a602b812500720d7c39e80910eca) (ReplayFast.packedGroup 6 0x75c02383bb097a02841ff813d0bc20e9a0ebc6a7060e051c17a92c4828f0c4c18583090b660efc0eb814686271a9c21a862e862313d400282ac861716cc353843528510c262d98309086a0f12184c6a705ea02d2183c6a70169049e22086bf0d4e18bc3ba86650cc60bd409342fd880a0282129c253000a2d2a17dc48501410be6166819882bb0ec40ae42f78a9e009a17ac485004d086623f802683f311e413780a0836706cc05e83e50431062e0b9810503f203ca05cc0b902c20c0435386a302e6041407980cf040217040c5828b044a088473e872e84430f8413780511fdd062e06785990b82041414d818b138203c20c5c24904e6062a0d5c1ab07ca08820b0c16101e509f6088810682c31a84100827f02c6041c894827d02c10bbe19282d91ce20b4471042ed890e0282172c46b01410b8e1e980a085bf013c09e40c78e0e18a4063412f8c6604ba16bc347019d09d613a800515bd069e2a481a6851f284c0028250826b2d4c002828e81ff00c407f80a08003000409a408180020202167c00107a90b360008394859700041a942c9800228ba163c0010bd50b0e0008690858300043e342bf8002169a159c00107350ac6000860c82ab00040aa42af8002184205dc00101750ab600083e2855700041bf415d80020572151c00128610a860008728847b000411e429f800224da14dc00105350a7600082a2835f00040d741b7800206da14cc00117f90a560008c28852700045f9428f800230ba141c001150109d60008b9084db00045fa4253800230aa128c00114fd08ee0008a8a83d7000454241e9800229a20ecc001151907560008b24838f000458f41c18002283a0dcc001063506c60008942834f00045cb41a380022e020ccc001145106160008c468307000461e41759aae07fc17d41539cf6357cac581ff27f63b4208bc1c71b5101460c1864f02ea11f414b802900a103363d38267047603340a981168307366421b808c82eb0004240829a821b0004148828b2e8606e4086805082db00041c481b90286362208dc66d06ea046c8f9412f8696033a022ceb1020e01141628e7a808b041c1638107003638a492287ff008a008c09782b11d4904360868eb1058a0b241638e7b1db25a6c714410d8002023c189810d1cf60ae41688ea51c5204bc16d93552b15043600083130636023c0b68e2905aa0aec76c8ea50e32043416d8ed11abe07e4745416d80020c4c18d86f502865a6c9a5842082cf4c4483982cf070d04f609e80051439053e1478517029d034e0698fb882bf199c94a415b82be14f49d98183098e134491f856a829f037c1479573029e144c3e284cf03a905460008bfa829311dc05041458906028209ec001151104b6092811d1b5104ae39e820482530004aa2411380021faa087d247252a0dec276920d07e204da07fc06b011d03b63a080ec81eb19b45c585c910ae142c4068834818f1adc2e340a18142000453e40c38bce13fcb8c80b1086a435a05cc297011d02de1b2954e816b00043bd40a1800a284204dc0010371023e0008a09000a2902045ccbd05a2334a043c08703d5016e02d8052810f0b5c0b5407d85b61edc0f4407b9ad6352c15d810480b70b4c1688e6480a73c4407882d51c69014600081b9020d012e000829c80830d94335838d0ef21fbc2868912807f04640484033824a04f2014c00107d5009600086128043000420a401f80023f9a00cd29506f6022c09b4001803e006401280190096000404780330af61ae2000c0010096008404d4019800200641b792411f5e1bec08e80010052072407a846923d500a60008299009632ac092846901ea0a1a00cc04b003200a407a81470aaa095c02e402f9936090465f40298002047402840198002012c01780190122046404640198002012c14c82f70052186c12b879700a604b400c80990c5500be000804b028a0522014c001021e007c14c804b0f960a4c82c80c3084600a40f2831902b60ab2000c001073e01ec03e805b007e0004020804b050e0a7c3cb82f7005e0c2c00c82af01c101ee353807b00fb00fc020804b04ae024203dc041050e012a02dc04b007e015c020805b01ea155402ec05d00fa07ca02dc04b007e015c020828680af1cf412b82a52dd500fe020800102a2012a000c041009600fc0338001003e00fc020804b03620242000c057003e00fc020804b06da05a4046808f0e6a1f24000805b0141015e01f804100961cf402b403f803e00fa02ec087028d00fe02e80f50082012c01f818500f6051c2aa807d03b607cc2d1407b8d4e00fc0c2805d0082012c0a0861b065609d201fc05d0082012c0a0803f00f602d49c680410096186c22b8f58816b01ec1cb804b0346186c353827480f700fc07a80410caa191c2aa90f100f60e3c39e8555028e012c1cb81d10a4e1cfa03dc0f50aaa01ec8784087837e01f40ed407b81ea191c02081470096193419586af054206c202ec05d04ae01ec1cb81a280f7017400f803f01ea010412b81470862110c025938d00f600a4043817101e20b340b5407b8e6a1acc0d8405d8096010412b8148807f031c02e804b007e0a5409080b700820504010805d8082012c03d80b900ba15940b4869f011a0acc2df843b0c45017603d80b900961a7c020808d016a0acc21d832d00b901ee02596eb00f502e602080b8818f)))) (q (q (ReplayFast.packedGroup 6 0x7403880b8804301c404c8005010a04f40108031012e0e148ab81d8812f001403881ea810b01c400281eb025a01c400281d91b7a021c05490cf105a25a2038c09922ae01c400281d880e3025c07f8085000a0a0c238807108e600c4b9d86e9021e04f204bc0ff0ace00740428275055e025c239801d010a09d4235801d010a09d423881a70cd6005c04c80a1014a033409e40a58dd2540c27e85e110b6209c2ef9112803b043404c81570aca006c09880a50a9e007424c84ff28d202ec8219509061a12a4208950681770434098846b0132055c0868131003a51a424c80a50a9e006c2b280bb28960c34208873b2a0d02ee93d80c2803b0434098847108e600c4052810f08d6119405086ed01760074147410f802e0264066c00f0539029608780a5019904c600280850505028e00b85f2810b021409880a3013504c609890b9013104c604287770061021601f814f032a051c04280a50261053e0a380a5007e065404284470d0a0abc0929414828f02648ab80a3013200140c180b512120ac20a0c5ff014104c600282c6821b001416640a3814603fe09687d1010d03f605084850061028e00b80a3015a5d0c03840ad8a9e005c1358194814702648ab800503b202b4051866d027a102406380a1090a0432063c6e907a2178427e881124b24804413872b018d02b605184090a8e026405680fd0cda12140509289101e20344038857230e2e2c04780ff02de021c007c01b001d03fe04c80ad014603f424280a1009e19b4944880d10ae2e2c04785470812203c40391870ace00140d8800f057d03f6056804f091201c2056c04f0146026401880db015a04c403894ab090600c407f80a101fa464c4bc41319792028a032c06503cd028e14780a3022f11fc01840a3822e04b40388099051e11dc05096e52dc604f42ec85e50146023a08bc0d5022e001423e812d052a026424180a10f1e205c40987b11116245409e94ab0bb6023a096d1570131047e395872d010e005c3444117900a021a066c7bb010d02d6338814e8153015c0ca409f8d16009a04cc00503d1021633680df02b501be02485bb13f2005c12e812a80bb0c44038404b8ac61bec277403b811e1b540dc813d0582538a019c435118d00be21b900a805b3e0c015cd7707ca3df200bc01700561cf43538204802f02d4017802d002d00be0178125016900be017863900a24c540168116805f00b41078140805b00b4015873d04ae0812016c02b005a00bc0cb8d8a805f00ac39e802d00de014434f87970132002430d8195007600cc025873f2be201449728343054600ba025c563048a0d0c156403b805606ec31093e70e7a1cfc05a803b009602a4042404ba7ce00ac39e86210e7e00ec019808303760174a1440338056158405a80330e7a0474234812300a2012c310873f007602a4a738222809702d408a80330e7a1a7c2b0802b08c2137c0df8204806702d408e80b50096027c10a8032813f050405a812308de028409284691fde047a016c12b005700ac04f802d011a153c066812501350336015970500a2091c76a802d805a1a9c037c123016900b601580510482027c01681411ac64d846fc80f900620494795402d80de16d401580510ebe027c2aa86a7285200b414d8125022d00b6108802c805704b4183802a805b00b4066813c8057155409696eb011a04b414d85552dd6154c93c8213040608546a2829b03da1554b758dd91bba00ac6f0410d979200c2043ca1f000a08ea036c4730061016e181808e80a7014c02d808680af043435381470daa00fc02b808d0e7a5c14098806d0686056202bc75300ae019a0acc2cb02d9051e35380b0824f16dcaf7411fa146357a088cad7000a068a05cc2f9013b0014503408980520142042c051023e041a01fc6a70522021401f8291052e1ef2042c291011a0a4414b87c3010902060b4822e80c75d7c050405180c60144040811d016a07e4b75408181020a6c10681610169020608e806381720274044808100c5027604e8105022201b411a80f900620494b7d411181124d8404e808100da02d408896fa813b020404e80f70169027604e8030811301b40408089016902e604080b4813b04940e7408180da1a9c046406d80da1a9c0bc8105013a01b405c808100a2049c05a81150355049e2da80a1016a045423d81cb28521b6c0ce827303f902e6082806d0b6a027407c80310172051c0928127014211ec36d81b504fe09c40cf4127824e00c20a3c08100d902e603685b51dba50a417b819680db01b4013806d0172028424280b4817301b405c80b5024f014409281b280db014405c86a3019e0274082818b0442086c0b9817901e60804036872e8173021404e85af042a0a6c31d80f3040209fc13e8162813b080c7f4829b013a04940ac409d84061a9c0254063804e11fc31794e70139014602880630536049c0a3808d03da080c10880b8828f018c05a405180c6051c02880b4828f018cb7540b9817205c2031c12700c6014414b8649028e010c1148066828f018c14b8649024e0232031c11d024e018c0588127019e065431a8633028d018e09380cf032a18cc31a8063028f08640ae40639b32018a044c125050d018e09385b7032a009c044813d0392051c242806307fe20aa0a3c2650bc20bea093cd990b661a9c0a3963306260c2c1848127032a) (q (ReplayFast.packedGroup 6 0x15402481c5007e015c02c85b7009a058400586cf002a093419583332076083c0aa817503c10166024805500a5015e03d803f00ae021c02a8049086a10cc214805900e608fc0ff405980ae16dcaf7824d0116488201fc055009200fc02c83c1077e014c05195d10499016601f803d000e065403d8049037e068c04785e500b24b640b0857903ce355a02cc07b037e012402a803f049e122c030803d038a12f41e1806b00b205540138e5905a23c1202cc5030932068c2b08faf095e19f436783e700b10186030811502d2015402481a100d70cac126406182d2159401f822d038a015403d8049037e05b42198429078206cc27c853f07b2018422d91f70342138c19640618bea175c1048f14807f0714008805500f6012401f802300d6018407180e902d901ae0e28011009201ec02a803f004608b412682cf0116145416e83dd01ed00fe01f832506565b3c111403f833e0cac099401180aa01240088009007e065403581a30246023c2f280770b5a59640ac91dd02ba07d438c90e880ef39d471182d1017901ae01f80090396004403d8049037e10dc0e4809500ee37d46af80f91b5100fe0048011009200fc0d5828b011e01e40a940558092011c0e5806b00aa02fc21b80d8817f01ac02a8047039601ec024803f037e02fc06cc22b039100fe008803f009a15e48ee80490516023c03c81e7004101ae02384330966056a02ac0470396036403d80492492021c02a91dd042206fc145808f00d60aa410a817700f108460238055009a15e40ad84ad23ba03640e5924900f6012401f84990916158402cc1950346048c04782410bca01946ab405581b2011c0e59249010e01ec0248437085201540d581a30246065404785e501b2009ca6185ad07ce172cac5405583920714924808704220a2c233808f00d60aa410a805500f201643dc80610c3d0846108816c8447055476042118ac2072407081ff99d248820e5c5b303fd035665a8c9701f232e203dc07b032a00341d680d50c5216cc0bd804d02c2011c25e9043027a1adc068417d8b6e028c02641798cd6076206ac607001901eeba1800d801a065406a847108fa021c024828b0d4e023c0358179008602ac312807a82f301342db81b7055101ee043855f007a011c15485b702c212642a5922100f5041618281e880ab025402a80ee81a317846df80d0801b09e4006406f868e021a006c1c1010e0eb400681170346023c2f2828f0c6205f4a95400d8d1601bc0e582110446089c0828257009a0034021817901f2058c22d91290402161c11442578d1615e42bd85b30b5a01d43c886810bc20b7a113c5730ae20ff43c6821d0b6e099c12b4223810e01bc111803d009a16cc1364223810e01bc345826d0abe16cc217865b009a058430b80070012010c24c854b0a6607dc0b493288423023c2f2806b020a0ff43c8406f809210d421b81c9044e1194345822301760f44b7280db027a0a140278365013101262dd804900de021c1088271009a11f408b8465032a070405d96e52e7e04f4409804f1116061c04c427984ca021a138c21100de021c0a4814505ca03f40ca8271068e09d61288d87050509c612e826d819e09ae318828e842308440d187d484cb0d1c0e042118faa026c108804484af1c8409e424782ae0652122c03f032909060ca8027047b023c043813d0bc6530a094c1450329007600e81288477007413c4235803a0b22119c01d058508be00e8754845300742ae4223803a53fa110c01d16a9086e00e8a18843300745ad41c1803a0702060c01d16c500a604380290181085610e81b68427050c04d8324841f0cac119420d8cd2031a105c4710329080e34581b28263147c297820a823315e4a7b40678232202c21e82030262019c1098088840b06fc17e42038aee02220ffc435009907f62e283e683ab0d541a581d4838f02dc55340af820e005c40580871b520d2c1aa80af038d07e600e83a280030074000407d8afa15e403e4155803a05520e8c2e905b60b841738525047a032c29681d083e31bf42b1881c83af067427741d3821e13ba0e7c47d032907361f282fc81ef16dc0ae407781ee01da03cc0f700f1072e07b81cc837f03dc1da416d81ee05b20ddc0f7092103be07b80ee836f03dc90541b581ee06da0d9c0f70539026e07b809a835f03dc0d7413181ee0a6a018c131006104b6096803083630bb401840c5818a00c20d5c481006106a62348030824b04940184119823200c208ac1150061047608e80308247048c01841a7835200c20d1c2890061038e071803081cb039401840bf817e00c201fc03f006105d61778f1480d301a40ba408b8116074a0cfc1c50ff500be021802e801f005c007419d802e136a044c017011100a600b8028832f05ec152418b802e18ba0c1c0170c7d05ee00b860082e3005c0bd416f802e183a03cc3e100f105b61f0849282c30f841e2415d87c20f2a0adc3e1078d05661f0860881430eec050415788da02820a7c3f90141051e1fd80a0826311ec050412d88de0282087c3f3014104361f680a081ff0fdc05040cd8a020282064c509014100161498005161d030e2a081e8813b02740cc40bb90060a0a05cc2bd04d9029614a8005168d026624a81d8812f13dc14c4085853e001447640718696014201bc017006e096a010c27b03e207fc064401d8042) (ReplayFast.packedGroup 6 0x1be483809880d7000c147401186ee0092001c06f027a01ac0e7814908ca0044001406f80d6073c23280a3009e4f7411d808703820d1c100406b8146021c001809b04ca041a034c11f0329019e34583e680c31a2c0df405f8d1606ea02ec68b04090166146819480af1a2c0c5405582e20652029c80503290146345822e809b52ac0ca404b8d165a42023c68b2c25010e34594c480831a2ca51403f8d1652e201dc68b295100e63459424806f1aa40ca40318d4e0652013c6790329008e34586808033530c0b94011adca02ea003c08d00ce0242001c007002e05ec2aa80c50002000a003c087035606540d48031022e001c09181a300a201c4319801103a9001e00381ab032a00c404785e502e6045c01881a903560654047806f050603d40f540119c6e20cc42e80110d2500561a381e8800f06a40d580150c5206542ec8117006205ec00380870d2e215c430880d218e01fc71c81eb04a655c40c386e50562034c0604015802a000406285d9035206ac018811710aa048c0d18159011e065c01380870032020c0fe4019832a49fc02e8f890d2a1d3c42b85c9218e07ac0c380c0802b17640d58195035200c408b8017010e18cc34b885710c2203403f8e3904a607541e8866d0892142c347400b81f603ca004c13d0bc605ca003c5c523c900060058001028a065407e82e5029203fc0038009002a008c2c486850106013c2d2813d010e09d406e8ed50c6200641594033851e02ec04c80db06ca240a017c28f1b0e02ea011c00b01fe00040a28195000e002400a80fd05ca05241d690e10aea40f404385210046013c3c0813d0dce09d406e83051b0a141421c4023801603fc000800700120054870814505ca05240114015828a03f417281490ae206bc00a824b0256008e02e8195010e09ac7c4401584961a12004c0070016000407e82e5028a052408680ff0012479400a8685009617342d29125032606ba004c24f04c616cc003800b0002051407e81b303da0b940a4855f029e04340a380ff009200242b881af0c5206540118085005e017401b8587031e3ffa017c0851af2378c07c8e11031a064405c81d71ffd008e62c866d1e1e378c79e8f850b3a07e2004c629001600040a280fd05ca051c76b803b00ba14149f440078002002c0a2849901fa0b940a4814700121464041900b005e001a008c66d0505002602e86851a79001e003800901de0352000c023009200cc000809b00223aa40f082c51ce10046000809b0022023c14580c306f200e42b093e700ba338a01cc00b028e053c008808f009200cc1128001021a03fc17882eb05e613bc24c82128047002c0a3814f0022023c0248033044a0004011828b0382026c1b08039007a07741c08815021a03fca9c874301da09a40f8804307660e0c0fb403d86c6044201cc36126da39a40e4819f008e3c52019c1c1000200cc01c809b06ca0d8c04e8f9b217213b492080968073026c760403384360d84180800101360044047802305160654005810d01fe00cc6748ceb021207a201ac30f03d100ce1c687ef00fe0104a64856d0132021c29a825a8047002c3148001028e008c0198007001200e401a803c807310d4011931b00660f34005803902ae051c2b085b30c52000408680ff009200fc04d803b049e116c0cd8e9b1dae09dc760403f804e0134277803f0c2a17349dd8258809b333c1688cf8807f001c270809b1dae093c74d827304ee3a2c76082f326f9008e000809b0046002c00081470c5200ea01ec1b500771eb46af80f91be9008e005803902ae000402480ff086a028422a80231222093c24c85610b66043401e803b01ce006c2c0803f096212cc029403f89323ffc299825f033a1d6c873809b1f22038201dc5230a6200ec2c88841048500f60da84ea8077024c009803e804706cc2b085b30092070c104805f007a00ec0498023007f059401a403d896212cc7ac403b8932447a01cc001086a1a9c0dd40158b661a6a008c00b029e051c02480210092002c07f8147021a053c0f6841303be0044699850f192d0006000800b028e053c09280490346023c6ab80691a9900060d1808f024a002c0a7814701fe012400a803b093200f464694dd2082000401c403d801600ec24c81a3025a06c408680ff002215942b193e700ba05541558d288077005401d8049027d00ee0d1800b0062043407f81d103c604640f240158346002c018814f021a051c07f80490b6e00ec8058007002a07440f1403b8016068c0a7810d028e03fc0248499011e00540ef8010802b104c047401181965372005c00b024a002c03d809a8017002c09e80110d520a2cac6808e80230044005805500f6012410d813d032a178402984fd075a1adc0be928f010e20c49ca4011801604f40ca805500f601241d6803d00220efc02986b701a2028c09e81950bc24a3c41884fd010e009c9ca874f10d20882008c03d001601ec0df80110346056400a80b1048100560ac813d032a178427e83ad0d6e16dc068928f02c220c401d8087272a040a008c24f001604f4008805500f601241d6803f008607240558629086a065406881bf0bc2068c0ac823080170044024800b007e010c0558014807f072c0e4811d086e4f8a00ac19500aa002c03d8049000e010c01e81c90b6610d40df8161034612f404794c50bca079c1f38d568017))) (q (ReplayFast.packedGroup 6 0x1b2c0078041000e01a430d800b002603c400ac3472232140c7f590df04720a9c16c8f908027015c361813d0d96004c1698237002e3fac00a9118802f24a47c8830f05b60ad404740158246015c0d1808f068e0982009c0032232512c28184bf002a24a404d80e0801f012c30a858f0b5200340218057043e011c033857f04ba031409680bd04020b4c787400d84f2001c0b5400b80ae0002003c00b000e16ac10f92a500a9002e006800b000e00fc01481a2801b021c00b8071000e04f4001800b007e1b7c0148f8301aa013400082e505c6033410e805c801706e4003c7190e36002c00381270019001e00580070e32021c044800f035a00ec01080cf04c201c404780170345003e043800b000e1c6438d802d113600bc009807501660d1c16882bb006e003c03897111e99004e04386670e02004c027809f068e00dc88c81eb09e602da016c00b010e001c38a87190dae00cc03f80890e3200e4a11802d013e00540968347006e07ac05f82828073029400d87150e3612c4024824d03920b74198813909dd00ce0448001010e50b4a1185210a6a027c00a8781068e068c0f580d30172023c058812c801f3c2478780731e19002e01986d7000e003c10e82170e2a1c6438d8087011e093416e80ad008a18a401c804300fe01a441f800b068e00dc0f581d90a8a02bcb008283021e10b4b0d4045843a023c0438045068e07cc150800a808b00dc0f5854500e202bc69d81d28067001c10e82170e32226c0178087011e0934ae8807d001600861a3803700e23c341688e60801f085c67c81db05a2333a003c7190e3604ec0078007093e12646f5800c801f003c9f68cea801f34d469784e5039a3262003c71b0e2a00cc003800f0dae050a003c057000d003e38d871500661c640078045018a0a84010404580fe04ec38c81a3043a0054027807905ca00b4043400f8e32011403480510346087400a804f010e005c00780711f11014638c804500d201d438d87150066021c0478347006e01c478688bb057224a47a64045913612d400d85830b161c6c38a80330e32011402881a3043a0c3c98280150aea06bc103808080a30314010c08f02460082022c20900c900b6137802d068e01c401b401580c20052019c14b2d3500be2d88068802f000c01b400f8006034a004c057049d000e062802f010e0024001813d001e030a001c0170066002402682e5000500be00b809900d602ac04191830145005e0198009009e04f40268017010e0b94017401780d607bc1728629002d00ce0199157018500ce061809900660024055803106ca01ec431813d0fe2003c02d838c806701ac0438071004e215c8638033007b028c04c4033801201ac0438071004e2164854804f004b022c09e4017811a02ea004c09b008a0314004806100be0b8c00b8001006604f40128381060a1e22012c00922ae00f401240458012005c030800100be0b8c0628033027a581441c87f1008a0e347588361043e08747cd84dd05f9011685c8112806703240a0805d043a0112012c1050f11005e00b8023010d005602f800105c6018a004c02500120ddc1bc82b1036a030406b805f00a237d422d8ed68013009400a82b1036a55ea002c0090009000e0028003006500be0028003005d0356002800304e9034e0bc800481a308f400240c7818e0012033c0670009018600180610009017e002800300bd00a601480048197083400240c58406001202ec00300ba001205fc11b000901d603a8004816702cc00240bd8476001205cc0030465015e0018057000902de1ba800481631724002405180a20012057d451000902b600183ee813f027c00240ab84520012054d0cf000902969ef80048147061c00240a1a63e0012025c00300960012023c0050006011a04bd5b30009025694e8004812719bc0024043800a000c0214091aa7e0012046cc590009022ea9e80048083000c0208004807f0014001803e8077000c01d8004810b51e40024083a3e6001201cc005000600e203fc00500064f8203dd185000901e69ee800480ef19ac00240738d1a0012038c631000901a6001902900090166349800480ab409c00240538bca0012026c5e1000900de001825080631a5400240278d2e0012011c003000a015c097401380460012006c4df192e34b40e68d32800b00340f48003001a09440098283081200140ec8245046a19c4b0187a90cee07ac0348129244e176c374808f009a04f2009c003000a00340ec8013048a082c04d81eb04a242e49698198802707a4006c0130436001404c824500a6021c02c903d025206bc0138003010e091400680710696089c0db402784160914a1187ff248a0d1c077818100e5004e2b38027027a02a40098086804f0c14013886f00fe4a2c01b40278062009a01bc003000a071a018c0b700061adc00280a5251620e43f8814d055e15940b486c30d8e021c10c8055026206f2013c4fb000a4b74385930b0006091400280a5251620e43f88567071a0e0400ac09b2171004e1228567068e026c0834005800a09148b78255026e0dec94a810b248208ac01380ef0026516a002d1570222000c8ab801503d200f412281b5015e00047648025000a48f406b80b9124258240808247006e00c420e8ed2802b02b48ab8087048a082c30f93e9002a058a039d15f017101c600b8071010d) (q (ReplayFast.packedGroup 5 0x2ec072915f0185000e00e8003027a0014b29809c8007000410d8e3710662174002809d009a030c009809920ba199c0184001803a001404e800f0006069c07e8099000201b40084005800e001410d80170175001e0619157000a086c007812d013202ac00a4005801e01b400e8007000605fc04c80bd01760014005800d018e030c4078817027a15647df87f100320692008c0bb0016032a003c00305ca026405a80ba8007003c07e801d0a9e006c0f781830e6e05bc17f86670c52013c09e86c50d6e004404b81a510b613fc00140018002001a00fc1c100de01aa00ec001010d00660e0816700d5005e03581890381005638e81c0802702840e04011812201aa006d51900d5002e204806a801314e4035400586ce0702001c1c1060a024a000c1c10046003c0d18001000a023c03581c10006013c0388053004e21648548024800b000c00780fc800301ac0e080710002028c03b800d11150006035800f0006000403882af001601b409a40038382000c1328123013d000603581c100e20b5c03581c1001e002400981a7000a1d2400081210086010401181690022029a009c06b03821d24000802300e23b54758812304ba068c6af8e7b03f6023a007c003038100260e094c9105a431c004803c801b217402c400980d6159c00286f10a8a01c42b6883310ba0022005c06b01be0212004d6cd00b1001e04390ad0279001609e8007000a0022003c00703d5002618282b6800f001c002854500e2002400593b7105e42a400f8eb1001a00740ec400d8e5a571a005c00902a2455c0c28007251602a44164009827a4a2c41790a90115001e09e854500e24edc419885d000e016403b859f0cce4a5405e80950259001e2a293b71066217400180830332057c06940058e920006003808700120004006803700e2033c7c582d305aa3c340758e60800300140008009005100160048087000e003401b8071000a023c01a813d0d863e2a002c009001a001c00281ed010e00dc03880d1019d001600380870012003401b8071019e00a40f6800b001e446400294e90afa092400a400f806e01c4934400b8012021c006803700e2033c003800b09421b2c78582d10286397a005c00d2232001c043803700e2002ca2581eb011e151405780c5006e02fc09682828017001c006800b03da0024043803700e2033c10e80191e1a3df401594c680170024043800d006e01c400384a100163e2a002c08f1fd60344002400d810e00241a380cf00e201aa004c05704ba0022005c6cb22310026007800d0082021c00386cb0d8604f400585b30012005400980f0802b021c00380148017021c00686c3027a) (ReplayFast.packedGroup 1 0xe8005001e0274000821b0012000c09680bb0016007c061972b027a4edc416880d0501000e002809d001e000410d8e37105a20340018099001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37592 : (runProg 6 (evenMask 217) (s37592,get4 s37592 0) p37592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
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
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h26 h27 h64 h76 h78 h87 h88 h90 h93 h104 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1009,Z4900,Z1009,Z1009⟩,⟨(R u104 Z1881 104),(R Z5682 u27 27),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨Z2675,(R (R Z7136 u64 64) u128 128),Z2675,Z2675⟩⟩,⟨⟨Z194,Z3879,Z194,Z194⟩,⟨(R u23 Z1168 23),(R (R Z5014 u12 12) u76 76),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u104 Z2091 104),Z5868,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨(R Z2835 u87 87),(R Z7310 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R Z4206 u27 27),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1413,(R Z5094 u78 78),Z1413,Z1413⟩,⟨(R u107 Z2270 107),(R (R Z6448 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3047,Z7459,Z3047,Z3047⟩⟩,⟨⟨Z736,Z4732,Z736,Z736⟩,⟨Z1625,(R Z5248 u27 27),Z1625,Z1625⟩,⟨(R u113 Z2510 113),Z6888,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3258 u128 128),(R (R Z7832 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1034 88),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R Z1965 u40 40),Z5763,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2720 113),(R Z7180 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z249,Z4048,Z249,Z249⟩,⟨(R u88 (R Z1251 u87 87) 88),(R (R Z5032 u12 12) u76 76),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2155,Z6046,Z2155,Z2155⟩,⟨(R u88 Z2873 88),(R Z7348 u16 16),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4476 u27 27),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u93 Z1497 93),(R Z5150 u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2316 109),(R (R Z6597 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3100 u128 128),(R (R Z7560 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z774,(R Z4751 u78 78),Z774,Z774⟩,⟨(R Z1674 u128 128),Z5281,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u49 Z2528 49),(R Z6925 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z4942 u12 12) u76 76),Z1112,Z1112⟩,⟨Z1988,Z5784,Z1988,Z1988⟩,⟨Z2760,Z7246,Z2760,Z2760⟩⟩,⟨⟨Z277,(R (R Z4100 u12 12) u76 76),Z277,Z277⟩,⟨(R u26 Z1316 26),(R (R Z5048 u12 12) u76 76),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2206,Z6190,Z2206,Z2206⟩,⟨Z2958,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4584,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1519,(R Z5168 u78 78),Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R (R Z6712 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),Z7688,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4782,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1776,Z5312,Z1776,Z1776⟩,⟨(R u49 Z2579 49),Z6967,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),(R (R Z4962 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z2048,Z5831,Z2048,Z2048⟩,⟨Z2784,(R (R Z7289 u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z328,(R (R Z4142 u27 27) u78 78),Z328,Z328⟩,⟨Z1391,(R Z5067 u78 78),Z1391,Z1391⟩,⟨(R u107 Z2233 107),(R Z6280 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2996 u90 90),Z7413,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u45 Z625 45),Z4685,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1572,(R Z5185 u78 78),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6784,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R (R Z7762 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z982,(R Z4848 u27 27),Z982,Z982⟩,⟨Z1837,Z5413,Z1837,Z1837⟩,⟨Z2645,(R (R Z7033 u64 64) u128 128),Z2645,Z2645⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1020 88),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u45 Z1892 45),(R Z5687 u27 27),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2679,(R (R Z7144 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z206 1),Z3883,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1239 88),(R (R Z5018 u12 12) u76 76),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u104 Z2095 104),Z5872,(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R Z2839 u87 87),(R Z7318 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u88 Z382 88),Z4224,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1431,(R Z5100 u78 78),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R (R Z6530 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3074 u64 64),(R (R Z7482 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4736 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5255 u27 27),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),(R Z6901 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3263,(R (R Z7850 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1067 u29 29),(R (R Z4927 u12 12) u76 76),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u104 Z1970 104),Z5767,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨Z2734,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z260,(R (R Z4062 u12 12) u76 76),Z260,Z260⟩,⟨(R u93 Z1292 93),(R (R Z5036 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2178,Z6070,Z2178,Z2178⟩,⟨(R u104 (R u88 Z2885 88) 104),(R Z7354 u16 16),(R u104 (R u88 Z2885 88) 104),(R u104 (R u88 Z2885 88) 104)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4496 u27 27),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u93 Z1501 93),(R Z5154 u78 78),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2322 109),Z6620,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3104 u128 128),(R (R Z7596 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z812,(R Z4758 u78 78),Z812,Z812⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5298,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2549 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1122 88),(R (R Z4947 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z2017 u40 40),Z5788,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2769,Z7253,Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4104 u12 12) u76 76),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u26 Z1320 26),(R (R Z5052 u12 12) u76 76),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u43 Z2217 43),Z6214,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u26 Z2964 26),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4592,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1533,(R Z5172 u78 78),Z1533,Z1533⟩,⟨(R u45 Z2339 45),(R Z6748 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3158,(R (R Z7704 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z883,Z4790,Z883,Z883⟩,⟨Z1780,(R Z5362 u27 27),Z1780,Z1780⟩,⟨(R u113 Z2604 113),Z6997,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1140,(R (R (R Z4992 u12 12) u27 27) u76 76),Z1140,Z1140⟩,⟨(R u104 Z2079 104),Z5841,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2795,(R Z7294 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z344,(R Z4157 u78 78),Z344,Z344⟩,⟨Z1395,(R Z5071 u78 78),Z1395,Z1395⟩,⟨(R u107 Z2238 107),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3005 43),Z7434,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4692,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u23 Z1592 23),(R Z5189 u78 78),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2457 u16 16) u40 40),(R (R Z6817 u64 64) u128 128),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R Z3206 u128 128),(R (R Z7775 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z986,Z4864,Z986,Z986⟩,⟨(R Z1859 u40 40),Z5483,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2649,(R Z7053 u16 16),Z2649,Z2649⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1026 88),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u109 Z1930 109),(R Z5695 u27 27),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3976 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1243 88),(R (R Z5023 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u104 Z2099 104),Z5992,(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7323 u16 16),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u88 Z387 88),Z4246,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1457,(R (R Z5131 u27 27) u78 78),Z1457,Z1457⟩,⟨(R u45 Z2307 45),Z6552,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3078 u64 64),(R (R Z7488 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z755,(R (R Z4743 u12 12) u76 76),Z755,Z755⟩,⟨(R u88 Z1653 88),Z5270,(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u113 Z2518 113),Z6912,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1091 u87 87),(R (R Z4931 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1979,Z5774,Z1979,Z1979⟩,⟨Z2748,Z7197,Z2748,Z2748⟩⟩,⟨⟨Z267,(R (R (R Z4076 u12 12) u27 27) u76 76),Z267,Z267⟩,⟨(R u26 Z1308 26),(R (R Z5040 u12 12) u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2198,Z6092,Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4512 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1509 93),(R Z5159 u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2327 109),Z6674,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3113 45),(R (R Z7611 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4764 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1754,Z5302,Z1754,Z1754⟩,⟨(R u113 Z2553 113),Z6937,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1126,(R (R Z4951 u12 12) u76 76),Z1126,Z1126⟩,⟨Z2022,Z5805,Z2022,Z2022⟩,⟨Z2775,Z7261,Z2775,Z2775⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4115 u12 12) u76 76),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u26 Z1324 26),(R (R Z5056 u12 12) u76 76),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2223 43),(R (R Z6232 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2978,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z551 107),Z4628,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1537 26),(R Z5176 u78 78),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2360 109),(R Z6766 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3179 u64 64),Z7736,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R Z931 u90 90),Z4797,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),Z5379,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7005,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3496⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3866,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u23 Z1160 23),(R (R (R Z4996 u12 12) u27 27) u76 76),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2083 104),Z5852,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨(R u23 Z2807 23),(R Z7299 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4168 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1403,(R Z5079 u78 78),Z1403,Z1403⟩,⟨Z2242,Z6314,Z2242,Z2242⟩,⟨(R u107 Z3031 107),Z7444,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z688,Z4703,Z688,Z688⟩,⟨Z1604,Z5198,Z1604,Z1604⟩,⟨(R u104 Z2476 104),Z6851,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R Z3210 u128 128),(R (R Z7793 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z992,Z4878,Z992,Z992⟩,⟨(R u104 Z1869 104),Z5507,(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2659,(R Z7063 u16 16),Z2659,Z2659⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R (R Z4916 u12 12) u76 76) u78 78),Z1030,Z1030⟩,⟨Z1950,(R Z5700 u27 27),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z7175 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1247 88),(R (R Z5027 u12 12) u76 76),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6028 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,(R Z7330 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u88 Z393 88),Z4340,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1463 u76 76) u90 90),(R (R Z5136 u27 27) u78 78),(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2312 45),Z6574,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3093,(R (R Z7530 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨Z764,(R (R Z4747 u12 12) u76 76),Z764,Z764⟩,⟨(R u88 Z1662 88),Z5274,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u49 Z2523 49),(R Z6919 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3764,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1102,(R (R Z4935 u12 12) u76 76),Z1102,Z1102⟩,⟨(R u104 Z1983 104),Z5780,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2755,(R (R Z7214 u64 64) u128 128),Z2755,Z2755⟩⟩,⟨⟨Z271,(R (R Z4092 u12 12) u76 76),Z271,Z271⟩,⟨(R u26 Z1312 26),(R (R Z5044 u12 12) u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2202,(R (R Z6166 u64 64) u128 128),Z2202,Z2202⟩,⟨Z2947,(R Z7366 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u26 Z469 26),Z4568,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u93 Z1515 93),(R Z5163 u78 78),(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2331 45),(R (R Z6698 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3137 109),Z7628,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4768,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1771,Z5307,Z1771,Z1771⟩,⟨(R u113 Z2557 113),Z6950,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3827,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R (R Z4958 u12 12) u76 76),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u104 Z2029 104),Z5825,(R u104 Z2029 104),(R u104 Z2029 104)⟩,⟨Z2780,(R (R Z7271 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z309,(R (R Z4119 u12 12) u76 76),Z309,Z309⟩,⟨Z1387,(R Z5063 u78 78),Z1387,Z1387⟩,⟨(R u107 Z2227 107),(R Z6258 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2989,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z558 107),Z4644,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1549 93),(R Z5181 u78 78),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6775 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3184 u64 64),Z7746,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z936,(R Z4844 u27 27),Z936,Z936⟩,⟨(R u107 Z1827 107),Z5389,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R (R Z7021 u64 64) u128 128),Z2628,Z2628⟩,Z3521⟩⟩,⟨⟨⟨Z190,Z3875,Z190,Z190⟩,⟨(R u23 Z1164 23),(R (R (R Z5000 u12 12) u27 27) u76 76),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 Z2087 104),Z5858,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2821,(R Z7305 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z354,(R Z4176 u78 78),Z354,Z354⟩,⟨Z1409,(R Z5084 u78 78),Z1409,Z1409⟩,⟨(R u43 Z2247 43),(R (R Z6346 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3041 107),(R (R Z7452 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z695 u16 16),Z4716,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1611 93),Z5206,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2506 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3235 u64 64),(R (R Z7826 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,Z4891,Z999,Z999⟩,⟨(R u104 Z1875 104),(R Z5668 u27 27),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2669,(R (R Z7081 u64 64) u128 128),Z2669,Z2669⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1016 88),Z4901,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 Z1882 104),(R Z5683 u27 27),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2676,Z7138,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u23 Z1171 23) u24 24),(R (R Z5015 u12 12) u76 76),(R (R u23 Z1171 23) u24 24),(R (R u23 Z1171 23) u24 24)⟩,⟨(R u104 Z2092 104),Z5869,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R Z2836 u87 87),(R Z7311 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R Z4208 u27 27),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨(R u26 Z1424 26),(R Z5095 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2271 107),Z6498,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,(R (R Z7460 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1626,(R Z5250 u27 27),Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z6892,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3260 u128 128),(R (R Z7845 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1035,(R (R Z4921 u12 12) u76 76),Z1035,Z1035⟩,⟨(R Z1967 u40 40),Z5764,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2725 113),(R Z7183 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z251,(R (R (R Z4050 u12 12) u76 76) u78 78),Z251,Z251⟩,⟨(R u88 (R Z1252 u87 87) 88),(R (R Z5033 u12 12) u76 76),(R u88 (R Z1252 u87 87) 88),(R u88 (R Z1252 u87 87) 88)⟩,⟨Z2175,Z6058,Z2175,Z2175⟩,⟨(R u104 (R u88 Z2876 88) 104),(R Z7351 u16 16),(R u104 (R u88 Z2876 88) 104),(R u104 (R u88 Z2876 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4480 u27 27),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u93 Z1498 93),(R Z5151 u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2317 109),(R (R Z6598 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3101 u128 128),(R (R Z7563 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z775,(R Z4752 u78 78),Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5282,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2529 49),(R Z6927 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z4943 u12 12) u76 76),Z1113,Z1113⟩,⟨Z1989,Z5785,Z1989,Z1989⟩,⟨Z2762,(R (R Z7247 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z286,(R (R Z4101 u12 12) u76 76),Z286,Z286⟩,⟨(R u26 Z1317 26),(R (R Z5049 u12 12) u76 76),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),Z6194,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u26 Z2959 26),(R Z7379 u16 16),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4586,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1530 26),(R Z5169 u78 78),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2336 45),(R Z6715 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7695,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4783,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,(R Z5355 u27 27),Z1777,Z1777⟩,⟨(R u49 Z2588 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),(R (R Z4963 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u104 Z2076 104),Z5832,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2785,(R (R Z7291 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨Z331,(R (R Z4144 u27 27) u78 78),Z331,Z331⟩,⟨Z1392,(R Z5068 u78 78),Z1392,Z1392⟩,⟨(R u107 Z2234 107),(R Z6284 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2997 u90 90),Z7414,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R Z639 u29 29),Z4687,(R Z639 u29 29),(R Z639 u29 29)⟩,⟨(R u23 Z1580 23),(R Z5186 u78 78),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,(R (R Z7765 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z983 u87 87),Z4860,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1847,Z5417,Z1847,Z1847⟩,⟨Z2646,(R (R Z7035 u64 64) u128 128),Z2646,Z2646⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1021 88),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u109 Z1918 109),(R Z5691 u27 27),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,(R (R Z7151 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z221 65),Z3884,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 Z1240 88),(R (R Z5019 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u104 Z2096 104),Z5962,(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨Z2840,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u104 Z383 104),Z4232,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1444,(R Z5101 u78 78),Z1444,Z1444⟩,⟨(R u45 Z2299 45),(R (R Z6532 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),Z7484,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,(R (R (R Z4739 u12 12) u27 27) u76 76),Z750,Z750⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R Z5256 u27 27),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2515 113),Z6903,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,(R (R Z7851 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1076 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1972 104),Z5769,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨Z2736,Z7191,Z2736,Z2736⟩⟩,⟨⟨Z261,(R (R Z4064 u12 12) u76 76),Z261,Z261⟩,⟨(R u93 Z1293 93),(R (R Z5037 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2180,Z6072,Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7357 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4500 u27 27),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1503 93),(R Z5155 u78 78),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2323 109),Z6638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3105,Z7601,Z3105,Z3105⟩⟩,⟨⟨Z813,(R Z4760 u78 78),Z813,Z813⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5299,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z6932,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3393⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,⟨(R u88 Z1123 88),(R (R Z4948 u12 12) u76 76),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨(R Z2018 u40 40),Z5792,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2771,Z7255,Z2771,Z2771⟩⟩,⟨⟨Z296,(R (R Z4108 u12 12) u76 76),Z296,Z296⟩,⟨(R u26 Z1321 26),(R (R Z5053 u12 12) u76 76),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2218 43),Z6218,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u26 Z2965 26),(R Z7388 u16 16),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z512,Z4604,Z512,Z512⟩,⟨Z1534,(R Z5173 u78 78),Z1534,Z1534⟩,⟨(R u109 Z2356 109),(R (R Z6763 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3165,(R (R Z7711 u64 64) u128 128),Z3165,Z3165⟩⟩,⟨⟨(R u26 Z894 26),Z4791,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1781,Z5374,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3488⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨Z1141,(R (R (R Z4993 u12 12) u27 27) u76 76),Z1141,Z1141⟩,⟨(R u104 Z2080 104),Z5847,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u23 Z2796 23),(R Z7296 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4160 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1397,(R Z5072 u78 78),Z1397,Z1397⟩,⟨(R u107 Z2239 107),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3011 43),Z7435,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4696,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1599 93),(R Z5190 u78 78),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3207 u128 128),(R (R Z7781 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z988 u87 87),Z4866,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1863 u40 40),Z5495,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2650,(R Z7054 u16 16),Z2650,Z2650⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1027 88),(R (R (R Z4913 u12 12) u76 76) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u109 Z1931 109),(R Z5696 u27 27),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),(R (R Z7172 u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3980 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 Z1244 88),(R (R Z5024 u12 12) u76 76),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u104 Z2100 104),Z6012,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),(R Z7325 u16 16),(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u104 Z388 104),Z4248,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R (R Z1460 u76 76) u90 90),(R (R Z5133 u27 27) u78 78),(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2309 45),Z6562,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3080,(R (R Z7500 u64 64) u128 128),Z3080,Z3080⟩⟩,⟨⟨Z756,(R (R Z4744 u12 12) u76 76),Z756,Z756⟩,⟨(R u88 Z1656 88),Z5271,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u113 Z2519 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z4932 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u104 Z1980 104),Z5776,(R u104 Z1980 104),(R u104 Z1980 104)⟩,⟨Z2749,Z7200,Z2749,Z2749⟩⟩,⟨⟨Z268,(R (R Z4082 u12 12) u76 76),Z268,Z268⟩,⟨(R u26 Z1309 26),(R (R Z5041 u12 12) u76 76),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2199,Z6094,Z2199,Z2199⟩,⟨(R u113 Z2937 113),(R Z7362 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,Z4556,Z455,Z455⟩,⟨(R u93 Z1510 93),(R Z5160 u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2328 109),(R (R Z6686 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3117 45),(R (R Z7617 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R Z4765 u78 78),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1755,Z5303,Z1755,Z1755⟩,⟨(R u113 Z2554 113),Z6941,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R (R Z4954 u12 12) u27 27) u76 76),Z1127,Z1127⟩,⟨(R u104 Z2025 104),Z5811,(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2776,Z7262,Z2776,Z2776⟩⟩,⟨⟨Z300,(R (R Z4116 u12 12) u76 76),Z300,Z300⟩,⟨(R u26 Z1325 26),(R Z5057 u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2224 43),(R Z6236 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2983,(R Z7393 u16 16),Z2983,Z2983⟩⟩,⟨⟨(R u107 Z554 107),Z4632,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1538 26),(R Z5177 u78 78),(R u26 Z1538 26),(R u26 Z1538 26)⟩,⟨(R u109 Z2361 109),(R Z6769 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3180 u64 64),Z7737,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z932,Z4798,Z932,Z932⟩,⟨(R u107 Z1815 107),Z5381,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7007,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3498⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3868,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u23 Z1161 23),(R (R (R Z4997 u12 12) u27 27) u76 76),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 Z2084 104),Z5853,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2808,(R Z7300 u16 16),Z2808,Z2808⟩⟩,⟨⟨(R Z351 u87 87),(R Z4169 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1404,(R Z5080 u78 78),Z1404,Z1404⟩,⟨(R u43 Z2243 43),Z6332,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3033 107),Z7445,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z692 u16 16),Z4704,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1605,Z5199,Z1605,Z1605⟩,⟨(R u104 Z2479 104),(R (R Z6855 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3211,(R (R Z7795 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z993,Z4880,Z993,Z993⟩,⟨(R u104 Z1870 104),(R Z5664 u27 27),(R u104 Z1870 104),(R u104 Z1870 104)⟩,⟨Z2662,(R Z7065 u16 16),Z2662,Z2662⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R (R Z4917 u12 12) u76 76) u78 78),Z1031,Z1031⟩,⟨Z1953,(R Z5701 u27 27),Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z7177 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R Z1248 u87 87) 88),(R (R Z5028 u12 12) u76 76),(R u88 (R Z1248 u87 87) 88),(R u88 (R Z1248 u87 87) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6034,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u104 Z2869 104),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u104 Z394 104),Z4352,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R (R Z1465 u76 76) u90 90),(R (R Z5137 u27 27) u78 78),(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2313 109),Z6586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3094,Z7534,Z3094,Z3094⟩⟩,⟨⟨Z767,(R (R Z4748 u12 12) u76 76),Z767,Z767⟩,⟨Z1663,Z5275,Z1663,Z1663⟩,⟨(R u49 Z2525 49),(R Z6922 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3765,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z4936 u12 12) u76 76),Z1103,Z1103⟩,⟨(R u104 Z1984 104),Z5781,(R u104 Z1984 104),(R u104 Z1984 104)⟩,⟨Z2756,(R (R Z7226 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z272,(R (R Z4096 u12 12) u76 76),Z272,Z272⟩,⟨(R u26 Z1313 26),(R (R Z5045 u12 12) u76 76),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2203,(R Z6170 u16 16),Z2203,Z2203⟩,⟨(R u26 Z2950 26),(R Z7367 u16 16),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R u26 Z476 26),Z4572,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u93 Z1516 93),(R Z5165 u78 78),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2332 45),(R (R Z6700 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3139 109),(R (R Z7629 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4772 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1772,Z5309,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3828,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),(R (R Z4959 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u104 Z2032 104),Z5828,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2781,(R (R Z7277 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z4120 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1388,(R Z5064 u78 78),Z1388,Z1388⟩,⟨(R u107 Z2229 107),(R Z6260 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2993,Z7402,Z2993,Z2993⟩⟩,⟨⟨(R Z559 u76 76),Z4648,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1554 93),(R Z5182 u78 78),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6776 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3189,(R (R Z7747 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z960 u27 27),(R Z4845 u27 27),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u107 Z1828 107),Z5393,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2633,Z7027,Z2633,Z2633⟩,Z3524⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3876,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1165 23),(R (R (R Z5001 u12 12) u27 27) u76 76),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u104 Z2088 104),Z5862,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2827,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4180 u78 78),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1410,(R Z5085 u78 78),Z1410,Z1410⟩,⟨(R u43 Z2248 43),(R (R Z6348 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u107 Z3042 107),Z7453,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z696,Z4720,Z696,Z696⟩,⟨(R u93 Z1614 93),(R Z5210 u27 27),(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2507 113),(R (R Z6883 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3236 u64 64),Z7827,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1003,Z4896,Z1003,Z1003⟩,⟨(R u104 Z1876 104),(R Z5669 u27 27),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2671,Z7086,Z2671,Z2671⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1017,Z4902,Z1017,Z1017⟩,⟨Z1887,(R Z5684 u27 27),Z1887,Z1887⟩,⟨Z2677,Z7140,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z199 1),Z3881,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u23 Z1172 23) u24 24),(R (R Z5016 u12 12) u76 76),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨(R u104 Z2093 104),Z5870,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨(R Z2837 u87 87),(R Z7315 u16 16),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z380,Z4216,Z380,Z380⟩,⟨(R u26 Z1426 26),(R Z5097 u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2273 107),Z6506,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3067,(R (R Z7467 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4734 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1646 u16 16) u24 24),(R Z5252 u27 27),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2512 113),Z6898,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3261 u128 128),(R (R Z7847 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z35,Z35⟩,⟨Z1039,(R (R Z4922 u12 12) u76 76),Z1039,Z1039⟩,⟨Z1968,Z5765,Z1968,Z1968⟩,⟨(R u113 Z2726 113),(R Z7184 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z256,(R (R (R Z4052 u12 12) u76 76) u78 78),Z256,Z256⟩,⟨(R u88 Z1253 88),(R (R Z5034 u12 12) u76 76),(R u88 Z1253 88),(R u88 Z1253 88)⟩,⟨Z2176,Z6062,Z2176,Z2176⟩,⟨(R u88 Z2879 88),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4484 u27 27),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R u93 Z1499 93),(R Z5152 u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2320 109),(R (R Z6599 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3102,(R (R Z7587 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z776,(R Z4753 u78 78),Z776,Z776⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5291,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2530 49),(R Z6928 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z4944 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1994,Z5786,Z1994,Z1994⟩,⟨Z2763,Z7248,Z2763,Z2763⟩⟩,⟨⟨Z289,(R (R Z4102 u12 12) u76 76),Z289,Z289⟩,⟨(R u26 Z1318 26),(R (R Z5050 u12 12) u76 76),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u43 Z2213 43),Z6198,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u26 Z2961 26),(R Z7380 u16 16),(R u26 Z2961 26),(R u26 Z2961 26)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4588,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 Z1531 26),(R Z5170 u78 78),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 Z2337 45),(R (R Z6730 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7696 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4787 u27 27),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5357 u27 27),Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z6987,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1138,(R (R Z4964 u12 12) u76 76),Z1138,Z1138⟩,⟨(R u104 Z2077 104),Z5835,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2786,(R (R Z7292 u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z335,(R Z4152 u78 78),Z335,Z335⟩,⟨Z1393,(R Z5069 u78 78),Z1393,Z1393⟩,⟨(R u107 Z2235 107),(R Z6286 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2998 u90 90),Z7419,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u109 Z657 109),Z4688,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u23 Z1581 23),(R Z5187 u78 78),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6797,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,(R (R Z7767 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R Z984 u87 87),Z4861,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1853,(R Z5451 u27 27),Z1853,Z1853⟩,⟨Z2647,(R (R Z7036 u64 64) u128 128),Z2647,Z2647⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1022 88),(R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u109 Z1924 109),(R Z5693 u27 27),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R (R Z7166 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1241 88),(R (R Z5020 u12 12) u76 76),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u104 Z2097 104),Z5972,(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨Z2841,(R Z7321 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R u88 Z385 88),Z4236,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1446,(R (R Z5128 u27 27) u78 78),Z1446,Z1446⟩,⟨(R u45 Z2300 45),Z6542,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3076,(R (R Z7485 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨Z752,(R (R Z4741 u12 12) u76 76),Z752,Z752⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),(R Z5257 u27 27),(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z6908,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,(R (R Z7852 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1077 93),(R (R Z4929 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1973 104),Z5770,(R u104 Z1973 104),(R u104 Z1973 104)⟩,⟨Z2743,Z7192,Z2743,Z2743⟩⟩,⟨⟨Z262,(R (R (R Z4073 u12 12) u27 27) u76 76),Z262,Z262⟩,⟨(R u93 Z1299 93),(R (R Z5038 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2196,Z6074,Z2196,Z2196⟩,⟨(R u113 Z2924 113),(R Z7358 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4506 u27 27),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1506 93),(R Z5156 u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2324 109),(R (R Z6650 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3108 45),Z7602,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z823,(R Z4761 u78 78),Z823,Z823⟩,⟨Z1731,Z5300,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z6933,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩⟩,⟨⟨⟨Z88,Z3811,Z88,Z88⟩,⟨(R u88 Z1124 88),(R (R Z4949 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z2020 u40 40),Z5793,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2772,(R (R Z7256 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4112 u12 12) u76 76),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u26 Z1322 26),(R (R Z5054 u12 12) u76 76),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u43 Z2221 43),Z6226,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2973,(R Z7389 u16 16),Z2973,Z2973⟩⟩,⟨⟨(R u43 Z525 43),Z4612,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1535,(R Z5174 u78 78),Z1535,Z1535⟩,⟨(R u109 Z2357 109),(R Z6764 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3176,(R (R Z7729 u64 64) u128 128),Z3176,Z3176⟩⟩,⟨⟨Z906,Z4795,Z906,Z906⟩,⟨Z1782,Z5377,Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z7002,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩⟩,⟨⟨⟨Z164,Z3861,Z164,Z164⟩,⟨Z1146,(R (R (R Z4994 u12 12) u27 27) u76 76),Z1146,Z1146⟩,⟨(R u104 Z2081 104),Z5848,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u23 Z2797 23),(R Z7297 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨Z348,(R Z4162 u78 78),Z348,Z348⟩,⟨Z1398,(R (R Z5076 u27 27) u78 78),Z1398,Z1398⟩,⟨(R u107 Z2240 107),Z6306,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u43 Z3016 43),Z7442,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4700,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1601 93),(R Z5191 u78 78),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6839,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3208 u128 128),Z7787,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z989,Z4867,Z989,Z989⟩,⟨(R u104 Z1864 104),Z5499,(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2651,(R Z7058 u16 16),Z2651,Z2651⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1028 88),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1939,(R Z5698 u27 27),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7173 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4002 u27 27),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1245 88),(R (R Z5025 u12 12) u76 76),(R u88 Z1245 88),(R u88 Z1245 88)⟩,⟨(R u104 Z2101 104),Z6014,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),(R Z7327 u16 16),(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4252,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1461 u90 90),(R (R Z5134 u27 27) u78 78),(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2310 45),(R (R Z6566 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3082,Z7517,Z3082,Z3082⟩⟩,⟨⟨Z758,(R (R Z4745 u12 12) u76 76),Z758,Z758⟩,⟨Z1657,Z5272,Z1657,Z1657⟩,⟨(R u113 Z2521 113),(R Z6917 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R (R Z4933 u12 12) u76 76),Z1100,Z1100⟩,⟨(R u104 Z1981 104),Z5777,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2750,(R (R Z7201 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z269,(R (R Z4084 u12 12) u76 76),Z269,Z269⟩,⟨(R u26 Z1310 26),(R (R Z5042 u12 12) u76 76),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2200,(R (R Z6098 u64 64) u128 128),Z2200,Z2200⟩,⟨Z2942,(R Z7363 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z459,Z4560,Z459,Z459⟩,⟨(R u93 Z1513 93),(R Z5161 u78 78),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2329,(R (R Z6688 u64 64) u128 128),Z2329,Z2329⟩,⟨(R u45 Z3119 45),Z7623,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z827 u78 78),(R Z4766 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1756,Z5305,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6942,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R (R Z4956 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u104 Z2026 104),Z5812,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2777,Z7263,Z2777,Z2777⟩⟩,⟨⟨Z307,(R (R Z4117 u12 12) u76 76),Z307,Z307⟩,⟨(R u26 Z1326 26),(R Z5058 u78 78),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2225 43),(R Z6252 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2984,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨(R u107 Z556 107),Z4636,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1539,(R Z5178 u78 78),Z1539,Z1539⟩,⟨(R u109 Z2363 109),(R Z6770 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3181 u64 64),Z7739,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z933 u90 90),Z4809,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u107 Z1818 107),Z5382,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),(R (R Z7008 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3873,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u23 Z1162 23),(R (R (R Z4998 u12 12) u27 27) u76 76),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u104 Z2085 104),Z5855,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2815,(R Z7302 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R Z352 u87 87),(R Z4171 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1407,(R Z5081 u78 78),Z1407,Z1407⟩,⟨(R u43 Z2244 43),Z6334,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3035 107),Z7449,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z693 u16 16),Z4708,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1608,Z5204,Z1608,Z1608⟩,⟨(R Z2484 u128 128),(R (R Z6877 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7796 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z997,Z4882,Z997,Z997⟩,⟨Z1873,(R Z5665 u27 27),Z1873,Z1873⟩,⟨Z2663,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1032 88),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1962,(R Z5706 u27 27),Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z7178 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z4032,Z244,Z244⟩,⟨(R u88 (R Z1249 u87 87) 88),(R (R Z5030 u12 12) u76 76),(R u88 (R Z1249 u87 87) 88),(R u88 (R Z1249 u87 87) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6038 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2870 88),(R Z7343 u16 16),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4356,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u93 Z1493 93),(R Z5148 u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2314 109),Z6592,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3098,Z7536,Z3098,Z3098⟩⟩,⟨⟨Z772,(R (R Z4749 u12 12) u76 76),Z772,Z772⟩,⟨(R u88 Z1665 88),Z5276,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u49 Z2526 49),(R Z6923 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3769,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R (R Z4937 u12 12) u76 76),Z1104,Z1104⟩,⟨(R u104 Z1985 104),Z5782,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2757,Z7238,Z2757,Z2757⟩⟩,⟨⟨Z273,(R (R Z4097 u12 12) u76 76),Z273,Z273⟩,⟨(R u26 Z1314 26),(R (R Z5046 u12 12) u76 76),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2204,(R Z6172 u16 16),Z2204,Z2204⟩,⟨(R u26 Z2953 26),(R Z7368 u16 16),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u26 Z478 26),Z4576,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u93 Z1517 93),(R Z5166 u78 78),(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2333 45),(R (R Z6706 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7631 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1774,Z5310,Z1774,Z1774⟩,⟨Z2575,Z6961,Z2575,Z2575⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3829,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),(R (R Z4960 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2035,Z5829,Z2035,Z2035⟩,⟨Z2782,(R (R Z7286 u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z315,(R Z4124 u78 78),Z315,Z315⟩,⟨Z1389,(R Z5065 u78 78),Z1389,Z1389⟩,⟨(R u107 Z2230 107),(R Z6266 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2994 u90 90),Z7406,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨Z618,Z4676,Z618,Z618⟩,⟨Z1560,(R Z5183 u78 78),Z1560,Z1560⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6777 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3193,(R (R Z7753 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z970,(R Z4846 u27 27),Z970,Z970⟩,⟨(R u107 Z1830 107),Z5408,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2635,(R (R Z7030 u64 64) u128 128),Z2635,Z2635⟩,Z3525⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3877,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u23 Z1166 23),(R (R Z5012 u12 12) u76 76),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u104 Z2089 104),Z5864,(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨Z2830,(R Z7307 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4184 u78 78),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1411,(R Z5086 u78 78),Z1411,Z1411⟩,⟨(R u43 Z2250 43),Z6386,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3044 107),Z7456,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z697 u16 16),Z4724,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1617,Z5219,Z1617,Z1617⟩,⟨(R u113 Z2508 113),(R Z6885 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3237,(R (R Z7829 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1004,Z4897,Z1004,Z1004⟩,⟨Z1879,(R Z5671 u27 27),Z1879,Z1879⟩,⟨Z2672,(R (R Z7094 u64 64) u128 128),Z2672,Z2672⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1018,Z1018⟩,⟨Z1890,(R Z5685 u27 27),Z1890,Z1890⟩,⟨Z2678,Z7142,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1238 88),(R (R Z5017 u12 12) u76 76),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u104 Z2094 104),Z5871,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R Z2838 u87 87),(R Z7316 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z381,Z4220,Z381,Z381⟩,⟨(R u26 Z1428 26),(R Z5098 u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2274 107),Z6518,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3073 u64 64),Z7479,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4735 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1647 u24 24) u64 64),(R Z5253 u27 27),(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6900 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3262 u128 128),(R (R Z7848 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,(R (R (R Z4925 u12 12) u27 27) u76 76),Z1042,Z1042⟩,⟨(R Z1969 u40 40),Z5766,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z2731,(R Z7186 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z258,(R (R Z4056 u12 12) u76 76),Z258,Z258⟩,⟨Z1254,(R (R Z5035 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2177,Z6066,Z2177,Z2177⟩,⟨(R u104 (R u88 Z2882 88) 104),(R Z7353 u16 16),(R u104 (R u88 Z2882 88) 104),(R u104 (R u88 Z2882 88) 104)⟩⟩,⟨⟨Z406,(R Z4492 u27 27),Z406,Z406⟩,⟨(R u93 Z1500 93),(R Z5153 u78 78),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2321 109),(R (R Z6600 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3103 u128 128),Z7593,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z811,(R (R Z4756 u27 27) u78 78),Z811,Z811⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5292,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6929 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z4946 u12 12) u76 76),Z1115,Z1115⟩,⟨Z1996,Z5787,Z1996,Z1996⟩,⟨Z2768,Z7249,Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4103 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u26 Z1319 26),(R (R Z5051 u12 12) u76 76),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u43 Z2214 43),Z6206,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u26 Z2962 26),(R Z7381 u16 16),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4589,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1532 26),(R Z5171 u78 78),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2338 45),(R Z6732 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7703,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4789,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5360 u27 27),Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3465⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z1139,(R (R Z4965 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u104 Z2078 104),Z5836,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2787,(R Z7293 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z341,(R Z4156 u78 78),Z341,Z341⟩,⟨Z1394,(R Z5070 u78 78),Z1394,Z1394⟩,⟨(R u107 Z2236 107),(R Z6288 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2999,(R (R Z7422 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z659 109),Z4690,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5188 u78 78),Z1582,Z1582⟩,⟨Z2435,(R (R Z6805 u64 64) u128 128),Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z985 u87 87),Z4863,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1858 u40 40),(R Z5453 u27 27),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2648,(R Z7037 u16 16),Z2648,Z2648⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R (R (R Z4911 u12 12) u76 76) u78 78),Z1024,Z1024⟩,⟨(R u109 Z1925 109),(R Z5694 u27 27),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2686 49),Z7170,(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1242 88),(R (R Z5021 u12 12) u76 76),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u104 Z2098 104),Z5990,(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7322 u16 16),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u104 Z386 104),Z4240,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1448,(R (R Z5130 u27 27) u78 78),Z1448,Z1448⟩,⟨(R u45 Z2301 45),Z6550,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R (R Z7487 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z753,(R (R Z4742 u12 12) u76 76),Z753,Z753⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5269,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z6910,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1088 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1975,Z5773,Z1975,Z1975⟩,⟨Z2745,Z7193,Z2745,Z2745⟩⟩,⟨⟨Z263,(R (R (R Z4075 u12 12) u27 27) u76 76),Z263,Z263⟩,⟨(R Z1304 u90 90),(R (R Z5039 u12 12) u76 76),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2197,Z6086,Z2197,Z2197⟩,⟨(R u113 Z2928 113),(R Z7360 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4508 u27 27),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1507 93),(R Z5157 u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2325 109),(R (R Z6652 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3111 45),(R (R Z7604 u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R Z4763 u78 78),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1742,Z5301,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z6936,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3813,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1125 88),(R (R Z4950 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z2021 u40 40),Z5801,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2774,Z7260,Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4113 u12 12) u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u26 Z1323 26),(R (R Z5055 u12 12) u76 76),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u43 Z2222 43),(R (R Z6230 u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2975,(R Z7390 u16 16),Z2975,Z2975⟩⟩,⟨⟨(R u43 Z530 43),Z4620,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u26 Z1536 26),(R Z5175 u78 78),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u109 Z2358 109),(R Z6765 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3178,(R (R Z7732 u64 64) u128 128),Z3178,Z3178⟩⟩,⟨⟨(R Z930 u90 90),Z4796,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1784,Z5378,Z1784,Z1784⟩,⟨(R u113 Z2613 113),Z7004,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3495⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3863,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u23 Z1159 23),(R (R (R Z4995 u12 12) u27 27) u76 76),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z2082 104),Z5850,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2804,(R Z7298 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z349 u87 87),(R Z4166 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1400,(R Z5078 u78 78),Z1400,Z1400⟩,⟨(R u107 Z2241 107),Z6312,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 Z3028 107),(R (R Z7443 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z679,Z4701,Z679,Z679⟩,⟨(R u93 Z1602 93),(R Z5192 u78 78),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6847 u64 64) u128 128),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3209,(R (R Z7790 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨Z991,Z4873,Z991,Z991⟩,⟨Z1867,Z5503,Z1867,Z1867⟩,⟨Z2652,(R Z7059 u16 16),Z2652,Z2652⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1029,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1029,Z1029⟩,⟨Z1943,(R Z5699 u27 27),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R Z7174 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1246 88),(R (R Z5026 u12 12) u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6026 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R (R Z2866 u24 24) u40 40) u64 64),(R Z7328 u16 16),(R (R (R Z2866 u24 24) u40 40) u64 64),(R (R (R Z2866 u24 24) u40 40) u64 64)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4266 u27 27),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R Z1462 u76 76) u90 90),(R (R Z5135 u27 27) u78 78),(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2311 45),(R (R Z6568 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3087,Z7522,Z3087,Z3087⟩⟩,⟨⟨Z761,(R (R Z4746 u12 12) u76 76),Z761,Z761⟩,⟨(R u88 Z1659 88),Z5273,(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨Z2522,(R Z6918 u16 16),Z2522,Z2522⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R (R Z4934 u12 12) u76 76),Z1101,Z1101⟩,⟨(R u104 Z1982 104),Z5779,(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2754,Z7210,Z2754,Z2754⟩⟩,⟨⟨Z270,(R (R Z4088 u12 12) u76 76),Z270,Z270⟩,⟨(R u26 Z1311 26),(R (R Z5043 u12 12) u76 76),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2201,(R (R Z6100 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2946,(R Z7365 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u26 Z465 26),Z4562,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u93 Z1514 93),(R Z5162 u78 78),(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2330 45),Z6694,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3134 109),(R (R Z7626 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z828 u76 76),(R Z4767 u78 78),(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1768,Z5306,Z1768,Z1768⟩,⟨(R u113 Z2556 113),(R (R Z6945 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3826,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R Z4957 u12 12) u76 76),Z1131,Z1131⟩,⟨(R u104 Z2028 104),Z5814,(R u104 Z2028 104),(R u104 Z2028 104)⟩,⟨Z2778,(R (R Z7264 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u23 Z308 23),(R (R Z4118 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u26 Z1327 26),(R (R Z5061 u27 27) u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2226 107),(R Z6256 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2986,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z557 107),Z4640,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1547 93),(R Z5180 u78 78),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4839 u27 27),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1819 107),Z5384,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,(R (R Z7015 u64 64) u128 128),Z2626,Z2626⟩,Z3517⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3874,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u23 Z1163 23),(R (R (R Z4999 u12 12) u27 27) u76 76),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u104 Z2086 104),Z5856,(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2818,(R Z7303 u16 16),Z2818,Z2818⟩⟩,⟨⟨Z353,(R Z4172 u78 78),Z353,Z353⟩,⟨Z1408,(R Z5083 u78 78),Z1408,Z1408⟩,⟨(R u43 Z2245 43),Z6340,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3037 107),Z7451,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z694 u16 16),Z4712,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1610 93),Z5205,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2505 49),(R (R Z6880 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3234 u64 64),(R (R Z7816 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z998,Z4886,Z998,Z998⟩,⟨(R u104 Z1874 104),(R Z5667 u27 27),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2665,Z7073,Z2665,Z2665⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1033 88),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R Z1964 u40 40),(R Z5707 u27 27),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2719 113),(R Z7179 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z4036,Z247,Z247⟩,⟨(R u88 (R Z1250 u87 87) 88),(R (R Z5031 u12 12) u76 76),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6042,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u104 Z2872 104),(R Z7344 u16 16),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u88 Z396 88),Z4364,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u93 Z1494 93),(R Z5149 u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2315 109),Z6594,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3099 u128 128),(R (R Z7538 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z773,(R (R Z4750 u12 12) u76 76),Z773,Z773⟩,⟨(R u88 Z1668 88),Z5279,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u49 Z2527 49),(R Z6924 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R (R Z4940 u12 12) u27 27) u76 76),Z1105,Z1105⟩,⟨Z1986,Z5783,Z1986,Z1986⟩,⟨Z2759,Z7239,Z2759,Z2759⟩⟩,⟨⟨Z276,(R (R Z4099 u12 12) u76 76),Z276,Z276⟩,⟨(R u26 Z1315 26),(R (R Z5047 u12 12) u76 76),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2205,Z6174,Z2205,Z2205⟩,⟨(R u26 Z2956 26),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4580,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u93 Z1518 93),(R Z5167 u78 78),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2334 45),(R (R Z6710 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4781,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1775,Z5311,Z1775,Z1775⟩,⟨(R u49 Z2576 49),Z6962,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),(R (R Z4961 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2038,Z5830,Z2038,Z2038⟩,⟨Z2783,Z7288,Z2783,Z2783⟩⟩,⟨⟨(R u23 Z320 23),(R Z4128 u78 78),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1390,(R Z5066 u78 78),Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R Z6278 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2995 u90 90),(R (R Z7410 u64 64) u128 128),(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u45 Z622 45),Z4684,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1571 u78 78) u90 90),(R Z5184 u78 78),(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3201,Z7760,Z3201,Z3201⟩⟩,⟨⟨Z971,(R Z4847 u27 27),Z971,Z971⟩,⟨Z1833,Z5409,Z1833,Z1833⟩,⟨Z2639,Z7031,Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3878,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u23 Z1167 23),(R (R Z5013 u12 12) u76 76),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u104 Z2090 104),Z5866,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨Z2834,(R Z7309 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),(R Z4188 u78 78),(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1412,(R Z5087 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2269 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),Z7457,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z724,Z4728,Z724,Z724⟩,⟨(R Z1623 u87 87),Z5221,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2509 113),Z6886,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3252,(R (R Z7831 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨Z1005,Z4898,Z1005,Z1005⟩,⟨(R u104 Z1880 104),(R Z5672 u27 27),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2674,Z7098,Z2674,Z2674⟩,Z3653⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37592 ok37592)
