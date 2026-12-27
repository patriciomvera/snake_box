import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s33505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260709) (lf 1062957276816310340) (lf 57349)) (node (lf 10773096719422698307588) (lf 83564762955792) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595147973) (lf 8265096200508301541416) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638241477) (lf 720657313635139596) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760605869320014209028) (lf 3342673) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26941055131685) (lf 1144052852273938448) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858267791) (lf 138553498501216) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826438291535) (lf 1062937482922655764) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953526441) (lf 10603446300) (lf 12953526441) (lf 12953526441)) (node (lf 1777863) (lf 14966816928) (lf 1777863) (lf 1777863)) (node (lf 7852597305) (lf 107764757299268) (lf 7852597305) (lf 7852597305))) (node (node (lf 88520954912905) (lf 1597484) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 1144030862041055260) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 639585917098639368) (lf 15101305045) (lf 15101305045)) (node (lf 17249067233) (lf 1044926379994775590) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1335435) (lf 3244337) (lf 1335435) (lf 1335435)) (node (lf 1368199) (lf 105557411463184) (lf 1368199) (lf 1368199)) (node (lf 5302231115) (lf 1135009369000722476) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 738667307924226060) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885804043) (lf 3408225) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 86871619387416) (lf 12819161231) (lf 12819161231)) (node (lf 44535388905489) (lf 7600977398250670227520) (lf 44535388905489) (lf 44535388905489)) (node (lf 17248936173) (lf 7674728321559367811092) (lf 17248936173) (lf 17248936173))) (node (node (lf 12013707411) (lf 123158389325840) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 1144006672784883740) (lf 138001394393259) (lf 138001394393259)) (node (lf 729173) (lf 140752454975524) (lf 729173) (lf 729173)) (node (lf 16980599019) (lf 1062977066146562152) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 14227767331) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 102265185058846) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 6125057697579801018376) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 1153022671085568042) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 954855485616750608) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 105565599039546) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638012073) (lf 1062926485121531916) (lf 15638012073) (lf 15638012073))) (node (node (lf 15944059559941) (lf 3195245) (lf 15944059559941) (lf 15944059559941)) (node (lf 1369129474381414416) (lf 1008889885857513496) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 680003) (lf 9298167936022699835476) (lf 680003) (lf 680003)) (node (lf 7986896947) (lf 765703206855852070) (lf 7986896947) (lf 7986896947))) (node (node (lf 116558434312338) (lf 107212987154460) (lf 116558434312338) (lf 116558434312338)) (node (lf 16912982202) (lf 15033171996) (lf 16912982202) (lf 16912982202)) (node (lf 1007709) (lf 1062965521945559082) (lf 1007709) (lf 1007709)) (node (lf 139105067245757) (lf 7010528450110397169700) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 34636696870935) (lf 900827140340645946) (lf 34636696870935) (lf 34636696870935)) (node (lf 117111747289221) (lf 7822320294045380313118) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 801715503818473480) (lf 876647) (lf 876647)) (node (lf 3293455) (lf 140749836845104) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9597689991) (lf 3293511) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 15033171984) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629901) (lf 116561655005256) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 1153051256375050252) (lf 15772246187) (lf 15772246187))) (node (node (lf 13691363460) (lf 3473785) (lf 13691363460) (lf 13691363460)) (node (lf 12819308711) (lf 9371783742546483036184) (lf 12819308711) (lf 12819308711)) (node (lf 9002984002601856041108) (lf 103363488931852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1135041812513980628) (lf 12617777200) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1302679) (lf 878307491057238046) (lf 1302679) (lf 1302679)) (node (lf 17114341567) (lf 1135012667535654940) (lf 17114341567) (lf 17114341567)) (node (lf 1728667) (lf 17181597884) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529118) (lf 8560118002699601379364) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 123708011454617) (lf 918844288233209928) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503843527) (lf 123156577386536) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 1098981672299167752) (lf 1990819) (lf 1990819)) (node (lf 3522841) (lf 1099005860212703280) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155655) (lf 3211559) (lf 1099008064067895404) (lf 155655)) (node (lf 10773348923200854310916) (lf 10200743952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 114912455598217) (lf 13422362668) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 747685508469276684) (lf 15906676901) (lf 15906676901))) (node (node (lf 92919001325701) (lf 3473749) (lf 92919001325701) (lf 92919001325701)) (node (lf 59926403964965) (lf 10200776728) (lf 59926403964965) (lf 59926403964965)) (node (lf 8191291231262545068174) (lf 7600923351756606799930) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1648386740300070990) (lf 828743699055116308) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 44531361882121) (lf 13086457872) (lf 44531361882121) (lf 44531361882121)) (node (lf 105565532782744) (lf 927828389891653660) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023635) (lf 129757338665068) (lf 2023635) (lf 2023635)) (node (lf 1693418338057388088) (lf 134153036365940) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 101715631349897) (lf 12482723875) (lf 101715631349897) (lf 101715631349897)) (node (lf 141300197744829) (lf 7084306415907579953182) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980353237) (lf 7674512142180183867400) (lf 16980353237) (lf 16980353237)) (node (lf 17249050817) (lf 140750106181670) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 123151744991248) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 1008916274136809516) (lf 13893214411) (lf 13893214411)) (node (lf 15503777959) (lf 8707601870102859120652) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 104465014505614) (lf 7822131139562495524888) (lf 104465014505614) (lf 104465014505614)) (node (lf 114912858317001) (lf 9298086860234290741312) (lf 114912858317001) (lf 114912858317001)) (node (lf 17248936145) (lf 1153055654958497812) (lf 17248936145) (lf 17248936145))) (node (node (lf 15944596496403) (lf 878288798956634136) (lf 15944596496403) (lf 15944596496403)) (node (lf 102816351084699) (lf 112155286667292) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288921) (lf 1044957720237375526) (lf 6510288921) (lf 6510288921)) (node (lf 17114816699) (lf 1099008062188847212) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579283) (lf 15033172003) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 113260301500446) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 7010501413119470108680) (lf 123709890896033) (lf 123709890896033)) (node (lf 3547567) (lf 8707718980185845383210) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3408193) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061833) (lf 105557411594256) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939107644646129676) (lf 116560715481146) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7315742795) (lf 1153022669072302092) (lf 7315742795) (lf 7315742795))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 1378133375235407890) (lf 105563317338136) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1728659) (lf 122606285029384) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 1062940782262845478) (lf 16577880243) (lf 16577880243))) (node (node (lf 1677910035) (lf 107215269134364) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956091) (lf 900822184887795740) (lf 69823350956091) (lf 69823350956091)) (node (lf 679963) (lf 140752455024682) (lf 679963) (lf 679963)) (node (lf 141304224653533) (lf 828752495148138532) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777367054) (lf 1135014320964337722) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412634141899923931268) (lf 9371873817837565493278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 882780298319101960) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 129754989428784) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 1044928033423917192) (lf 918836583665713168) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132620) (lf 113263388508236) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68726792233005) (lf 1098966279539032078) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593089371192508422) (lf 3375485) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855785096216887446) (lf 9298059816646293913624) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 729111) (lf 950352989393338382) (lf 729111) (lf 729111)) (node (lf 138554908639444) (lf 129753110380592) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 31337759301653) (lf 1008913529518686238) (lf 31337759301653) (lf 31337759301653)) (node (lf 17114325179) (lf 954873077803057180) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956932425629850) (lf 1044942872669478980) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 1044938478649671716) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123158188531870) (lf 1144024269602144328) (lf 123158188531870) (lf 123158188531870)) (node (lf 1646665) (lf 9297996775047603634216) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 8560226073697495678984) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 140750106279986) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 1153035866567475262) (lf 1138821)) (node (lf 125355399856260) (lf 1008889885857349648) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107668906121) (lf 15033172012) (lf 128107668906121) (lf 128107668906121)) (node (lf 1892455) (lf 855771899526365196) (lf 1892455) (lf 1892455))) (node (node (lf 756688309476966532) (lf 3424599) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59926672416781) (lf 918817891967795224) (lf 59926672416781) (lf 59926672416781)) (node (lf 1712209) (lf 8265096210403906191418) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 8707691946493453205524) (lf 17114718439) (lf 17114718439))) (node (node (lf 10035389073414974177288) (lf 1335312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104751532957843482) (lf 1144001175226662940) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1826967) (lf 1004393987374891044) (lf 1826967) (lf 1826967)) (node (lf 8389615731) (lf 1062953976402378814) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 12886237248) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197728417) (lf 864777994169057310) (lf 141300197728417) (lf 141300197728417)) (node (lf 1040479) (lf 87970057420808) (lf 1040479) (lf 1040479)) (node (lf 3162371) (lf 103365501911082) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3326259) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061863) (lf 10603446288) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 1135019264605519916) (lf 13893197963) (lf 13893197963)) (node (lf 7047028777) (lf 846770197829599244) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 130854635749518) (lf 92369177608216) (lf 130854635749518) (lf 130854635749518)) (node (lf 14027448521) (lf 9371900858127027437632) (lf 14027448521) (lf 14027448521)) (node (lf 17248886993) (lf 828752502127525924) (lf 17248886993) (lf 17248886993))) (node (node (lf 46731190509573) (lf 878304192119652376) (lf 46731190509573) (lf 46731190509573)) (node (lf 9224227824150620029082) (lf 138546786959388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101272277) (lf 950360687853895722) (lf 15101272277) (lf 15101272277)) (node (lf 14020088513050675347548) (lf 6789149506826970382372) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12550627467) (lf 16912449571) (lf 12550627467) (lf 12550627467)) (node (lf 97926681115941660810297348) (lf 139648580960286) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345375905) (lf 1153011673687425032) (lf 141302345375905) (lf 141302345375905)) (node (lf 3293449) (lf 9003074050948594499626) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 101716168335525) (lf 138546786959376) (lf 101716168335525) (lf 101716168335525)) (node (lf 112713566560397) (lf 109964048269376) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040960235) (lf 1062952875548573708) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000834017453136398098442) (lf 3482023) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12550824083) (lf 116558433779736) (lf 12550824083) (lf 12550824083)) (node (lf 102762089264516544363790356) (lf 122604673695752) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566579) (lf 828755800662409258) (lf 8389566579) (lf 8389566579))) (node (node (lf 2080563207) (lf 116561319460892) (lf 2080563207) (lf 2080563207)) (node (lf 12953575611) (lf 1008908577555300380) (lf 12953575611) (lf 12953575611)) (node (lf 104576584825608356753915930) (lf 122608297689136) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104127525053) (lf 1044925280483147812) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191075032088930599054) (lf 918841539252813888) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5302198343) (lf 9298167906335885885470) (lf 5302198343) (lf 5302198343)) (node (lf 1925351) (lf 7674647250169005228040) (lf 1925351) (lf 1925351)) (node (lf 3178773) (lf 1062953972912341040) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 22541666230281) (lf 22541666230281)) (node (lf 10994520700901422022666) (lf 918839882200645648) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 61028331806791) (lf 139651667968076) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484331) (lf 936852086116188174) (lf 16980484331) (lf 16980484331))) (node (node (lf 13892706443) (lf 3473789) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974287171734) (lf 9298086838244058185752) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 778311) (lf 122606553661476) (lf 778311) (lf 778311)) (node (lf 974951) (lf 828760198708920370) (lf 974951) (lf 974951))) (node (node (lf 10330573011789929414664) (lf 13087604776) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 2089151) (lf 954875276826345500) (lf 2089151) (lf 2089151)) (node (lf 8389402717) (lf 5239505895649074839560) (lf 8389402717) (lf 8389402717)) (node (lf 9445881521099734106334) (lf 8560145024297365651492) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 352291) (lf 1135019269370642508) (lf 352291) (lf 352291)) (node (lf 44535120437257) (lf 7822284270745919422504) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852630117) (lf 1153035862943596552) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 140750106329144) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 1153055658179723332) (lf 1138823)) (node (lf 10847144904496058220550) (lf 92361661317136) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262138234951729288) (lf 918836583665713196) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 108203214782563847118569510) (lf 1062937482385784844) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 900812294652502150) (lf 3391835) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040419495) (lf 1134990677302804504) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412361) (lf 7527172407557188288576) (lf 53331750412361) (lf 53331750412361)) (node (lf 2089199) (lf 1062952876085444628) (lf 2089199) (lf 2089199))) (node (node (lf 10035389090457605734408) (lf 105564055535632) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103916399648939) (lf 918826688060915740) (lf 103916399648939) (lf 103916399648939)) (node (lf 9076798002143725928598) (lf 950363985986175012) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833451) (lf 1098986071956291652) (lf 8523833451) (lf 8523833451))) (node (node (lf 7969822190145161576584) (lf 13690830883) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1153027620231151776) (lf 954849988058644510) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2089183) (lf 936836692550746120) (lf 2089183) (lf 2089183)) (node (lf 3252619) (lf 1098971775351783466) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 3391803) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999399) (lf 11274616848) (lf 57728185999399) (lf 57728185999399)) (node (lf 59928551710733) (lf 1135023662652096556) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108608430249) (lf 828739301008605196) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 35737416572945) (lf 837753097467297816) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101206733) (lf 9371900862525073948744) (lf 15101206733) (lf 15101206733)) (node (lf 140753462198480) (lf 1044925284241702948) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 117108257235091) (lf 954870333587488792) (lf 117108257235091) (lf 117108257235091)) (node (lf 12886450362) (lf 13422362652) (lf 12886450362) (lf 12886450362)) (node (lf 15101272217) (lf 1004407181917274154) (lf 15101272217) (lf 15101272217)) (node (lf 1711436585663037532) (lf 1153012775078117412) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654468628) (lf 17046683683) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 112713432342661) (lf 7527136360068471586846) (lf 112713432342661) (lf 112713432342661)) (node (lf 9445746397716005126304) (lf 8560036922513145774088) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3244301) (lf 882806686598234160) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160359) (lf 13422362640) (lf 128105521160359) (lf 128105521160359)) (node (lf 130306155323533) (lf 123158187999296) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846282987) (lf 1153025967607234572) (lf 16846282987) (lf 16846282987))) (node (node (lf 112159649513604) (lf 3375481) (lf 112159649513604) (lf 112159649513604)) (node (lf 1089973376418857106) (lf 7527109335172172431384) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134704470204565) (lf 87970326142988) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852564565) (lf 1062942981286101034) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253527) (lf 139651063988252) (lf 1253527) (lf 1253527)) (node (lf 1581247) (lf 918839882200645660) (lf 1581247) (lf 1581247)) (node (lf 2056413) (lf 140751649833016) (lf 2056413) (lf 2056413)) (node (lf 9445872513899808129212) (lf 1153019372147982372) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 8191210140077751713934) (lf 1008913531800387648) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 109962437656616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990891) (lf 1153022668803866632) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 140750642249776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760533807327459983364) (lf 3440975) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736881380117200906) (lf 954873077803057168) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100948774286038799349235726) (lf 139651802185806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484301) (lf 738678309751390228) (lf 16980484301) (lf 16980484301))) (node (node (lf 927828394254614662) (lf 3383707) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4362543145) (lf 9298167903037351002136) (lf 4362543145) (lf 4362543145)) (node (lf 974871) (lf 14161281072) (lf 974871) (lf 974871)) (node (lf 2089207) (lf 1044936279357980728) (lf 2089207) (lf 2089207))) (node (node (lf 10330573028832560971784) (lf 1144021519011135528) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 954876376337989660) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820701) (lf 846753704886501384) (lf 6241820701) (lf 6241820701)) (node (lf 9408965512754617893054) (lf 1153051257985663012) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 7600977385056530694184) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852564517) (lf 846754804666581004) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 1098982775300456510) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90117) (lf 3309861) (lf 140750643232836) (lf 90117)) (node (lf 10773348923201055662114) (lf 711652306021711888) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 110514274869385) (lf 9298167911833444024360) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241445) (lf 846758103201513484) (lf 15638241445) (lf 15638241445))) (node (node (lf 92919001325703) (lf 3375445) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055131661) (lf 711652306021744664) (lf 26941055131661) (lf 26941055131661)) (node (lf 131405666967695) (lf 139653010145376) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103782) (lf 1098966279941685268) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 44531361898505) (lf 3539327) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953526425) (lf 864777994168942620) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 104464342736958) (lf 2023641) (lf 2023641)) (node (lf 1693418338862825560) (lf 114361827065936) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715631349909) (lf 107214866432044) (lf 101715631349909) (lf 101715631349909)) (node (lf 175926222979120) (lf 1144037459110920220) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305037) (lf 846754804398145544) (lf 15101305037) (lf 15101305037)) (node (lf 17249067201) (lf 140748628820006) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1597579) (lf 3309873) (lf 1597579) (lf 1597579)) (node (lf 1892519) (lf 109955994845200) (lf 1892519) (lf 1892519)) (node (lf 7181279307) (lf 1144016568389681196) (lf 7181279307) (lf 7181279307)) (node (lf 16040911047) (lf 6789140486433576091660) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 16040583335) (lf 6862900447727854010392) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395921) (lf 9298077853035035983936) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040960209) (lf 9002893894868871446548) (lf 16040960209) (lf 16040960209))) (node (node (lf 12013756563) (lf 138551552344080) (lf 12013756563) (lf 12013756563)) (node (lf 105015911276715) (lf 360476) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385241) (lf 950352991003951142) (lf 5973385241) (lf 5973385241)) (node (lf 16980598971) (lf 1071984265401319528) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080595987) (lf 14228414548) (lf 2080595987) (lf 2080595987)) (node (lf 1614019) (lf 105563719991326) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 738665108900970504) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3350935) (lf 936852087995236394) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3326271) (lf 10000343173) (lf 10000343173)) (node (lf 31338833158153) (lf 1134999473395925008) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947140) (lf 109963645616186) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 140746883989516) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 24740957921293) (lf 3244397) (lf 24740957921293) (lf 24740957921293)) (node (lf 1369129474381381648) (lf 1134990677302935576) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1745107) (lf 9371954912317672259668) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 91270202916902) (lf 16577896691) (lf 16577896691))) (node (node (lf 116558232961156) (lf 1335324) (lf 116558232961156) (lf 116558232961156)) (node (lf 16913006781) (lf 16912449564) (lf 16913006781) (lf 16913006781)) (node (lf 761883) (lf 1071972721200316458) (lf 761883) (lf 761883)) (node (lf 139105067180221) (lf 8707628904894762926116) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960965571011592206) (lf 918841538850160698) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377182341) (lf 9371846796239801221150) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 828737101985349640) (lf 942187) (lf 942187)) (node (lf 3326223) (lf 107764756545584) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160329) (lf 16912449552) (lf 128105521160329) (lf 128105521160329)) (node (lf 8707854109071898132676) (lf 123158724870216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1153055654421626892) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1171471) (lf 3506553) (lf 1171471) (lf 1171471)) (node (lf 12416508055) (lf 7822284261949826400280) (lf 12416508055) (lf 12416508055)) (node (lf 9003002017000365523092) (lf 122608164110348) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 138554908754148) (lf 104464342564912) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1237127) (lf 900827138461597726) (lf 1237127) (lf 1237127)) (node (lf 140200686117023) (lf 1144019866924613660) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056395) (lf 17181409375) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 8707691955289546227748) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 105563922088088) (lf 927851487487967304) (lf 105563922088088) (lf 105563922088088)) (node (lf 13893165191) (lf 138549740404776) (lf 13893165191) (lf 13893165191)) (node (lf 1597603) (lf 140750105935880) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 1099008059235991600) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 140753327587436) (lf 155659)) (node (lf 92370051022980) (lf 837753097467133968) (lf 92370051022980) (lf 92370051022980)) (node (lf 128107668906181) (lf 13690830892) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547845) (lf 765699906978791436) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 59926403964941) (lf 837753097467166744) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125297806) (lf 7822284280641524072506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718443) (lf 103364025516052) (lf 17114718443) (lf 17114718443))) (node (node (lf 44533509398541) (lf 107212987154448) (lf 44533509398541) (lf 44533509398541)) (node (lf 1531963) (lf 954849988058529820) (lf 1531963) (lf 1531963)) (node (lf 1728663) (lf 134154579869812) (lf 1728663) (lf 1728663)) (node (lf 1693417238545760312) (lf 17181409440) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 119307817394313) (lf 12483584058) (lf 119307817394313) (lf 119307817394313)) (node (lf 141300197744801) (lf 9297915704756752678942) (lf 141300197744801) (lf 141300197744801)) (node (lf 16980353229) (lf 1153002877594271752) (lf 16980353229) (lf 16980353229)) (node (lf 141304224555201) (lf 8560226090190170095654) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 138546786828304) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1144024264971190316) (lf 15772262603) (lf 15772262603)) (node (lf 9076870068535266164902) (lf 1153011673955860492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 130854635782310) (lf 8264852997332330070040) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085573325) (lf 9371873836529263165504) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248919785) (lf 747687708834709540) (lf 17248919785) (lf 17248919785))) (node (node (lf 46731190509587) (lf 10200834072) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001260109995) (lf 113254932512796) (lf 138001260109995) (lf 138001260109995)) (node (lf 729161) (lf 140752454991910) (lf 729161) (lf 729161)) (node (lf 16846315707) (lf 140753327358060) (lf 16846315707) (lf 16846315707))) (node (node (lf 10671579275) (lf 15033720928) (lf 10671579275) (lf 10671579275)) (node (lf 46734412161093) (lf 116558836432926) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345474209) (lf 7674584199774221926408) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178761) (lf 1153025969620500522) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 57728186064937) (lf 109955994976272) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114897932) (lf 123157785346106) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742763) (lf 882808890453426188) (lf 7315742763) (lf 7315742763))) (node (node (lf 80999653353768227677749252) (lf 3211631) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1378164162030886946) (lf 109961363914776) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 1744981) (lf 1004392885984198664) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 140748629737510) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080579607) (lf 109964249595932) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 918836583665713180) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007691) (lf 122607894986800) (lf 1007691) (lf 1007691)) (node (lf 141304224653501) (lf 103365099257892) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88521357615247) (lf 1144021520219095098) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990885) (lf 936823494652854280) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 134153036005424) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 1008908577555300368) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8707854107422429315212) (lf 116561923440716) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429788191944845590572) (lf 103363622862862) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9961593097067841052682) (lf 3391869) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1107989974287270054) (lf 9371846792941266337816) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 680007) (lf 950352989795991572) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 130852622024752) (lf 2023543) (lf 2023543))) (node (node (lf 31337759301641) (lf 1134996726899245086) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819325087) (lf 1135017065582231580) (lf 12819325087) (lf 12819325087)) (node (lf 1810525) (lf 140753059438696) (lf 1810525) (lf 1810525)) (node (lf 141304358985975) (lf 1062952877159186468) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 123158188531864) (lf 927853686511222860) (lf 123158188531864) (lf 123158188531864)) (node (lf 57729259987013) (lf 9371783751342576058408) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852597349) (lf 8707800026287440527368) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 1153051258925187122) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 1153051259730493502) (lf 1204357)) (node (lf 1368103) (lf 1134990677302771728) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 16912449580) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449944167) (lf 882793497290637324) (lf 7449944167) (lf 7449944167))) (node (node (lf 900803497552822404) (lf 3473751) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 927825091356753944) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 9298113878533520130106) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911055) (lf 9002839851673342902292) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429028706310520840) (lf 548880) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 11585104749883086422042) (lf 11274616860) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2023623) (lf 122606552743972) (lf 2023623) (lf 2023623)) (node (lf 8389615723) (lf 1071961175657136190) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969714099905612644488) (lf 13087801408) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197695649) (lf 900806791724892190) (lf 141300197695649) (lf 141300197695649)) (node (lf 778271) (lf 828750301493657608) (lf 778271) (lf 778271)) (node (lf 3187075) (lf 855777391849898026) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3211577) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 864777994168942608) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 1144026463994478636) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 7010528436916257636364) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476885643) (lf 3506535) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605737) (lf 7084306412609045069848) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206735) (lf 9372081002112122585152) (lf 15101206735) (lf 15101206735)) (node (lf 1153052362330144976) (lf 103365100175396) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 83418980732527781374738436) (lf 878307490654584856) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 139646432804892) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564368585) (lf 1004403883382341674) (lf 14564368585) (lf 14564368585)) (node (lf 1711436586065756268) (lf 7010510435711887654948) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 837756402512576650) (lf 16912769148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115943859833552900) (lf 7822257243650597011486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9445746397716005191888) (lf 747672308155727880) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3326217) (lf 1062947375842476080) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 92919941079177) (lf 139646432804880) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886871693) (lf 112163071557696) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846266603) (lf 1098981672567603212) (lf 16846266603) (lf 16846266603))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16308986035) (lf 123155503644696) (lf 16308986035) (lf 16308986035)) (node (lf 102762974726248130400632852) (lf 950373879711924232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852679253) (lf 103365502828586) (lf 7852679253) (lf 7852679253))) (node (node (lf 10268893331) (lf 123156241842204) (lf 10268893331) (lf 10268893331)) (node (lf 12953575611) (lf 1135009369000722460) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 127558314950704) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131228) (lf 1062939679261065252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627843104918) (lf 954868679756480547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912811079) (lf 11274649640) (lf 6912811079) (lf 6912811079)) (node (lf 1990887) (lf 846777894142672904) (lf 1990887) (lf 1990887)) (node (lf 3227925) (lf 1098982770468175920) (lf 3227925) (lf 3227925)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380184383522) (lf 927847081589604368) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 61028331806735) (lf 116562057658446) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726093) (lf 140750105985038) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480967) (lf 3506557) (lf 10671480967) (lf 10671480967)) (node (lf 1107989973884518550) (lf 8265096191712208519192) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 778263) (lf 122606687879206) (lf 778263) (lf 778263)) (node (lf 17114783987) (lf 103366442352696) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988180) (lf 878304193193394216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 17114325151) (lf 1008918473160097820) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 720652915320127496) (lf 6510321693) (lf 6510321693)) (node (lf 9445881521099733975230) (lf 8707718976887310499876) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 417827) (lf 1144026468625399884) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 9298023796645367906344) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 1153055654153191432) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 1153025970560024632) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 1153055658985029712) (lf 1204359)) (node (lf 10847144904496058220550) (lf 2953019408) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443769480) (lf 927843783054671916) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 1098966279404814348) (lf 16040927463) (lf 16040927463))) (node (node (lf 900812294652502148) (lf 3490139) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 12819193999) (lf 1143997876691763224) (lf 12819193999) (lf 12819193999)) (node (lf 44535523123217) (lf 7600959383852160712768) (lf 44535523123217) (lf 44535523123217)) (node (lf 1958095) (lf 1098981673104474132) (lf 1958095) (lf 1958095))) (node (node (lf 1543675923) (lf 107215269134352) (lf 1543675923) (lf 1543675923)) (node (lf 103916399648923) (lf 927833887449874460) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 1004407181514620964) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 140750643003460) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969822190145161560200) (lf 13691543628) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1153027620231119008) (lf 1008893184392396830) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1826975) (lf 1044923083607834632) (lf 1826975) (lf 1826975)) (node (lf 3285391) (lf 140748897255466) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 3506491) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 837761893560287248) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 1144030862041055276) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241481) (lf 103363488645132) (lf 15638241481) (lf 15638241481))) (node (node (lf 15944059559947) (lf 3309929) (lf 15944059559947) (lf 15944059559947)) (node (lf 11215908654132547092496) (lf 900803493190008856) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 8265096221399022469198) (lf 15101206729) (lf 15101206729)) (node (lf 140753462165712) (lf 1062939682751217700) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 117108257235077) (lf 1008913529116033048) (lf 117108257235077) (lf 117108257235077)) (node (lf 138551351550138) (lf 13690830876) (lf 138551351550138) (lf 138551351550138)) (node (lf 14564270233) (lf 950367284923760682) (lf 14564270233) (lf 14564270233)) (node (lf 141304224768245) (lf 6567806592340562624548) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1279072873654468620) (lf 17046986878) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 125908377215173) (lf 7822284265248361283614) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397715736690848) (lf 765686706665242632) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293453) (lf 936849882931986480) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 13690830864) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960629957) (lf 138551351017536) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819))) (node (node (lf 112159649513604) (lf 3408249) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819308723) (lf 7822257240352062128152) (lf 12819308723) (lf 12819308723)) (node (lf 9003002018649834406084) (lf 950352989259120652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936101522781798484) (lf 1098971778305130538) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10671546515) (lf 878294296917508126) (lf 10671546515) (lf 10671546515)) (node (lf 12953575583) (lf 927847081589604380) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 140752455139384) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 846777896021721124) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910169) (lf 1135014321366990912) (lf 106113677910169) (lf 106113677910169)) (node (lf 13893181639) (lf 112161460944936) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 882808890184990728) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 1044949469739221040) (lf 3424537) (lf 3424537)))) (node (node (node (lf 79791760605864921497911300) (lf 3457359) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 1135019264605519888) (lf 12550758539) (lf 12550758539)) (node (lf 100949364644900102929465358) (lf 123159530176596) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413930598604) (lf 765699907515662356) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9346855575561) (lf 3408255) (lf 9346855575561) (lf 9346855575561)) (node (lf 4362543129) (lf 9371954879332323426328) (lf 4362543129) (lf 4362543129)) (node (lf 103367511432038938879508502) (lf 14966587440) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 1062950677867495480) (lf 2023655) (lf 2023655))) (node (node (lf 88520954929301) (lf 360483) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047669808) (lf 1135020364117164060) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 7674476113383164837896) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 828753594659766310) (lf 17249067261) (lf 17249067261))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 99135754527523827993837576) (lf 8265060171711282511912) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 6778560549) (lf 7674485122781442850828) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 140750240579646) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 140751448539216) (lf 155653)) (node (lf 88255274378863047984037892) (lf 756688302966505488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 12482723884) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 1153002877862707212) (lf 16443613413) (lf 16443613413))) (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416811) (lf 756688302966538264) (lf 59926672416811) (lf 59926672416811)) (node (lf 131405532717199) (lf 139654889193596) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648378493627318350) (lf 140748226986004) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 44533509398543) (lf 139651063988259) (lf 44533509398543) (lf 44533509398543)) (node (lf 12416524441) (lf 900806791724777500) (lf 12416524441) (lf 12416524441)) (node (lf 1777815) (lf 122609506451536) (lf 1777815) (lf 1777815)) (node (lf 1693418338862825528) (lf 127555966599272) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 101715094446217) (lf 109964249595948) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 1144052852273938460) (lf 106115691421881) (lf 106115691421881)) (node (lf 16980386013) (lf 7674485120582419595272) (lf 16980386013) (lf 16980386013)) (node (lf 141304358772929) (lf 7674674288259443916838) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 15503515783) (lf 112155286536208) (lf 15503515783) (lf 15503515783)) (node (lf 5167996939) (lf 918844280247222316) (lf 5167996939) (lf 5167996939)) (node (lf 16040911015) (lf 846766899294666764) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 7379409281792660979736) (lf 16040386703) (lf 16040386703)) (node (lf 53331750363153) (lf 9371864829330008408128) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248936169) (lf 9002947938064399990804) (lf 17248936169) (lf 17248936169))) (node (node (lf 7748434236364146507923) (lf 139651063988240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 102258474057756) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510288969) (lf 122606686961702) (lf 6510288969) (lf 6510288969)) (node (lf 17114816755) (lf 140753058922600) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595979) (lf 14227767363) (lf 2080595979) (lf 2080595979)) (node (lf 1630403) (lf 109961766567966) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 6789140484234552836104) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3482023) (lf 1062952877561839658) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999397) (lf 360464) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344237589254090412032012) (lf 112162668904506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1925227) (lf 846777894411108364) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3309933) (lf 42333143965709) (lf 42333143965709)) (node (lf 11215908654132547092496) (lf 1143997876691894296) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728707) (lf 9372081013107238862932) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 828753601639153702) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558434312324) (lf 1597468) (lf 116558434312324) (lf 116558434312324)) (node (lf 1564735) (lf 17046683676) (lf 1564735) (lf 1564735)) (node (lf 680011) (lf 1098994318964588586) (lf 680011) (lf 680011)) (node (lf 141304224719085) (lf 1153014974101405732) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10551960982613777399830) (lf 954870335869190202) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172896167502018) (lf 9371864810638310735902) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106994141370981130044981282) (lf 103363220209672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 114361826410544) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 17046683664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8117504253868195217548) (lf 138551887888456) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 765699907113009166) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 3187075) (lf 43432789811215) (lf 43432789811215)) (node (lf 16577405095) (lf 9298023787849274884120) (lf 16577405095) (lf 16577405095)) (node (lf 729159) (lf 140746884276236) (lf 729159) (lf 729159)) (node (lf 138554908754132) (lf 107762877497392) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 1253401) (lf 918841536971112478) (lf 1253401) (lf 1253401)) (node (lf 1564859) (lf 918844280247222300) (lf 1564859) (lf 1564859)) (node (lf 1663131) (lf 17181696188) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 1153022670682914852) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123156108132504) (lf 954873085252239432) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503777927) (lf 139649252048936) (lf 15503777927) (lf 15503777927)) (node (lf 8929278100447367282850) (lf 7674701293364533772296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 140753326932016) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 140753461805166) (lf 77978150488493595035746308)) (node (lf 125355601207458) (lf 918817891967762448) (lf 125355601207458) (lf 125355601207458)) (node (lf 128106595131529) (lf 13825065004) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 87970325856268) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055082509) (lf 864774695634042904) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125265038) (lf 7822320309438543102010) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943823) (lf 855765297221992468) (lf 16040943823) (lf 16040943823))) (node (node (lf 44533509398537) (lf 107213658325008) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 1008893184392282140) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 134155385176180) (lf 1827015) (lf 1827015)) (node (lf 2056315) (lf 882809991307231294) (lf 2056315) (lf 2056315))) (node (node (lf 119309428072601) (lf 12482797626) (lf 119309428072601) (lf 119309428072601)) (node (lf 106115557171361) (lf 10603560990) (lf 106115557171361) (lf 106115557171361)) (node (lf 794719) (lf 738678308946083848) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 801734195516145706) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 872488965) (lf 3277107) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 139646432673808) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 927853678659469356) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 765688905688498188) (lf 1908841) (lf 1908841))) (node (node (lf 10403045515) (lf 3260771) (lf 10403045515) (lf 10403045515)) (node (lf 130853293572238) (lf 9297870665461944008728) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027448525) (lf 8265096213702441074752) (lf 14027448525) (lf 14027448525)) (node (lf 15906709713) (lf 765702107344224292) (lf 15906709713) (lf 15906709713))) (node (node (lf 15944596496389) (lf 10201096216) (lf 15944596496389) (lf 15944596496389)) (node (lf 7010609527555859234970) (lf 116553870049308) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 5973286937) (lf 116009885630506) (lf 5973286937) (lf 5973286937)) (node (lf 16846250171) (lf 140753864228980) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550660251) (lf 15033172035) (lf 12550660251) (lf 12550660251)) (node (lf 55531042086981) (lf 123155906297886) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709622460577) (lf 8560027915313891016712) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211529) (lf 8707746001783609655338) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128457) (lf 112155286667280) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082829) (lf 138550948364346) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449960491) (lf 936852085981970444) (lf 7449960491) (lf 7449960491))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1378164161560985618) (lf 112160387203096) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 64327135043605) (lf 1004393985495842824) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 93469226172458) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1677910023) (lf 112163272884252) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705567) (lf 927843783054671900) (lf 69823216705567) (lf 69823216705567)) (node (lf 614427) (lf 14966816816) (lf 614427) (lf 614427)) (node (lf 139104664527037) (lf 855774093315014692) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 88521357582479) (lf 900827140743299136) (lf 88521357582479) (lf 88521357582479)) (node (lf 8412670172895966150788) (lf 9298113863140357341214) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876163) (lf 1044909887320358920) (lf 1876163) (lf 1876163)) (node (lf 3490065) (lf 17181409328) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 1135009369000722448) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707854109071898083468) (lf 123158993305676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13429720636300764741676) (lf 936826793187737614) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 1107989974287270038) (lf 9298077831044803428376) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 974931) (lf 140751649538068) (lf 974931) (lf 974931)) (node (lf 974963) (lf 134151156957232) (lf 974963) (lf 974963))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 31337759285257) (lf 31337759285257)) (node (lf 140200551866527) (lf 1144024264971190300) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 140753327874156) (lf 6510321749) (lf 6510321749)) (node (lf 141304358985967) (lf 1098981674178215972) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 303139) (lf 954875284275494988) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 7379562412976084877352) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 8781587002582412951560) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 936852088934760504) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 9002947964452679057476) (lf 1335429)) (node (lf 1324080283297005574) (lf 1143997876691730448) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 7969930299079227113608) (lf 17046683692) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047274535) (lf 936836692819181580) (lf 7047274535) (lf 7047274535))) (node (node (lf 900812293645844612) (lf 3490135) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819194023) (lf 954846689523630104) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412365) (lf 9371900854828492554298) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 1153022669609173012) (lf 1958119) (lf 1958119))) (node (node (lf 10035389090457605750796) (lf 1597456) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 105016045559987) (lf 864783491727163420) (lf 105016045559987) (lf 105016045559987)) (node (lf 1630359) (lf 1004403882979688484) (lf 1630359) (lf 1630359)) (node (lf 8389615675) (lf 1098982773421408318) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576596) (lf 13422362659) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 869299194305118368) (lf 918821190502809630) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843423) (lf 103364831543304) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 882798990016774186) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3277113) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128487) (lf 918821190502694928) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 1008919572671741996) (lf 1679437) (lf 1679437)) (node (lf 15638257865) (lf 8707628891700623392780) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3178857) (lf 13624500363) (lf 13624500363)) (node (lf 26941055115281) (lf 7822176175558769311768) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556937) (lf 9371873840927309676616) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753462198504) (lf 855774099891798052) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10182981044251920580612) (lf 900827138058944536) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 12482723868) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 116011094589482) (lf 14564368537) (lf 14564368537)) (node (lf 1711436586065756252) (lf 7674593222366639472676) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279038238836817932) (lf 16912449603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747322053) (lf 9371783745845017919518) (lf 117111747322053) (lf 117111747322053)) (node (lf 8302034753247350751392) (lf 6789149491433807593480) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3178765) (lf 140749434142768) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447402149) (lf 12482723856) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 113262583201856) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726091) (lf 140750105968652) (lf 15906726091) (lf 15906726091))) (node (node (lf 81000834017453136398098436) (lf 3309941) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16308920467) (lf 138548666662936) (lf 16308920467) (lf 16308920467)) (node (lf 119311307415701) (lf 1004417075240370184) (lf 119311307415701) (lf 119311307415701)) (node (lf 8389566565) (lf 882798996190953514) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671562903) (lf 123158389325852) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 1144016568389681180) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 17181597744) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345131196) (lf 140748494602276) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104910) (lf 954868679756505152) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4899528711) (lf 102265856147496) (lf 4899528711) (lf 4899528711)) (node (lf 1892547) (lf 7674674271766769500168) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 140750239547440) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40134926016521) (lf 3359055) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736873683535806474) (lf 1135012667535654928) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028197556295) (lf 123159127523406) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484325) (lf 9002947934765865107470) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706439) (lf 3539325) (lf 13892706439) (lf 13892706439)) (node (lf 1515577) (lf 9298113859841822457880) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 116009886548010) (lf 974919) (lf 974919)) (node (lf 2023667) (lf 855785095008075832) (lf 2023667) (lf 2023667))) (node (node (lf 84628054252196339615170568) (lf 918841537642201128) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 17114325151) (lf 1135019264605519900) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 6051162634893771505672) (lf 6241820749) (lf 6241820749)) (node (lf 9445881521099197104318) (lf 1153025969217847332) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1351843) (lf 1008922877850550356) (lf 1351843) (lf 1351843)) (node (lf 57729796874249) (lf 9371810772940340330536) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693605) (lf 720654015100207116) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 1153051259327840312) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 9003074085033454960744) (lf 1597575)) (node (lf 1384615) (lf 229392) (lf 1384615) (lf 1384615)) (node (lf 8560262142083443753096) (lf 954865381221548076) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 140748226920460) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 16040583339) (lf 6198817661073102192664) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412305) (lf 9298059838636526469184) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718415) (lf 140750106034196) (lf 17114718415) (lf 17114718415))) (node (node (lf 3422724115) (lf 109964249595920) (lf 3422724115) (lf 3422724115)) (node (lf 138001394393267) (lf 1008898681950502940) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288981) (lf 1044957720103157796) (lf 6510288981) (lf 6510288981)) (node (lf 17114833147) (lf 1098992669026058320) (lf 17114833147) (lf 17114833147))) (node (node (lf 1269787) (lf 13691805772) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1134993975837818910) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 1062937482117349384) (lf 1843297) (lf 1843297)) (node (lf 3293443) (lf 8707664936990316838954) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3162431) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061861) (lf 864783491727163408) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535388872717) (lf 1144037459110920236) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638241449) (lf 855760899175481356) (lf 15638241449) (lf 15638241449))) (node (node (lf 42332338626571) (lf 3342697) (lf 42332338626571) (lf 42332338626571)) (node (lf 1369129474381414440) (lf 918817891967926296) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1008921229322191048) (lf 9298113889528636407886) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140753327947984) (lf 1098968479770247204) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 83572884127876) (lf 1135014318682636312) (lf 83572884127876) (lf 83572884127876)) (node (lf 138551351550138) (lf 13825064988) (lf 138551351550138) (lf 138551351550138)) (node (lf 1008925627771322520) (lf 950373881993625642) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141304224768189) (lf 6789167521225479897124) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1279072873654419468) (lf 17047249022) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 117111478853765) (lf 9298023791147809767454) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 6789167505832317108232) (lf 843877) (lf 843877)) (node (lf 3326221) (lf 1044936275599491120) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 13825064976) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793800333) (lf 139650862661696) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943787) (lf 1153029266142167052) (lf 16040943787) (lf 16040943787))) (node (node (lf 13691363466) (lf 3424633) (lf 13691363466) (lf 13691363466)) (node (lf 12416606375) (lf 8264979098121896673304) (lf 12416606375) (lf 12416606375)) (node (lf 8117540287063797563540) (lf 950360685840629772) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 140748898172970) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237139) (lf 10940039198) (lf 1237139) (lf 1237139)) (node (lf 17114341567) (lf 954868679756480540) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 129757338894444) (lf 2056415) (lf 2056415)) (node (lf 9445872510601273245884) (lf 7010591500505180471332) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863954585) (lf 1144019869408149568) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503794375) (lf 113260972589096) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 936852085713534984) (lf 1925283) (lf 1925283)) (node (lf 3473689) (lf 1098992666072973360) (lf 3473689) (lf 3473689)))) (node (node (node (lf 79791760605869319544422404) (lf 3539279) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772115115) (lf 1144026463994478608) (lf 15772115115) (lf 15772115115)) (node (lf 100949364644900102929432590) (lf 138552693194836) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 87970862727188) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3441023) (lf 26939175854093) (lf 26939175854093)) (node (lf 3825541145) (lf 9372080980121890029592) (lf 3825541145) (lf 3825541145)) (node (lf 1777875) (lf 12617777235) (lf 1777875) (lf 1777875)) (node (lf 7986913337) (lf 140749837697080) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094462613) (lf 1335340) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926223028280) (lf 1144027563506122780) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 8707493781512778776584) (lf 6241755165) (lf 6241755165)) (node (lf 141304359002337) (lf 855775192826642470) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 9298077839840896450600) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 9002650696090946486284) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 936856487249707076) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 140753059151976) (lf 90119)) (node (lf 10773348921001831055364) (lf 83565836697616) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035269) (lf 12885426220) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 738678309214519308) (lf 15906676933) (lf 15906676933))) (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 24741897609229) (lf 83565836730392) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092566125297862) (lf 7379562422871689527354) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1648386740300103758) (lf 6789167512429386874900) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 26939175837705) (lf 107212584452112) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115288604825) (lf 918821190502694940) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728711) (lf 129756533358700) (lf 1728711) (lf 1728711)) (node (lf 1693418338862694456) (lf 129754989854828) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007061) (lf 112161125400620) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115691421857) (lf 92369580261406) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832804045) (lf 666607514862911496) (lf 14832804045) (lf 14832804045)) (node (lf 17249050849) (lf 8560118003799113007142) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1597587) (lf 3162419) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 113254932381712) (lf 1384489) (lf 1384489)) (node (lf 5302214667) (lf 927851479636181036) (lf 5302214667) (lf 5302214667)) (node (lf 16577781927) (lf 7010501415318493364236) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 3514795) (lf 10403029131) (lf 10403029131)) (node (lf 16040583311) (lf 7526983234382605828120) (lf 16040583311) (lf 16040583311)) (node (lf 12396576851988690042896) (lf 7822347334334842257472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16040927441) (lf 1153049057888632852) (lf 16040927441) (lf 16040927441))) (node (node (lf 1220629) (lf 107212584484888) (lf 1220629) (lf 1220629)) (node (lf 138001528610987) (lf 109955994976284) (lf 138001528610987) (lf 138001528610987)) (node (lf 794713) (lf 1004403883113906214) (lf 794713) (lf 794713)) (node (lf 17114816747) (lf 1071986464424575084) (lf 17114816747) (lf 17114816747))) (node (node (lf 3959676955) (lf 14228676692) (lf 3959676955) (lf 3959676955)) (node (lf 1663171) (lf 112160789856286) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 846766899026231304) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 140750106214442) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 102258474057744) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947084) (lf 113262180548666) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 8707691942095406694412) (lf 7449976939) (lf 7449976939))) (node (node (lf 42334217707533) (lf 3342701) (lf 42334217707533) (lf 42334217707533)) (node (lf 1466419) (lf 102264782405656) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 9372081019704308629600) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 103365234393126) (lf 16443662515) (lf 16443662515))) (node (node (lf 1237015) (lf 107214866432028) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 864793387331960860) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007699) (lf 140751649718314) (lf 1007699) (lf 1007699)) (node (lf 141304224719037) (lf 801730896981262372) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10551960982613777399822) (lf 1008913531397734458) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7822338331541218279556) (lf 7822347315643144585246) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892581) (lf 855758700152225800) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 127555966140464) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468516) (lf 864793387331960848) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8707800064226900869260) (lf 139651399532616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792478765) (lf 103364831592462) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 43432789794823) (lf 3219847) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577355943) (lf 7822320290746845429784) (lf 16577355943) (lf 16577355943)) (node (lf 974937) (lf 140752454778892) (lf 974937) (lf 974937)) (node (lf 134706416615636) (lf 127554087092272) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 13745439023113) (lf 954870333990141982) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819325087) (lf 927851479636181020) (lf 12819325087) (lf 12819325087)) (node (lf 2056347) (lf 1062972120357503038) (lf 2056347) (lf 2056347)) (node (lf 14093884494345342271550) (lf 936852087592583204) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1008911880453079192) (lf 1135017070347386952) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8486430125394151096454) (lf 7527109343968265453608) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7674728314962298044424) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 140753863868464) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 140753864458356) (lf 1106053)) (node (lf 1026913085091496068) (lf 954846689523597328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035209) (lf 14227767340) (lf 128107132035209) (lf 128107132035209)) (node (lf 15369543845) (lf 103364831576076) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 900803493189877784) (lf 59926672416805) (lf 59926672416805)) (node (lf 8781650092016033906830) (lf 7822347331036307374138) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958123) (lf 140747420860436) (lf 1958123) (lf 1958123))) (node (node (lf 10035244958226898321416) (lf 286736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11585104751532957909018) (lf 1134993975837704220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023647) (lf 17181696160) (lf 2023647) (lf 2023647)) (node (lf 8523849851) (lf 1044939577892864062) (lf 8523849851) (lf 8523849851))) (node (node (lf 119309428007049) (lf 13087752250) (lf 119309428007049) (lf 119309428007049)) (node (lf 141300197728441) (lf 837756396002181150) (lf 141300197728441) (lf 141300197728441)) (node (lf 778319) (lf 765699906710355976) (lf 778319) (lf 778319)) (node (lf 1157564759124213952) (lf 828755793683021866) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 86864371630096) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 1008918473160097836) (lf 15772278987) (lf 15772278987)) (node (lf 7047274537) (lf 6789167508031340363788) (lf 7047274537) (lf 7047274537))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 130854635782286) (lf 9371657641756916432920) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085573321) (lf 9298113881832055013440) (lf 123709085573321) (lf 123709085573321)) (node (lf 17248919761) (lf 90170691289124) (lf 17248919761) (lf 17248919761))) (node (node (lf 46731190542357) (lf 13087473688) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227824150620029098) (lf 123151745122332) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 729113) (lf 950357389318963242) (lf 729113) (lf 729113)) (node (lf 2072701) (lf 747687701318516772) (lf 2072701) (lf 2072701))) (node (node (lf 12550627475) (lf 15033983072) (lf 12550627475) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 138549069316126) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 141302345441441) (lf 8707601867903835865096) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227913) (lf 9003056036550084984874) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 113254932512784) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871749) (lf 139650460008506) (lf 130305886871749) (lf 130305886871749)) (node (lf 7181262891) (lf 1044938477039058956) (lf 7181262891) (lf 7181262891))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11289920815357025861650) (lf 113259898847256) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 102762974726248130400632900) (lf 950352988990685192) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 801734202898137130) (lf 2007157) (lf 2007157))) (node (node (lf 2080563219) (lf 116559171977244) (lf 2080563219) (lf 2080563219)) (node (lf 1432179870104240158) (lf 954865381221548060) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1007643) (lf 116011227922480) (lf 1007643) (lf 1007643)) (node (lf 139104664395965) (lf 936838887815643172) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014166282383) (lf 918839888039215168) (lf 105014166282383) (lf 105014166282383)) (node (lf 1630279) (lf 9371900839435329765406) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 140746615554056) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 882809985133166640) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 900825483422728208) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 138552156323916) (lf 1695823) (lf 1695823)) (node (lf 13429788191944442740780) (lf 140747018207246) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 1107986675349635222) (lf 7822347312344609701912) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 679959) (lf 116009483894820) (lf 679959) (lf 679959)) (node (lf 1040503) (lf 17181179952) (lf 1040503) (lf 1040503))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564831) (lf 927853678659469340) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 140753462091886) (lf 6510321741) (lf 6510321741)) (node (lf 140204578824383) (lf 140750106165284) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 319523) (lf 1008918479804039244) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 7527136365566029725736) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 9002947931467330224136) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 1044938479991849016) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1153035866970128452) (lf 1597573)) (node (lf 1324114368224616482) (lf 86863432089616) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8560226109437932765320) (lf 900822184887795756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 1044923083876270092) (lf 7449927719) (lf 7449927719))) (node (node (lf 7379454317793297612932) (lf 3359067) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11476983951) (lf 1008889885857382424) (lf 11476983951) (lf 11476983951)) (node (lf 44535523155985) (lf 9298167921729048674362) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718415) (lf 936852086518841364) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750792) (lf 107214866432016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 105016045559979) (lf 900812289282998300) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023575) (lf 122608164306980) (lf 2023575) (lf 2023575)) (node (lf 8523833459) (lf 140750240350270) (lf 8523833459) (lf 8523833459))) (node (node (lf 7969822186296669536392) (lf 13423370312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1153027620231151800) (lf 927828389891768350) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1827023) (lf 882793497022201864) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 1062942977795948586) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483134469) (lf 3359035) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174537) (lf 1134993975837704208) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162635) (lf 1144027563506122796) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257833) (lf 1153014972490792972) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3211625) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416605713) (lf 10200907800) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027432137) (lf 8265096218100487585864) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 882795697656070180) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10182981046450943836164) (lf 918841536568459288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 139101174472891) (lf 12885426204) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101272265) (lf 122608164356138) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065690716) (lf 8560036937906308562980) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10478164980977407000588) (lf 16913031292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 125907840344261) (lf 7379562407478526738462) (lf 125907840344261) (lf 125907840344261)) (node (lf 9445746397716005191840) (lf 7674593206973476683784) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195149) (lf 103366441500720) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335497) (lf 12885426192) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724033677) (lf 116561118134336) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726059) (lf 8707718963693170966540) (lf 15906726059) (lf 15906726059))) (node (node (lf 9463480452) (lf 3252619) (lf 9463480452) (lf 9463480452)) (node (lf 133603213598867) (lf 139648178307096) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510330671253) (lf 140752454746120) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 1044928582776586282) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893319) (lf 138551552344092) (lf 10268893319) (lf 10268893319)) (node (lf 140200686117051) (lf 900825483422728220) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 17181696048) (lf 1810635) (lf 1810635)) (node (lf 9445872513900345000124) (lf 8707664933691781955620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843072142) (lf 954870336271843392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6912860231) (lf 105564391079976) (lf 6912860231) (lf 6912860231)) (node (lf 1892515) (lf 8560117987306438590472) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 1062957271447273520) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40134926082057) (lf 3408207) (lf 40134926082057) (lf 40134926082057)) (node (lf 90068884532266470469812234) (lf 1144019866924613648) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 138552290541646) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 1153055654555844622) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892837519) (lf 3359103) (lf 13892837519) (lf 13892837519)) (node (lf 35737953443865) (lf 9371900836136794882072) (lf 35737953443865) (lf 35737953443865)) (node (lf 581655) (lf 122606956314666) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 936849888300892216) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560988168) (lf 1008913530189774888) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 1144026463994478620) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 630578717843881992) (lf 8389369941) (lf 8389369941)) (node (lf 9445881518900173848766) (lf 8560226089090658467876) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877828) (lf 7822320299542938452008) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852564549) (lf 639588116121894924) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 936853188714823742) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 102258473926672) (lf 15503532199) (lf 15503532199)) (node (lf 1663051) (lf 1008908577555300396) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 6272631652368769122316) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885787659) (lf 3375457) (lf 2885787659) (lf 2885787659)) (node (lf 16040419471) (lf 711652306961285144) (lf 16040419471) (lf 16040419471)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 1153025968144105492) (lf 16040960233) (lf 16040960233))) (node (node (lf 10403094675) (lf 112163272884240) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 1134999473395925020) (lf 103916399583387) (lf 103916399583387)) (node (lf 5973385289) (lf 140751649669156) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 140751448309840) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080612379) (lf 13826023502) (lf 2080612379) (lf 2080612379)) (node (lf 581699) (lf 1144001175226777630) (lf 581699) (lf 581699)) (node (lf 12986944728738600517712) (lf 140748226887688) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3318163) (lf 8707691958588081111082) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3211583) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 918826688060915728) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 1144052852273938476) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108474212521) (lf 936825693676109836) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 42333143932939) (lf 3178861) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369121227708629008) (lf 954846689523761176) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 696403) (lf 9371900865823608832078) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 140748495519780) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138551351550138) (lf 14227767324) (lf 138551351550138) (lf 138551351550138)) (node (lf 761931) (lf 1044951123436044330) (lf 761931) (lf 761931)) (node (lf 139105067245805) (lf 846770199440212004) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 125908377247941) (lf 9371810767442782191646) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 7674611221371986198536) (lf 876645) (lf 876645)) (node (lf 3162383) (lf 1062950674377408560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617434119) (lf 3342661) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160357) (lf 14227767312) (lf 128105521160357) (lf 128105521160357)) (node (lf 130305886822541) (lf 113263120072776) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 1153035863212032012) (lf 16846250155) (lf 16846250155))) (node (node (lf 112159649513604) (lf 3449251) (lf 112159649513604) (lf 112159649513604)) (node (lf 16577405107) (lf 9297996766251510611992) (lf 16577405107) (lf 16577405107)) (node (lf 9003002018649834406036) (lf 1004403881369075724) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 101165807632432) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 1008911876090232860) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 17181409363) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 7674674287159932289060) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 13490512007) (lf 116559507521576) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 1044938476770623496) (lf 1990851) (lf 1990851)) (node (lf 3490073) (lf 140751447654448) (lf 3490073) (lf 3490073)))) (node (node (node (lf 79791760605869320014209030) (lf 3293521) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1053944578863022218) (lf 1135030259721961488) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912858300559) (lf 139652204838996) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438324303) (lf 882793497827508244) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898509) (lf 3473791) (lf 44531361898509) (lf 44531361898509)) (node (lf 1405158271937216536) (lf 86864371630108) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827033) (lf 12617777247) (lf 1827033) (lf 1827033)) (node (lf 7986815033) (lf 104466222415934) (lf 7986815033) (lf 7986815033))) (node (node (lf 88520954929289) (lf 548908) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028272) (lf 1135023662652096540) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369885) (lf 1152998479547695112) (lf 8389369885) (lf 8389369885)) (node (lf 141304359002305) (lf 936839987327270950) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 24741763391493) (lf 1144052856904466556) (lf 24741763391493) (lf 24741763391493)) (node (lf 99135754527527676485861384) (lf 9298086847040151207976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 1152999579327774732) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 1044942878306795588) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p33505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c8708c0684230cec865825503ea0a84151908f009641ec108482991ae22e23cac1b1035e00a219dcddd0fa60cec3ca8793180d1e5619d898706ee36fc0f890cb21560c2c19c4793871e37c219dc9871b6e36fc0f890cb044e09ac30190df0676374410b88090f2a205441489871b7e07c43e981f52046362408e82cd0b8609d404f90bc8677432c1138dd51b6e0cec6f28dcb06f2261c6df81f121be085c40387930fa6436a19dd0cb04d6180c3e9833b21c943a60f8880710260864873c00704e943961ac8c068677261c6df87d303ea0ddc6ee8df1062a084419d804b00a61d2c6bd8de71bd617cc46347b791ce1eda86fcdb70c2e37b42e090cb1baa261c6df81f10fa6089c6e590e5009635ec847809f054e09d46f2881306f2437a872d0cb04d6438e30190baa1c336641c88df08f231e4400650df8f26436a86ec1ef0c2e085a86dc81d057942e607e82ba930f07d485c86030422012c847829b130e3792847cd7b0fa6372c6c280fd1489261e86590b904aa36dc4c38dd50fa6089c6e58379211d42e64c390cb21230874135508f857a42bc86c507f900e239440e82ba930f423c32e907f0616432c12f8de90fa607d413f80110152261a847d0cb04be41fc18581f50d6e182432b8211002209fa83fd08f1ba21f4c83f8c04a11f423c86582511b6e07bc0fa82cb21461afc6c48def009e1834108508fa196089c1288db704be37a430a88290f2a202484a47d3a196089c6e581f50fa6172430186090c1a37a46f58def05220a146bd8dbf015209fc18590b91ba207cc35f908f1baa09446db86152121423e84787d38fa6377286cc1ef042e085430b805b1bda0a7c6c247d383ea1f4c01582108fa7372c0fa87d31bd60a4485ed0bd1af5435e32f85688fa71f4c6bd90d5809642ee0fa8210a15b1d443a19024a1431aac6f8509fa15e0b0a1e6c3a308be0f323e9d0231b12432c1138dcb03ea0a0c6df86570fa637bc3a68211217642b413f8dd1061607cc08e90a101fa361414f82971bda36dc30b909ea143408c6c4811d03e6432c1138dcb06860ddc16190a11039408e0fa90228fa7372c1418dbf03ea195c86a821088b71f4c46b87b8889f116c2278568a1ab372c1418dbf03ea004402990ad04fe379c6e8830b073a17dc26681f30d7e047416788270f261f4442a813701920eca865c1f5041a432c6e586091bd60a441058d7aa1a71f443f0c8e5104d1ea60bb87a90fc143462b1846891ab1b6c09b879f11a91d7641588d7102d1d563aa85590eb9433e1d183cc90b70e741d986db10b6234e46688d2a19b43144604799813e09d440b879910560b32865d0871bce43043048deb041635ec23390c98882302a105c1f50096082a463c64b03e2231a863c7b7218b239c40f50c38c1a43060fa820c918f027c22088c6a0fb07d483e48c78cda22fc3c9881304e91e8e3d188c6a17f23944034a4d917e19b2405c7991015261e0fa82110c1e379c3048deb1b9635ec2338441130e2932458c5c50f4622c285ec04b042142ee6e581f5002202a41088d7b0c120a446f550b9850a42de83f8dbea16b192c13950b38ca619542b450b1857a42be40388e5103908962f28029044a179401486fb02c60bc2856c04b1af600446e581f5052237746f590978632425a855c2271b9607d4128825f1b6e37a430a821710121e5440a90a91af6012c10886091bd6192c1428272a153027c1418270a14f2024852c8e71029428e08e82c88f371e6c41650a18f26209c164509f859220a43ca8809042d427684987b4a1370e8c029860f079142661d180530c1e0f2a84bc65704fd42560f782168fab04d43cfc79f0fa9424e4728812a123085c165880911ce20a2847c6030c1a37a43808dee88db1414178446788da155c23347bb913a1eea846c7b910b3235c42c508b8d8e0b62844c1f50415421e0fa80530c1e083a842c8c32107235c3ff50818cc202d413f507f8632377283ec60d0d8e0b640098210930f18b44c382110c120a7c35b507b8c121ada83cc66d1026239445f4a4d9af6361407e8a4ca0ef160429885b4a0eb07c402d8218a0e723e43f750718c0e1d4a837c6c70dcd107602c841ca0db1bbc38487a78702237446f884a8f4b16542d785ad0ee2158c243417591c2238c3d287a710d21f7c1fe84f702e941ae4688868a0d3165426185310a3136b611a82291b59419e2ca84ab08521222205c5972091100620584010a311cb6396872b0bc9419681881d920c706ac014441d8c2a086a20bc41d0a02105a32dc3a309b2182c1e646598cb619642b450618a76065a82fc53b03314176450905b91da221282cc57909a2415e0db9055910e237c3f350538fca414647688a0a09f1084222504d8862123a279c4f909e61d8a825c59707b610a42548488a0930f6c246504787b616542578488a08b165425a85830b65410e2148462a083166437c87290ef20a7c199503f9b66370c11c8dcca07b05dc81dc7ef11f21f5a81cc593034e1c6c0e390378ec61fdc4538900a06b0684187419b8cc215a20c8c19b0a0a0642197c31f016609fa196c32f0ace0cb2819c6130c9a1a12818c15b03520762817c1ad03a540b60478418a057163428e856d0b4540a62b784a30889409e2b7858d0946167e294859ea04b029c0558568a047013c108502183da081280fc04901b1) (ReplayFast.packedGroup 6 0x261c4168d889493012406b48339b9608446d582191bd2090432d87fb11ca209c409821702fa37440f685c3214636240048db70f26085c6e582111b5607b4139882d9b7e0a5c6c280fd1af61ffe0248a34843308646ee440191c60b2e45387de8433085c6e582191bca08446d582cb1baa08f41bc865b0ff61ff447288e7107a20cc1a782ff037e05946cc8df10722078a165c17d1ba21ffc6f786bf042236ac2fc80091b6e085c12c862102fa37441088dab03da334c66a82e305ca0b2c200882d1bce233401f8a488fff00246db82590c42085c0be8dd1042236ac6698cd505c60b942008de7007e29f408e87ff1b1128d605480d68fff086466a8df10e8e0e3c51a47938f2636dc004cdcb042236ac114817d1ba2085c0f6865b0ff623944038827042a002416447938ffe372c83d8df10f26235c41082bea0f708646f28dcb1b320de46ea8377042e05f46e882111b56089c1208de908a2362401d811d14f937b63f087fa94fb18840be8dd1042236ac0f68cd319aa0b8c17282c9080220b46f388cd0bf629264008208902b2054473881f05811ffe6f887ff11ae1e4a51ac2590bfe0c2437486e305ca060c35290770d8a1de43c747ff9b9620841604793842e372c1088dab0ffe20ac32d82411bd205f46e882111b561aac6f585f50009085e6e582111b56377485b823d1baa1e4c10c8de502fa37441868dbf042e0a646f6829720f6372c1088dab1af60a346c280fd216e08f46ea8a491bd6191c2fa8ddd061628d4160881f11ce2304335872f067928d61088dab0432085c6f2817d1ba20c346df829720f6372c6bd828d1b0a03f485b8227047a37541208de914920a641a383491bd618846bd8cd319aa0b8c17284011bce119c2208a35217a29f2200c6010802190a85ec7790ace0762524cde502fa37441868dbf03f2377466a8657065e0b8c0ec8a2f068e1e4c52450b79b9641ec6bd82111b560a3432d8dcb043237940be8dd1061a36fc10b82971b0a41ec6bd80fd042236ac14687fd11ce207c15f507b843237940be8dd1061a36fc0fc830b1b9608446d590f3215637ac32285f5051e41ec3ff88d7118642d6336843501b941ee6e582111b5608646f2817d1ba20c346df81f9061643cc6f5828f0bea02a40f682090056035a10bc2191bca05f46e8830d1b7e07e41858dcb042236ac0f68db7045241ec6c2829f1bda185c10b880711ca1fec85a8d7b21e637ac147865aa16b08446d58229051a196a83dcdcb042236ac6db822902fa374410c8de5061a36fc18581ed01c6016c15882150cba201c47287fb20f6196a855c1f921e141ee0fc82111b560a3483d80a91af500160f682c9000a082242ec1ed061a0a2485a4219843208446d58dcb047a08a46ea82e11b6d08661088dab03da08646db829505460a846e58dbf1bda361414085bf102e235c3ff865a843342dc42e8dbf042236ac32d82190ff6361447282a7215542de42e8dbf042236ac1408dcaa12f1d346f7485d842236ac0fc829d1b9637b430b9095100e23943fd865b051a0a3c6bd8ddd1bd60c5c879465b842236ac0f68201040600ac01f803b006e17d42fc8de71b1235ec6f58def08be196a0bec85d1b6e425c85e87fb11ca204c403817d1baa08446d58dcb047a07b486c8217042a36fc2e090e690bb42dc6f29097217a1fec4728813042236ac0f6829505460a8442e8dbea12f372c84b8ddca16f05f46ea8dcb06f242dc1088dab047a07ec0f690ef1b7e0a5c6c290ed1af643cc6f585f5051e0af48628202a1db05f46ea82111b56372c11e90eca1e7195c878c0a904fd43be0be8dd51b960de41088dab047a0a040c390bca1db0a3407e90bd21d70aec862d0c50ff942de85b8ddd1b9608446d58281061607b46698cd5063a0c6c85e87fb11ca204c85490b51af637ac26b80dca1d31d34302867aa17b05f46ea82111b56372c11e90bc81c302cc2b440dd81ba004407050bd842236ac0f68203040217e485e8deea1cb048409e50e183f6438286fc60b0dc521766f68d850b7f193486f421980b607b42df82190b7a1704101885d21bd16fe0f688071012239447387fb102a080c2df90de8f4b140428187a4a1c3048484550df814209d2865c58109bd22e6397834290bb424c3fd47d3913a2172364d0bf0ff5135e22984610ad111460c1830887bf0f7c014417d842236ac6e5817d04521f4a16dc39d099a0ec20bec2dd02f9061e3fe90c5057905f66db8dcb03f608446d581ed19a6335445c88e50ff6377484b90cb040a00ac0008003007e00ec01b8de71b1235ec1d18121027a050c0c3817d0306135c86f85cb0d961b24812851900520f7c03483c908a215a418d81b305b6075a86fc12103f608446d581ed05b20c2c18c82151b7e20248528270a19708446d585f91bde1b1c865509783f608446d5828d05020a3c6bd8dbf1bd602a484b50cb842236ac2f385f51bd61d3437150bd842236ac015803f0076379c6c484d90242050a45ccdb71172372a855cded0c2e1934874508f813a03f406548b99026201c1088dab03da22e410a85c10c2e001c02d8ded1b0a42ac13a908ea15708446d58281211f0a7c6df507b842236ac140827f1b7d261e0f6828104e122e61088dab03da0b746db8229042d1f4e16e8db6867714cc28c4211a1960cec1288dd51b9608446f283791bba)) (q (ReplayFast.packedGroup 6 0x1c40bb51e397222f4c17c8d0f07060df415c834b22fe294a8f0ca53018a30ca8efc59922fd477645091db91da1f940dd51d382b2417a8e5c1590a31470e46e88df23852e4e2be91ca9723474c8ed8b8c9117229c445486b972216545e985390b6628bc15c849122ca12cc25c8b93172e2e5403a91cf018a21ac08c87cf90a61f3a43ac8f910e9476e6038bd305f21614895830923ba1e1c8ed8bd2a3bb0c242c2878722ca281c5e98099149601dc6ec51dba2ca02646ec8abb80e201d455d4179a04a010406b416f82f213a40b751d98f0e4592895c59503ba44aa8ebc54f0a8206e28eac173226a212a8e9cc0717a6304417c858d22b62294453884f07060ae45225121898644828e8c0c5092e045232dc4c30cb5473e318852b00ea0f4424d83fca39b21441c151cb818a06f28e4c58b0cf21d4a8e3c13b005147162c58752a387212c1c1502f86ce05842cd81eb205d4576291915ca3830a5c178503f9f02093c81f51bf91f2211c46c87d707021c241268176a37b12c420551bb8cf2162c3ad51b98e2a1bbc8d651b7825e06e266ac59319a946d64c382eb8e0e0bac4754cd3868e052c1be8cd3214146ce3c08ffaa363428c42442198b2a0da43c08218a35f1c6c8d6c34d206f164481b518b8a5e462a8d5c52f0afe12fc09786d709a646a68b68706a18b164486251a785320ba28d2c35d0b321e0c10c5181897e04bc8c051a38b3605840d681d8a343145428982eca33f03140db519d8f120e5a8b9c6f90b3245ca8cdc4290ad145ce1b49172a3331be48cbc599231f1c741b8918ea32b16641b4877b0431464e09c8028a3231fbc07281c6a31f1dec3b951598b1a15c43879158a31b1fbc47b81c50a9e1d8a8c5c17308021c1a8c4c3510b2a1e1410c42eb91da236a174c2e90a2e0baa8c3c7eb114e23ca81bd03703891dfe37c877ea2c3056429a81948eff16643bf9160a30b15642ad8330a30712fc8c0c6d709a545fe1b48218a2fb15fc29786d7220945ee3778349218945e60e28cd3070144662978579025e44628bbc7870b6d45d653e837ea2e71ca434c8778a2e319e4235516f818a06ea87ec55b0aa643f28b6d05b11b545ae3778dea9b6f163429385711b6d20e64768838a2d3236c3835167a1ee2362447c8f9111e13ea26fc53509bd45962ca84bb0a6e16ca428c85310a121ee468887aa05340a48b1c54d0375458638e8772a2bf01cc0bb515d825e05ca8adc5270ae6168a8acc76321f2168a8aac78b22a9455e2cd836d205d45562c285b6a2a31cb48a85153898e15a28a8c36506620ccc16990eca29f01cc004514da04a00a28a5c583097216ca899c3372265372e0398170841b180c10648278372209c6e55149904e23da8a0c59b2281451e2cd835b228a01840eb51458b360d6c87f8793035200a28a1c525094a16828a0c355205d44fe2b990d8a27b19f4157510b908e213c47c88a70fde229488581c4a197130c865513ba1b2052c45481c50ff3214c3fc51398ae614a486c8173226f228c89ac8df0fb544ce3918756a263211c42788f9114e1fbc45281c50a86168a66accd5038929f653e88f6a25f166c1b5902ea25b166c895c36b102544a62cc836303a6159c3b95101a2021fba393c7270e4a1792893c049027a007c06f51258986161c26f51238986137a890c3b509b5447e26184daa23b229c452511b834206e288cc173222f06e488acd850fb120ce0cf814b10660712889d03b02e544460a590a081370d141bf40998132003c04d510f8b320dd43b9510d8fde23e4423837ea21713a42d151098d321dc2883c70d0e6944160978dbf897e36fa881c7150e691a2e34586910bc943ee2c890faa20323e444f4dcb8b22372a87fc59b06b643f60b081d2a1f7168c44f88f91b971fbc47b8dca9ba315fc6e84de58a4612fc6f24de786fa2294453884e910b379c44250f9913e43de47c88f6a1eb03ec0db50f18b1619e43ac50ef86ce43a62cd90e8a1db09f42f250e982c240ba6e8c34b1ba1439e11182f2a1b314a42d150c58ec623dc47c90bd908e0df285bc3db0835428e47688eaa143164c1a381a70389425e44588a711e61cd283dc0c500e635ca83bc3ff20a32214432c8ed10c9221e46f88869bdf12fc28e84d320ba40aa6f5c5910e1e261c3b18de991d6379e47688fa9bcb134c0b98dd5910a23b43ec4dd18b221c3c4c388eb11da1fc447d8dcb838a13e43b14dbf89a6221c46f87e7037136de39a85a31b5741444754d998a9e1cd26c4c6cf0e691fde45387f69b0b23b43f24d7b914a229c4714cd586fa334e3f78a7d91f2211a4c3c70f0e6920ce0dc882d8fde209e47c87e29027055481748078b2a41da3c9c1ab03a5081601f82048cb7161c1da84dc8c530bec29781768c4f01ec40388e50f550b3e31486270a31086639482178df21dca0bec77b0eed00260be8dd1042236ac0f68cd319aa372c10b800905020a3c1468dbf1bd635ec6ee81f90cae43cc054832f0642135c80f8d890076047410c865b040e1fec4728827059e1afc8748dee8cb733546698dcb042236ac004828f1bd60a046df8ddd03f2195c197828d1af643cc19084d70bce17e484b867a8433372c1088dab00120a3c6f58241214237a2004c2171b9605f46e882111b5607b43c980091b6e08646f482410cb61fec4728813104e20cc167800b023a) (ReplayFast.packedGroup 6 0x1b3626386cc865f07e4197412589920492107c1f5041d16e62ca85b88b6f16542db45b58b2a16d22d9c5950b65138e26184e289bb130c26e44e189861382219c3a708650f1e1d183c687930e8c1e444898b2e12222ddc5950b750f9e1d283e684ff07e413f448b8b2e122a243c597090d12362cb848c891f165c24747798b321de23b8c5990ee11dd62cc877485b307ec16c41d78b36075a0e8c59b03a1074e2cd81d283ab166c0ea47738b321dca3bbc5990eed12d629b84b4a3470d9c8d1477f86ba1dfa879c1f921e542060fc9080a08b14dc82250318b3640c28f7c4a123dd48860b0836f03b3166c0ec521f87ba146289bc1c30a9a11e22cfc5290b1a05dc89b859ea43b10a423447a98f5222a28b3d1670e0d486e111862a87f718c41fd52198c3a190a90bc59707b6146290ac8390fe1484e2028518a4230d9c0b082ec896b16542c184b50b69483e0ac9060a41715fc434514b8afe446a89fc8f310e7229c43950d9911623ca452c595229521961e8904f07f221944374869833e06e23efc70f0afe1cd23edc58d21b2229445188a711be238c3ed920289b7163489f43fb898601dc29782fd241613e427a81770fba1f7c46888a710d2238c1fd870b07521b3c26d51818a5e15fc8c052038a5e0bf403b86312405455e0aa91568b4716342d1520d8e2a36da88bd11702dd46e60a591b8a417130c29782fd0c62100438484f711c2238c46888a710d21f7c1fd816f0752049c26e44018a5e0bf403b863102ee100438451f58852160c2558462902716540ee8812a3c31bbc387857f11d7148436b870711b623b44758734a31f236c381517b8b26052c0e24c378af204bc88d4c2b8932478a611c8a5114e213c17c8382841b07d41064a7d824e448a433c12703290dee53e837a8fdf237c43347e5a26e05ba338c6750ce11e6633e82aa8d83301c3f78bd30fca13fc281918f0a361e6429b853b0a660be4611917b0b1a15cc3608ac51876456c09788539152446c3f6c8530fd9308e17c8ab9183e3074097902b1146237c3ed816f00e2291a3ccc799241a308c905853105f241b45628c2b187601dc617c579025e05bc88a911a9847483417c851b18462ae460b8c1f0dde01dc31885310e123074471812f114e1f7c0b747998a3614e461b858d0f3247d23f2cc070fde2f4c3f29199185d47662c291d88fcb2f4c60387e50fde47848cc920d241e4834908920b0b0a2e42908cc23157246345c751e1a3ee4782525c077149547863f28c070fde2f4c90691e1241f1e1c61bcc37185147865e987ef180e1f94906859b05f2483c90585850b6612e404c80dd20da2b146158a5323c201dc15c8d76a417482c614520f97a648342cd8ab9182e307c03b85850b6612e404c8a4701ba47fc60c520d85f247d42c6852722b61b0445288a3158a30ac45388df00ee18c447187db240746440bb51f5a406305a3f2cc070fde1f948cc91f48ce319c42f251f597a630be8fa82f90f0e30ba824c69b209147d68fa92078b0a45928fac2f9185f30bc60f917ba0da30f2617c2f90b1a149c8ad88a5114e213c1c182b914a61b0452347e5a3321f92435c493185d1f965e987ef180e1f944358c2b182e0be4836c59122f521ae60387ef17a621ac3c38c37a416307a435cbd30fde301c836920b0b2a16142d991bf092212cc435859305f230dc8bdc71b22f530de5298c37057203948fa506d9846481c17c86310a560d2c83682b9148d45de2ca858522ed482e61e86310a560be4377871b0692482638488d911ef23e42c888f70ec5481e60f8b8f240b1e1c8df47e5a3321f946158c170a4e1b023f2c58d0a4a480c3ccc6c105f2456c45288a7109e0e0c15c8a528d8306842b9858d0e360d242d1889f114223e4476883711ee1f9418783110ec61d9488d81bb03e60474360864d0f3120ae46b882aa40714942c68c2305f2456c31886ef1af61c22900c7e7226a05ba8ffc0c51afd47f62b9871b23f706841a690fba1f647e627484e7206d47de38e877b042d45be47687e522dd47d603a91f4a2131c742cc86f9221147ce293871b069a43ea8eac59b23a947c638e8216a3df18c403a83ab07fd085e2cd8373042d47561ba81d290c721d443150498b3603dc82444d1897e13428dfc59b0b0a14e40ee85b69fe747541c147ef8fde465460a47ef97a6301c17c87ee972316540f185b68fdf46fc3c387ef1722301c184834b06ca3fca3f7d1bf0f0e1fba8bcc59322f1464627c8708a2ff361442447efa37e16145c8819f180e45fc3f7852b23e51fbe274859317a60d2c0e287ef11f2211c1a5916505f214ac1c082b9149545fe8df85390b2a16142d99191092246fc25991bf0b0a45945c88c070b2a2f4c8f791f1057201d48bf80e523eb473c08b87c990ce237c3e451f3a37e16148b291f1a32a30aa8bfd17f186d47be8ca8a52a3232e4460391bf17a616142ca85b3033e4594259834b0b260be452282b920da0e043188847184e23e48c851ed8af246da8f1c3d107f9467e2be919e9b7f15e46df51bfa3c630428c6c34b0dde0be42c9814b0a5e46fc8c6479d801a22743ce51eb8ae6067c89dc593227547a60a5817289bf130c2c484dea3c7478c5c88c070ef630542c9915b114a229c4278bd305f2479e1a5837ca3c72e4460381bf03d22e442c9915b114a229c42791e2a3cb))) (q (q (ReplayFast.packedGroup 6 0x4c4642f8804a61f3f642668e8ea61b448c88f875302764c2e30383c8a61312e44035307833e0712982c3e70a314c0e372900ea4b30394939444b899e496422553018aea413c92c84cea2db45b438152ff912621b297ec58325f712e42da52eb913a1fbc430870907fa051c17a92eaa5f321f43fc81c6a5ef1f8c839887525974b2c0e151db87c603d48334877a3b621da034c06907cd4bd62e986e2a5e7182c1e252f1a0a6168a362c6c50dc54bbe05280d6a5db1ca43bc52eb80da0662974c15903314b9e1ed8486a41f023c182920ea49336148519248a5cb152c22352e38842224a970c04d078d4b7e28b8194a5bb03940e3447787a211da92ac56d0a3a127c1d59254a5b7107c23c525ba4b6134a96cc3cb0c0e11a296bc1d925ab03b40798028a5a71c0477d52d1895a10a49345043884a108c91c4a4d895a410a44bc897149919263248892a59f0b4c36652cd8a0214540cb50cf8c1e433a965c4f708f14b261d48418a52715340e151f1a5261f623bec77d23e14a4629985890cf212dc32d83b525214b1e289848ea52703149495077875615d483b84d0a58b039445e52c3a352134a960c34d22f54afe02683c8a57b10a495dc69b090d4ae689a8deea56f145c0e94dd59baa134a95ac7ef07f149ee1d4812709b90ffe29686cf09c60ea41ff927b07f14ace27b8176a563011c04952af8df20dcc3bc52ad81c60762955c447255321c43f4510f8e3a443a953c06101254a9604992a3803604f2950c375253f1ca43b9529d90f61fd294dc4f90e0d4a663168418a52f011c0208466a52b158c2348463009a0f2a949c57d1b0a21bc0db854d08894a462318467085a2922947c54b0ec14a362a78762a51709ec19944fb89f641ac1fe51098efa4422832c53120c94a26217868d090d4a1e387857f0dae425c8c0526f8c26191c2f486330cda22ac45b47a18dde1c3c43087a111fa23bc471926ea50b1c3c3778760a50706b40ec5281803e04f293fc04108c949f64308def8fe621e46f7527b89ee1c040bb52798032024a93bc71b24eb1bbc3b14a7d8d9e29f2242c659090a10ca8acc6ef22b149ce1e88478a4e3011c1e35041814a037a0b1c163208149be3b087030e6219f431686650d6d49b648087f70391497e92f8882a0af15fc0979057230149ae0a5819f038549a634d848aa4cf1c3c3985265a0ba133a931c7430ad149862b985a3033e227c92fd073038520b641681c2a4bb43e42d1525ba0b622842d1525990e2222292bc0e308f54956268905b24a722842d052518aa22402923d2470ef1493e377924d8e1e1d8a925c565091d49268eb8734a48f19f423e52458c160f22374c429090d1b9637485cb0dc945a629186d70aee134c6f2905b09f245a2921c42108f149062a68478a47f168482e84d2a47b056c0925051a0a20fe291dc34503b1450e2be812f22ba0eac8a152398f3a225291bc579025e445a91ac6f90ee548ce3be91dea46318041e45191a26a2274297919122b948be2bf9102a45b14bc09791811bab37540b85227843a0ac23e8c21d05e11e463c887d0a3e7014c30790baa3df41cc8dcc89f0b4d1e7e3cf882288ef108423b515b8ae6489a221c4430a961cda8a3c0510791451620f866508d1450e6ea84d0a2730874174513790061eec06a513187b6104a885c1272249025e04b91058086011c26e50a982c6019428c50658b0216ca82cc04f09c141060ae8028a073058446e4def8b1e44da6d6c161228923e60b0914691db163489c48e78b1a44c2419c593106523962bc910491bf1634885485b8bee216a0bac52d02e923762cd906491af12fc82c48d1834e46e2467c1a723e5233628f91ee919315b46f748c78516231a460c365208122f61a69038916716348a142058bf60812457c58d22b505f62cc817c88a30e3422848ad846636b220ec23b0839229e0f890a8838f164c0e3421583de08522d3c58d0b4d0b360f982cc859307cc164427583e209d2138c1f104e109de0f8827684e707c4139427983e209e21d7c39d075d0ec61ce83b087670e741d9420383da080a104c1ed041111e62c7847889a712fc26944cf897e133a2d2c58d0b491d8e2c887628387164c0e141c98b2607223b2c5910ec91d862c887608ed316443b4447d8b1e11f223bc58f08ed11ee2c7847a840f07b4103420183da08022a8c8a70aa11e8645387a08f9b229c3e647eb914e1faa3cbc8d70f2d1ebe46b87ae90af239c42b47fd91ce1ff2455c8e7118121c646888708f9723443e5486191be218244ec8df11b92246476889090df23b4437489391f2224a41bc8f9106d211642288ce9137211445e4881908a220242fc84510bd0f6644e83d890ff227443f47c1913a1f023d8c89d0f6120d64668834912f239444b479191ca1e4244cc8e5119120f6472883c8f7f23943df4619916618622e2c8ad0b89225e45585c4912b22bc2e2455191361542449c8970aa1224644c855089f7224c27d4861912213ea3d0c89509f50f6643083d8801b1e8400647978f2e0032915c6ef235b1c6c0d391aca453185410dc1ef043507162c981c4a44f14a42d0c58d0b41489600f82d8a24314cc2c39120a44705540e947678b221d9a824c4b120911e4e2cd8792a2ab16548aa45bf83e216fa837c60d20dd422e0fd908aa09b165c82643c587460f121e5c3a30795) (ReplayFast.packedGroup 6 0x121a9fec587085212b433b83bf08c54fee2068601008e0f2a98dc49726354fe62699055233d112e28f844aa7ef149424c85a0815b047c0568028a7eb14942d353f389ca13dc2d0910103894fc62b98de70b454fbe71d8f4b05263f221e4c0470c0210341e44db38096037a6d1c6070c161d526d0cda3048208d41268da09b47368c123822f1b653d5e9f78fcc9b473d5c6d153ef9ede0a3472a53ed87d20eba7f5d3ed1fd638c41448e249fd70a2c7f553ed9ca23dac1438fa4a7d7008c00b80de948f291c59280c518314fa60c08090a7cf1824107523f8a3a48fa9f2c30d1f4d4f8e3e788a8a4a7076c0e94119818a0462838c4ab0b65404e0f0915494d3404c06480c314d1404e50f80c716953fae1498f3e9fab40945244fb58b121b7c838911e9f6747742d04fab9b0a494a7bccf551c560a447bc4f9da102197419785689f1b3eac7ea8281050a0a0c7ba9013275639626bdcd7b0e113d66044808300513d5e11d8f2e9e8f3ed47ac828f1fd53cee79d8f471f660a047ab4f47850a0a247a34f3b9f3a3e341478f3aa7c340949d680d6a7bf26044a280c31229307e30490c094d7160429885b6837b307c0618a6a836b06d42a181bca7bb104c1318414a7b7149c2d153d98b1219d436f8752a7af11ec29f85a0a7ab319c63881270cb54f4e2b785a0a7a3037470e5029914221bc6c2857320514f3e45d8632a79b1af425e93cb8d7a120c35a53c9809e138a0d2c04f00a613720d1c5cf002a178409e86e3224504de017917b039215240cf81a50346015c4308137073e1e429e3c6790d794f162b8856f18dd15163fa887b0fe6164c07283d110c2151423c53c38a5e05ca9e0c6050dc54ede88f93b722454efe2c384e2a77b06b40f253bb8dc6182c26e53b9a246447c09093b780a204f29dac5590ab60cca708ce111d6a4eac78853b3891a122c28a856503b1196e299865aa763031472c53af8c5a1c229d6c049009a1372831d39903ae07540af9062a757012c9b4459f894a167a9d4c69718ed4b9639880c725c94e9e29485a2a74b18cc44d8804a74706b40ea53a18a0a145420c539f88c6158c8e4539d8bb21b9a878c78921e14e6e90a830ea73306a40ad81d2a4b715b492d5397a6220eba91ec1a924794d460609350a72b18cc03d93938f6222ea9c8c04101b1462e367918aa71f1c8c198538d8ac61dd295bc3eb099d44a6290852b15cd1e161a9839886c71e141b185b70a06141489443638ab615641b192b706c61dca9c5c35f03ad48b6332922ca3531b5c8d453598b064d6227dc58f07a213ea9c4c12f1d094e1e44e8708a70b03142be81baa70714dc25d85baa0330eac36b9018a35346a4267444b8aea0eac22553818cd21cda9bfc5050b6d4df636b8c7aa6ef4ddc9bf937d1f214dfe140828d1c614df61438e3aa6ef3d2c9bb8f3ea6f70a041478fa4a6f30a247e45377850638929bac04f26e7183485d461f8a4e187a889c14b222645ea2cfc0730b3d4dc62a085a2a6df43e42d0461f8a4214bc579461d8c3e187428c536d83e20a04102536b8cf2036a61ecc3d0b414da630490baa6cf0eac2685365a1b2261a8b3c70f22ce1d8a9b1c7071af735ec2d053618a5e227489a870909f205ca9afc3ab26014d760508270a6b712cc2dc5359897216e29aac5370b6d4296852881ea69b06842bf81baa693149c97848698ae621a29a1c573268622ba8e9c08f060a474a429c853181d4d163d1866ca65306840dd5295866e4ca2429c853156d497e8ec8585097219e494a90f0a35f0eac72e50578cf229326f4c70f069a48bc6f4876290a7301c42981df1646415c8d78b8ca45b19f435a51af8b0a1e34291935926aa1b3c8998c0523131bbc0a5819f235d415e603857920ae46245ce9097a3021c3c36b9096a313148c9aa86d71825415e8c4878d033e48b482b933f187d214e4298ab6987b23dc44f4853a69230f45918853180d23b617e807102dd214e608885311d905162c5867908c505060a28013028123b6476835b265a497c9a68bd291db23b40a58b8c91db4d141ad88ed24be214e0978579066e40ac4298c04a4bf4cb492f5345a68a2e32525c071149523b609788eca6b31dfc60a534996464d2455b53578dae1c1a9aac19f11c930f66038789180e2c8c2bc8c3d26922b04561902b0e1e228485193538dae1cd29a4cc13269222848158c10987b4d4c3c18c3f20ba30f29a9c78315894176815905d2301497e17e8bd2a1eb00440494dd58296067c291812f0af237542698883111a41cc3f690f5038546265ce8b9f23122e3c0d0917ca45b45f452850578296067c82b9181245a03ec92f5351818a02ec1d7885f00194d3e02580d6a69b04bc81588a3226a05bc0388a44a69703dc2475349a0b646029a3d05309b54d16097857909b64d0e4508d8510d14d06259869b0d754cfe1ae933d8df24caa99dc5570b654ce625686b8a66f0d648ce51e585fa479299ac4ad09154cce24886bca6630e9c2b4532f8dae36da996c301072d4cae34c8776a6530d4c1cb53278ada1682992c51703b14c8e37787068c7f0874133408784d6021c04680288c7318e431f85e4a643181432885e4912b22543e983aea63f0b2c0bb531da11a0eba949c0e5252611ea98dc0e502214c6607281c2a62f428c2bb8734a583069c960531586b20e5a989c23f1f81)) (q (ReplayFast.packedGroup 6 0x13fe27f8568a9a31b1ca5454cf8c0a181c27154cd871e3872a65c49527a5532605480daa98f1a8415554c58c1a083aa61c2fd17c153061ac8ffaa97f2f842008c62a97b1bbc8d654bb89420f44a4f54b9815e0ac2826d04d091a52de07a8028a79f183c86a439f873e4f3aa5ac21d055552ce6d59102881712c420554b18c8218e2a57c06d0c5a18e2379c6f3265552b638a938088db140c236533d8de64cf2127c24b049e045a99ec78306c24caa93bc34d24ed4a7e1ae87832679499e36b866924cd0d5e1ab929ea95719a40638446a90312c4a405265893e0eac93285a0a953183437154a7865a0b7415552e5a14621bc2bd866925c94e7636286e305a60cc2848c5c9273918e61809090810f07e410e827d04f618e404354a586022392a51c5030a0a2392a50d105032546b60a591aca36346c41bf549f884203940e1929d08f15236a468ede9fdb3fb4779549da3620e0aa4bc34b292e524e83990f72925526e15b8382a9330d2c66a854f21893f767f38eed0b623f728bcc1a7068e45e2a4bc2fb21795256377834b070245e4423854f11ed524e1a59491a4ea153c8bd437b86920deca3c548f9f9a16c47e2548d9f7616c47e0503b868e052c693903b0c51522e83990f7038e153c93a54898a5e0bec3844fed9fda16c47f8501d8c6e18f43934fe38d320dc41584fe198b61b5c62b4fd784fe172485d4fb1874a131428c4f999f320a3c1408fb09f333f8c1448f989f5f3f8480e82851f5d3eb671c843d1f753e567ca829105063eb27cacfd705163e520a9c5c90ba2190a092c15302494b7e28192de9f87142426382d905dd3a2e7e18fcb099a3a2a7e7c4cd1f9d521e1a583491741521660282b714a9520e03080410129253e25d85b48e1712fc2ba88908103253c4a8802880ff01fc00080808e0b1c14273870aa9031a6c97347d186e21be40ac83050fa14136078904c92d725ac4b68028a7470dac9d1547f869251f29bfc1d503ae156c9bf4deb8dde0d2c6f5440b8d36102aa3ec6ef0aea1b5c6f551a98af60eac8d4547b8e460ccc13d80daa83f05841b781d6a81f14042da53678aea4d9a842c293210929a611a940e948f29a4523525f8f0e497a8f2c52f23c941de28f9076a7d30a0ca03537980864fa2929c245283d48fe2b6923e87b30a049bc439f873e0f626e8c19f1ba141c62c19070a3ab05549294db3815236ca894c52f225108160b091d483db07b410246f782aa1bda880c5312201404e29c901286c7077c1b154798e360d2493a540386060564a0150fb8e1e0d2c87d546b861e20ec41c87f711f651aa8a0c783072d1dd60f08a6a8def076c8a046f38dee1bcc393868b0ee90cee261833aa8ef41cc2c987152142069c2778892890b15a40588484a36b1bbc8da440380ca100c1f35475835a166c391858b0ad151ce2109404a8e31e2c535546f934e1b5c4db546d8a62160488f545d8192247a225c90912a225344a580c7089536861d185df0b9a14d4371911e915b3684a2e88ad1e6e08fc6dc546b834e51a61a694678ec6519627c81c4a4fb0f4407286ef24f9518e00b802301ad0c961928568a05b14ec1d183a50c8240b2a30c599098a0e948e5c6f923954b76391856893d70d3496e49e393d6125424f89e293d727ac24c89e0828b0e8c1d38144a2e30e8c1d3858b22e1517e71c8e47050a38baa2ecda11b9a3d441168f80a8b715b48ee9326a8b327cc4f483ab13f1515e17d93c2a26312c4898513b8c5a1ad2880c58109b9353606180c51729239610e836505e11ce629188e48e671ccc2a087389a6f169488081c69a2f15042a7913a8d2b353468b8d36879b013430383cc8d1f1a5434785e4a8ab0874177545397e21b5c5f95451854609aaa06c05b281910760f7841ca89f018c048544d83f209fc2ed80289a2f0a0468b4d5d9aba35341478d1699f7012c9f34cf799e233ec1408cf6a833180c025820e9a1333c4684828f19f5338e6718d17051a35326f6c2931ad935266ab8ce7050635226a5c5ff0c85349e0d3917a9a4b180c1308045041d345614194189a27103c04a4d119a22352c689822b1a49344668a8d11047a349a68ac23104523452463c5f3118d334635f811d05993336325827485930b246f682089997332c6928cd1045a344a665cccd045208cc6654ccd999a08fc6884d538c8e19b2694c043012934766a98d1d1a2209046944d1d846a08a468e4d539a26354c1178d24a89708741325449857a20844059094a3f715fc38a91faa88f0164a1a40a1814209d2a22c0590435510e1fa8632a883193413a543f8c2618caa1ec05b286950ee02d8214a873016c10d54378ff642fc10a54358c2e086aa09c0a1282550ce02d9228a863067c2b981b6a85f16942d3853f09ca11e2a16c6ef117950ae29385a6a64f14749935429a3ba169286dd09321b5509e10d94258c66508e44d8810a823018407c42bb8142504415d4201806e0802a10c5390b6d507e12082471b8550761af92530121506e0189020a10b17d4a0b90850cd94e9630993a4a833027ca0953a58bde4e94a0bc03720415056204909aa827193415f9411a14a09d2a07c05b0c2a503615f90af0435502e2de85c10cd9502642f87b2a80f027c13a51ef81ca12748f781c6a80b0f4424c8478a80714e40f08194a80303dc8d153ff80824102349c69307c2) (ReplayFast.packedGroup 6 0x228445481271b0a428c42881bb270e1c3474191eb06fa2b1c17a9160a70f15ec44984390e6d4bde27c9386a2df0ddc86fc33d1e15110e26e90df224510de1208f0486d310dc2bd837722e6110c3c792f70af6067c1b485270b4643ec450916f14c9110e8b98437078f02fc40385310b0212444a784b3078e2d1450e952d16790f1e2bd8593033e0f1c377834b0e1e549481b88fb09de36142218891087206ea1e3c19f14ca319c1e38c78a5ef2d0429385a3113e43dca928b44a5db1e3c1a18f0a86d30da4641487790ee02fa221c86f2146110ca838732888715ec22152c9a30e06ea928c3a92a39450e34d86b4a17b3bbc6cf823f1d7d411e072842125ee06ea78cc3cf2591349e42584e92a4510de1bb8d270b3a10da693c0bf19022d0c40385310b02067c6938c85129e12cc531834b18ca4be463b4d27817e320443bc78114d51a968bf8382878f031443b9258817f02fc3528f190af60f1c29385a3113e22a483990f710a254946248c7f068e556c69395550fa22b421e3cf190d4a02fc1bb833d18f631240d383471dfe3c2c823955505f62b448e98c61078e0dc463f5047989241b43c08c7e9e331a9463e4e83868a05ca352c0bf0dca0ddc19e86a50dae3c22352c0bf06ee0cf42ba84bf0dca31347858f091a163214377906d24a222f4380841f0842038c7828c770d621a942454d0b868e0dc477f40bf817e557405f859d06ee10de8b9843691fb0ddc21bc78f190a0da61a583651e2d02fe05f904706d22cfc0cf8c7b18c2558c1e3c52b134215ec2c986ef026e0d2c38795251bd65584568903711f623f4380853909de13dc851889125d610dc39b436998fa02fe82386e5017e05041b486d71e5a3a0cab483690dae559a1b4c5211686319456a82fb0296450a05fc521208e1b9405f86d71e5a0f1c0cf8dd11b7e049c85e85391e323434685815906d21be40c992ed0a3242a4311869d07cd3c6621a8c670756056478c927103250f1e37280bf0dae3cb48238b3916820eacaa8888321ee5494ab240bfa08e2d0c6408c65075614e40cf852102b202fc17a8195024e298c06288d6817f067c1e38219190a0d2c37786d90da626c44da85750a425464862837d029e054438c88471092212c87b8d85113a1d9c0dc81bb0e12184c09880bf24710f1e63283ab0a721b9421a8f2d1e3255443c083c711063214023805120e60d2c0c981470389411e823955718fa31ec56889a1026e558a955c0c525564e12aabd0470282555c36b86e51e5a3a0cab39569825e3744569878115ad559e7968a89168253b4ab2c7811689555e5a18ad5025e067c0a594570fb236148cf8a62a08f555c8238c7b23a65554ab09563843231faab0c6ef06961c3c862555798fa411e82386e50dae3cb485e86d71e5a14ec25d87810b6a3c742ab95570696520463c849714c9555e36b9560a17b0ddcaab50478dca558caa591d317c60be49c18781190a0d2c823948b2179411e29d84bb0b6a155c071904718ee039453155639e5a3204ab187811909558e1a5956186ca3c52aafcad522223132aaec56f0a4e168c44f90f72a4a1b94aae917329f155761bb859d2aae3cb2aadc34706f90e0617c82b90701490e24a9242aab30be45f15557a2e61e3aa6cc6f906d25362aaac2f917bd554e1d59550aa431084a9055518a4215d4267554f8fa22f82737ce431b9e03ec737554d86ca489aaa5d37d1901487e37d921eaa6303942109530aa9344140cb55478df20da497643c58c0e0f12aa2c1592a870c140cb55418af64e02a9fc4f9039154f629585750756133c38083f6aa771bbc96255398f0e54de2599064a4a3164c0d39250aa6b087413455338a6e12bc2d952f981ca4be492c553183924a74a90552f8df20dc4a8747a78f4e1c1aa96c0e508420d2ca9288ff120221ec3fb952109ee0722a95c661086554a624b904eaa4f1cb42b455258696493aa91c89d2535112689f8448aa43125c23c551faa0e112292cc4a108424962865c53121950f7e1d283de87db0fb4430551d824e4402a8dc531275a539aa8cc6ef2931545e30385fd082554563db87acaa271be41b88778a57301cc07283d1257218a2a88c6f906e24caaa76c2fb0a5e1bbc1a594eca09b0f6c826550f8f024caa3d2c7810d2e12cc9ad87a50b65542e2c9950aaa1b1be43b8550b8842039424b949f038613ac44887f0aa131e048b2550787525416367946caa07190435b550185023dbaa56c57b2959189e20e80590c4d5246159838282e71a643bc413785f6052c29785930dde0d2c3878763292223f448088d90fae1fdc383862902e61b5c09b5491a0e643dca48475b8dbe19d43ad52518e364944a3c54ff8b9e178437152f58b8e4bd2a7ec2fb19a553ee2e685df0dc553e636b8c7ea587148496154f7891e1aa424454f5a6fa3cb2a79c2f105d21bd416c4a0f956a01d450750cf80a6433aa78c0731b3d53be04c8d9e9b47368c1e254ed8e0e236483990f7251a45eaa75c12105b153a69ba909b28d9539e29890cb248a4402a72d0810ad1538e32b827ea9c343dc93a54df843a0aac174826f058e0c4a918c407246153760908330a30714848c154db85fa2adaa6cc69d25d9535e281850505d953562e485d90dc53a0607284789b3b367477d4beb8e2a1c3c5f54d9d9d0205b46ce54c3a9862b4aa69c14b2631)))) (q (q (q (ReplayFast.packedGroup 6 0x1b40cb558f8c82104a99ac42926690f6e2618597085212b434983daa337165c8cd558d87821372ac5c429290156262cb8429095a1a4c52686770ce6454a8c5c65b2242049c8c554b788b2114c24340f181e252daac1c22305614a4eac19292ab0f215c45b5293893a4a4aac2c0e52526560e27b847c895310a425492e6ab030d6499655278b2e1a4c8a953fd893a15bc2d0889f20e621d4abf43dba7fa549a1dbc4ad08521a4c2cb83db2512454c33b83b71499454e2f2872d22a555fe21092cb81ca4b2a9ebc7f520e621ec44f93d6a7ef1d643ab86750dcd4a6e24c929b27ed55f610e9562a5e315cc9789430a2db45b4269557b87c21462945c795251600a2873c36521cd55e609784d2aaef02e40da4773868a1dcaabac015004a04f2ab9d02501bd1dce3bd8772aae31b3c991556f8782138aab6c839062155ae56482fd17ad3b2e75f82291d95475e86291d706f955a61a58c82aacf0a4c774556384d6099431e90baaac3183c1e5555f86962d12857d0af0429524e4228810a5ef049c88d524589ba4914891520986fa335497b884a91b31bbc90447f3868e0d2c5aa4547809e42221f6c2fb029614ac2c986ef29260d2c81b88d90fae45ec2a387090c520fb43f9555d8696485c1be555b85f20bec55852178a4e485aaabc53b02761dc290bc847109e43dc88e9216aaab07ec0fb82f2a3af21246c291d6aaa31b3c865552d8dba4b3aa91c3651dfd54761199446aa330de4770551383f607e4196468b8dba1a2a98bc715262d541e1e8849307f153d63038605223d51ae0938868a81f15fc334910727e7461c39b53c58ab2349a9e1c6cf09c14d1e9a3934ca70f195c1974885a49e22144cc537d8cca517c14582911f1d40f60a5903d03854d5e36b920ca42b485418853098a424d5a8d4c52b235145fe1bf917f03754bee1a592d9a2ea51e295acb7f16d60eac5ba52a9a0da2b7a90bd37124e9482e3108642a36309043845183a5b21192886c53f0375441e2be80c90375434e1a393f09fc708747f14f2d8ace349a22dc13508b6033a78ec1a728d53c562bb8f138dae440a1b4c36906f93c4644e86cf078d1f5608e87d49e1f0efc27147d58faa20ba4f5c1a713d53ad615b837e9a2f1b5c6f5498b818606ea47ec3471e1d1e969d680d88ee30ef488293ad034a01520e2d10d03891a5e3d286970966155c2ac84870a261dc223bc49308ed21de09a90d305991a2e345951282e7087437c837105e104de21092a9088902fe09b8173017e2d0c6408c8523fa23f462644258a4e0d2c377814b2926345c44f9217206d02fe05f813718de160c212887715a9109609b80bf18de05cc9848c7d190a0bec0a594930fae45745a1413782e60ddc2129525120244744c5878f1d0604dc37294f4826f5494480911d1d0626a409b8ad311f63614ab082f522c22d04093920a9d07149c8f7498b884a02fc4c5853925fa14e4a9288fb1b0a558417a8159032a049c9058b3a933315dc8c1498b817e262c98489990dae3744a768a889333268409b8ad09317266409b8acc884b05cc05f837718e22994212878f1906262c29391ef114644d47418ad71d6a0bd48b085e716893ad60b980bf18e229941bb84250f1e262c641852723de228c89a8e8315ae3bf4641852723de22a4428830507060ae45f24e8385f6052c31493c300e6049c32d8c66884b05cc53280bf18e212d49848c670dca53e425c8f1d0936109463c498b8dca53e479648778a724bea212c69b1e19108e2bb910282e70ddc0b99173084a31320b9c42302e61b9443b94fd068e069c78886d726fa2b442b888df0fa25554aad487782e61b948b984230df2312c62485270ae247bc36b88a12146441c7418f1082e705cc1a391731d69179e093934282e745cc21191b11896149c8f788a30fde262c4c780bf1e2a1be43af837102e61a642b187251e26179c43b51b1a2e6108c625852723de228c3f7898b131e02fc78a86f91d061c342b18db70d9e21de8908c4310ee311c9fe84ad0d261c9a43bc49914aa21dc8e788cb158d3c566368c45278a069c1a394fd11be556c17c92b49e230dc478a4f0f8e2a46c439a4f0d8b0612aca0786e8884745cc2114eb586ee0dc419e8efe91971f445ea45e78dca1b8c26585e70cee0efc30685ff1e223c3475a8f0f0c8e00fc30986830766215c46541a3804a068a9b1c3bf28d94bae0cc819505e234a61108d28a573049c6df52b597b61f44566529ba56a228a331c5e50ce610ac13e8662a42f150c2d146c58dca158c2ac86c5077e181423151ef8ae2168a8b7c8451009437e29393629a4f1a64a894d0b9096227438246598ad21964219487782964ae23aec6f92a1d108e3c0916e878f13a494d43699a4e335205fc369078e31341a380bf190a1c6c93a88fb1b0a069c531938516850f1e05f836906ee0f1c3c790de878f0f1c05fc369017e130c2c98423189a298c0d3834710ee3204293856f0b46128c8f793f3113e228c63b90732abe428429a814709de13e437c92170fa231945f1863125d5109619e8d0a884721dc2bd93871682149c2d1889f114241cc41b90a32a0e069c1a3871528ee428488194ad061e0c442118425029e1b44166875d04e9541e9c3836916694e1e1b48377067a21dc685836906ee0cf467e819f0af602fc2c98c4b0a4e168c9a186f9113e) (ReplayFast.packedGroup 6 0xeac5d5562f898e0b62975c15925d558b69bd8bae80f3217c3d98078ac57423406951cb8b32472ab14ceaf1d9a0a1c7065217a42e297aa22c1f703f20ab29bdc6d71755485e36b8a629ed70cfc7704f3f8696067c38790c509f233524ccd21706fd0f664cc937b07b23e424cccf4b1ed60a1479f482b8dae48bc86c89988d1b03742c590248593403c380900684ef1a34973400b83ba16ea002c005102e09dc001800b05910016841882b00091b2601894450d924082a0bc31905b1478e2fa8293282d1bfe295849b0fde44d48f186ff22bd589e1c98ee0ac4b1e349c156238f1a4d62b10c35903b60e5281ac715206945662939158ac3f227c83981a7068e42840a38766ac3b3cb4102561b83ba14e4b0d95c28ebb0dcc3ae561b815a074a946d5d7113d4976293925d28f1239e42388e711be43dc273928ca3f347e49b8889ea64b4c943bc525f8a1613242af81d908c611a402692d48c1712e433c87870b0a1d643aa925f0ac6182ab0cc2fb20d920663ce8818ac2f3614883561586d60762b09c6770bc94a6e29283d1253558468829244aa33160488294e6a99f058477953d3892a4f4c971889e9de707ac0e94895873a225253cceff2a323bca520d4cf09c6448c22f8533257d283e5078a4100ee01c453c4a0f941e2b9a1e5c6010795028632580a0ac1f10ec1f883ae8b7714e42dd560d88e6129ab05c61704525032b04c0d7014e0742b03c01900220252763ceb31dc208a4763418f831e104404c56058d7e0b32103c5f90076081ab01c5ef040d580611582069023204440d95ff8436001c13a55fd82c25714afdc56703b157e63008642a2bf14b48af40858a760f7c0148085082953be03994eeabef049ca0155f58f1a16eaaf9c1e1284155fe43a9073033e55fa09bc57d219651b409383a9026e06d242dc4cd0d7e216aaf8cde307e6400aa18c5ff0dc5047e08f81b2905b4bc4274882c9af7149c6bd482d833e20b4a1855ef9b0a22842d24d37833e34daaf6c4a3018e572eae493e3a7c604526c4cd8921953af675e95caa81317b41f9807f28120ebaaf5c5210a4e31ea77ad05322953bc677a8ed1061a3bc2af4c08b005102b60cc819500c2010c05655e78992130c0a155e586be0e6a931c75124c5578e23286af08d557860ed835b0dee0c0c1cd83950f120d02aefc5df002e0b640a192df05d957760aa81db06b6075c87f81a90dee0c0ca79806703ee06742ad853522c252840938dad1b4245544d78527128a15cc2d188a11b0a4f7c0db538ba9424e2caef95dca71705540ed938aabbf006c96a54a18a6a04eca5055dd83b636b27d5c57b018a3eac9a655db80ae00b407d807aa88717a430a9442a7df17b420e83af10ae202277cc189012113de9f78ef887fb13a427b83fca97352e413f416b8a5a13dc0b583fc8ee314cc3b855d98462425232fc65f04fd56a6a1590f928f11d9e44f88a9106e2144187837d058e56a20e2c70f0696067c0e2837f09f21d9aaebc87521ee4a3aaeac52f05f61c1aaa8c57f1b0a428c8a595512205574e3f188e9229648bcaa8c1272aa14eee29a91258b0e4eec89246538cae194c19955d18632570416c801f1fad573e1209416ab9b02740674f619e923d8411a8f30ab973abc758824b1d714fbeae593ef051a3942ae5c293051e38ea77ccf6b17ee4fba75ecebd048208f477c4ebd9dce091476f4e799d7a39e42668eb6a60b0b3c98247918d1e1ad2099c79102654b2e43a9073259557262b784a30b494b8e2c7856f25c5571e08f813c89d712dc1dc846308ca1aac020841688eb13ac23a8890ab8b1be43bc528f88fa11ec27a928eab8705540ee81d6ab83004c008831904fe176416c51b987e60eba8bcc12f222540ee1a381a70a4e40ec8bd917920e604348dc505f83b60564181905f011623e2adfc5730b4556f606e8e18ab77069c1a381c6ab730d2ca4551f9834e1c6c8fc85a6a7af21d4839958489cb1fd49eb887b09ca11f2adbc5710b49565e1a58e81893a072444f8e80a1e30cdc878523586c248d2092c1af02494fe628e9596a59f1bd496753678a3e4d9a3d0c5910f414f862bc93f8a61b130c9f052c78b124c3287dc57121f5151624d854490cb124c4324777a58e1ddaa59c6bb08aa1ad2a34c571296647ba9b8c1a721ee41cc38d94689d03039424e93710b4e150c29f84e5038e4a74740529381ca12749b885a5068a227c3bc907310ea19f494953f5894a4fd29b8c49d0b4a072444f48f78d621aac233476791ee211a3b2d07321ee1d943b3854f28c9239e1a58847109e239c87b911d26e213ca5fbc2911c492906520807317ed56d630190229e1f4dcc78790baab670e9c1d1846aab631c3c39b4e6d9bf6041c73650f18e4643c2920d11d23dd48d63c192348c17182c23141c990ea41cc07281c9038e13dc92055ab811e56aaad7c2fb159956b61b2958322a118ee17d8ad68c6b18ec31a55ab8a764e840cb55a985ea0bb231ac6350bc955560719404a6631314998517982960bec8bc47278df244941df85052aaa1c9aad3c2b7022956960c0826a993729bc24e8c9a94e7129424c8a72ab47056418294548107020caa255a18ae2261aacfc30511c9567633c84b708c504961688124ab37021483055998852122a6d5cdab0e6d565e2b684ceab2b10a42568468ab270adc15c8bd2ab23)) (q (ReplayFast.packedGroup 6 0x9e4017828b050a3b3416d445d8c2a18cca11907485b73abc77293cf1c1909e60178ecd04f2117203cc057006617cc1f8960f020601e213cc279005e0a14773802f05161994b3d967284f300bc14582851d9a09e41f982db1d5e21541059089008a35ca42ac25d1b21194609e860f8a6a447a16dc2db1d9a00bc22ec2851d5d0b6e01782850cca529416d4279805e0a2c1428ecd04f23abc1058e0c876308ec03e4279805e3b3413c802b00660a147578d9126e6097416d4279805e0a2c1428ecd04f218541d842798be6117445b8857075e10d4017828504f1117611385f30c650ec67578e0d1d86012c128937305b73b7c3808eec80fb18541f985f3284a1072017c60f1da2117476a85f300fa3b347568665294a0b6c12e825f1b1e59d476b802f2ce60ec4b3c42db9db617cc1f490890416430402780451c16180c73d8d8f08823b5c26682db10aa1f8476d865104763b0416e8cd08ca32f6c8908bde876322dc73d804b0761183e7668ead0cca59d4b39804b26e63b6c86a86030ca10b6e01e82da88bb3b348f98eac8763215c1d8407d9d9a3ab433296752ce6012c8448ecd1d5a1994b3a967300964dcc76d85f1284e363c03e90230c06183c76b8ed507621f4c45d96791da50ec601983f3076246e426584350286007c80f407d9d9a3ab433296752ce6012ca138d8f1cf600bc76a909b2ac21174787402f805e089c7668ead0cca59d4b39804b26e63b6c2f890e30fa6217c45d87b32cf23b440b6807d07e63b5cb3dc60321a959e6113825104be3b0476b861507e618ca871c02f1d9a3ab433296752ce6012c9b98edb0be20b6c1f990e31dad509e7668ead008a349476b93731db63b3c12e8ed29d9f01148444ecd851e0a247664e65845e185402d942699a33344767407d80fa015c9778e64a94b183486a9447acea59ca969c0472615283650680c701922802506ca0d01862a42794c0c714bd3b4e3808ed09c373ca49698f2091ab037413c9677288e011446a82831b1e041c50e8b718192296a46ac0dd04f259dc76988d50c122dc467c8e1a96e3037413c96771da6511c0228d7300a6384c46a86092046380426694a514be04345b854a5983e1b3c304902300a64f24270875106860d042818505294959deb3b8e0b0502381ab3bc28d05063ab2769ce0f05063b4aa23d36911a92dc670a86af1c3919463808ed684f3037446a8ecd1c1a0a1c7578b7104f21916029936884f33b841438eaf0c121d4433d94d50ca23bac3228eed1dca0a1c7578ee10c12408c73e8751006a027c9b480451b2217dc30490231cfa307c1a08227061609e440b880b10b2511c16d8ec307e609547734b719c1a0a1c75786091dc22dc467cc74d0dc6176433d4b718c12408c73e93691dda4f240298ee5099a297c06180c716e133be67c828119dd2356b3a80dd2ce51b2e18e86cb05b11afe266803d023a1afc46a5675acea0a441458eccaceb3b641418ee8ace7383470c82851c154436072819f01860adc08a87c50f8e4b2c6c2910ca60b088498246a58d4a06d21fec3fd22bd59c696a88dcacdf07748bb5169825e45a2b36d08709c159ae15c8c22acd305ac1e3559f82b2567ab33c78d0ee91d961a58764a85315cc0d080c328514b9e27784ed206d12be29b84af26764b9a279c8fb0fe21c6c27990a0acbf0c0c0f0839a8ecf06843b35311a62207b2778d61d190643bc625816106de4e647788c5906923b8cb2f8be1043a53ccaf0c2f520d93bc61b78b41135626bca0f80ed273203cc0148a611de20c041818be115a601c460880c3056a38340208d90a3570e3c6ca4ef196820dbc87e9399283e2984b0e8c8321de312c0b094f307360a5c10e878917c23204af086ef29862b4c8d58ef100e231ec84593b91b2614cc04c53c980a64f22957c2050ace4aba941c1eb03d2055494148338af204bc1a38832accb01cc24d8110acc70c0c37c82f0a2eb0d2c8ba447d87a2126c23e54ab884252aa946d28d264d14fe29384990a7e501443a887b113e23fc2d0854124e9598624e95a88a7f149c377854b0a7e30f2b2fc2b914c1597629091678dae1bbc8b353818afe4e02b2dc5730186596615b93e289a304bc2685657869647aab2ac14b033e0d2c81b513fa27e1cdaa8fc7e90fda21c447a87370e66152ca8f5579a20e153caa054578af255e29c6c2fb078e515a3bbd38d0eed4c6e062957f0f8a4c6ab29c19f27095946020809300320362b27c127036959362bc812f036d45560ef9154ac97126c93943ff8afa0314a94416b87fe049c0b781710e0205aab24c5890ad1591e0cf90faa30f461c3ef564582aa0dac941564380da4182983c19f069606ec3f1907321ee4c1c27c924ca6bf14ac36b935e9847308c45753e3a7c616922a8c383022e0bd4ac8409b81c603f404d81d888471c5425f86d70aa223cc2115047833e031424b9046ac8355fc3f1563f914222baa4ac14b05f65252b0dc1552c3507ee0fd81f705d146e62f691b8ac7b06b4394836d066557fe30b864d2bfd40f60cf80e5207958ee1a5814b2a6158e617c86310dde35ea3bcc587076a118a247c37501ee1de42b18567091e14540ec516b8aee1b5c8b551758e1e45d493a47e58fca168a070d0810cae038413f4de79bce136ab1bc0fb02e158d609390ca814f029c06c563383f607e419a5631974a) (ReplayFast.packedGroup 6 0x415a8b3c017074e008c2c188a5208a12e429880d72305455e0d3814b293d45261b9821702c257ea896c1a10ae6456c06191dca1f314749324f4d927a01cc4f34f41893224726a6cd4d1e9a3d041418e269beb03946fa506b86be4752385c421034e163c2ba870b20d61fc49608924a15310840d3858f1272241c49f870b0fe227aa835c14b2a15033e38a857f269a452c39b8035013e033c84e8ccca0a7518c8b84cd98b1e10d4210857d270a031406c87e319b2224a7ebc7e910e20ffa796c49525c6227cadb4f1da0d6541a77ec34909e64b9c4484ed1a22241cc44f88331da13b4e88e87eb186e3b4681589549d3f1c8c7194e7b8dae261a72cc1e7017d051625c81449c8f4c2436b931711b538ce2cd81ad266138be19b87230746005c2ef80270b9a1e2c3ab813d22021b9a711c017004e050ca014e158b023682705c59b02c23ec26e5cd852ca530ae2928c2a9a9b353414682871f25353671e82811c6533b67118e2f0512391a612c1bb02221a260ce92ac8d0f1a1c2e086889843162488f4c1d8b0616ca60dd617114130662c285b2982f0c647eb4b9585360e5a5c7c64b27d1292e3f19384948f38e471182811c5d218e1e883ab0842541c431847891af068429683ab018a04bc46b47dd8ae61f5e38d927521f24f6a273d1ef09ce4932242d11d09b50b2e60982cb09090f7e20d841707720f7a242d10918290b2e1658c1287db42a488280908597353437782cb07da0bec17e8c0717a61e2cac08337180a46b45c643ed87da301c3c58b2323b21bbc6a68b95090a560418083371dfa39ec8d68c04890b2f4c603878b0132292c6cf8c2110a6382c73d43ed85962c8c8ec8d4d172a41b41f6836506ee1e1c4358c2502823a7c1a58b8c87db2e3c1f68c16859735341b7848505962912242c2f505f6301c3c581df07350b2e6a691d9172a0b2c603878b03be253ca7783011df90b2e1b78b2323b235345ca83770d8208743c382cb0e4650048d181ad01da302407185850b2a01cc3ee8c0d07a21214612814102de33b43eb856911c321d496d44858b0a12123eec49b18190b2eb0c86ef182e0b2c24d84a1183630641fec0f725a10b2e60b80730a5e0ff4316934118360f4416595d50d9e23840b787dd20d60fe41d4946d148e238e25c93c691c3049c09790cb18390b2e47088e320d60b2c1fc816f0752049c097910118390ff6039948911c2238c83582cb07f920663c3886a8c9f193c40c4485898614c42ca8569114a1214a9582aa9a9b2e5455b4c3f8f0e229261dc2d1066130e61158fbc948f037460b8c19148e46bc60e4b958dde404c5918c07148a2e541a585390b0a1e1c45285b301ba30e42598365180a4b146064c39a762302a619c71b1e392e565ca920515fd2e565229013180e14e49028c3306ca2e3c0d08787114a2e549c2914928f130ce80986c1148a301c90283050a721e1c45280dd1a9a3924618ce5906f2390a1f6c19f07d930860b28bd301320bf46ec4b9f825e372a5cec14b29312e661b981611e5a3bca34bc7810d2d2e5e37a82d305d90cd619a95c896630314ae4905303692c9618192e8957b0d0c7074a538a72077497e4a518b4613a4850494f981258944a74a2f892e4c6a4a7cc09157a294c4a78c0723b202fa4a7cc07096a28bc5cc894f0b0a16045928b30945f12d406e853923b212ec40385b50aae156c5178c0714a22e5c1bf91d32b252e5e4248d85108e43dc92792751862153c9c24a5194be45ac5284a2f868a52049118a2f172a2e5c06284971c29294e55e853922ee302455e9383173a1e045294b9d896a2e7461080dd0f022ccc5cf80c51c1e44b419f4c2198662e548ab833f0f023c2a5cecc07129e161405f494f8a72253a5ccd12d15fd21b64368446964b2ca4592947f16592b0e1a492d8957b2af46044abf85f645a255ec5371da6301c55e938323b212ec3c088070b6a2a1c5988b3305f614bc59680bf22ce2bfc1a290fc957b3b4c25a8c072706476425d8781100e2af455f82fb158630fc5ce8c3906963b42561c2fb017e45a45cc4abf817e2a7a55ecc2115862af45628abf28fe43bc55c4c2185f6308461f91691875308617d906d284a43bc610542585f641b48b490ef18393b4e60483770f1a3b4a9e7c55b21fd4dce25995f4a67b1e3453553218af214b482884d08a8b151443085492631467e0cf9641233d372e2968dcaa54b0f44b1d5231818a4d7a6fac0c51be946e60d29372a2f30bec768515d802a55d4a735057804e005c09e94e6866b414c9c2419b83360cd27ddc58b20ad206640c82749f0b0d641cd4f5fa2ba3eec7c282291ebd45768ae8f4f04623cd28aec22b047a3dfa876c6bd26421aea6d2cdc31b6a08a46d250e3a1da0aba83bc5d30df60b64176507580864a9281ecb2707562ca2772d11522b93b6e01991b89daf0d7499e4ed586ba0bc22d0cf8704823dea0e1c1c3113e13a42d0486587562192769d38322ca16044294ed1833e148c8bc43db8b0e0f6a3c2c3370f0906ce011802703664cc255dc0c5157635ca766c077025e41da760c5d30c853ab660f90c30ea939ee0ef8b8c9c1714bc5e982f51812291403b9539207a30326c7c1df21dd334686193c9211130a62be9046984b04bc607486b83c629aa42ac4bb20c90b6e16d849910d50b6e6148495184909e622b9230805f))) (q (q (ReplayFast.packedGroup 6 0x27924bac2b72bd91cce36b873292db1c3c6db42eb8dde0bac3ef49678a6e0e8c00b83a5003a58948d784bb082a0784048496592c6247c24d89e092c7125c249891c925316541d384c50b0a4b72490c947018a270a388c8a90f9e04421ebd2832745026e28e849d0b4a22a442888a12146416c44f8875099e48fc39a8733007a153c2a587130e2217cca2d809b280a11e41eb889489cb049cac841c38ae6067c24e80e509ca4f5c0e1490b8ae646da385c1270d9e27a2040c081122a25144cf849d28522602040c081135d04d66148920810304d44cf801700461e3404081e120261dd4b11962501b21c2c485895114be27dc0d0871519b1242e09a95f30ab607842dd87752026500c4cf8491026a008c00e812720d603e44858929130a252a494cdf51056248a485c9411216258c918896c8e1704d43ba9013129a27844f689f1034214ac36b92b9280604d22c7c3a309260eac80a8ea10dae04bc4ab4363874624dc49a893d1272124c36b83ab2029020638581350f1a267c2c7890d09da02044938929126e24d448381a10afa0d8c0ef8421127e29ac38d8939097e0eac8ee4081921a005c00e809309da008c06c870b026a1e344b2808103be2504485896311ae415c4b34081802e007404983a3004e008c535813f12ea252c0408909075601cc6cb497592ea297c83d89e492eb0e8c0978e7f1c020eac062891c92cb25944f0891f03be53c2385c1350b2a0c2c4cf81bf034e243427690570e1606cc2b5858512f225d40a581a713e627d44bb894a93eb069c8be9047124525e64938937208e241a385c70d253e1c2a4bac94d13e245f44f6470b92ea25e438589f392a2297c4f28073145d25e64a6918913e525dea5d890892eb42a449b496f92721b5c49e496b93f21b5c4ff49698dae279a211c78d284104d609a89930846267a49dc6d7231d20ce2c095088847108c419893b0a0614cc4b4857324ba25ac49f893926ae465c672496b92d222bc4508d850ae649742ce82fb19a630dc4b38b9913f125a62ce8017004e008c00e8927010215b47688ed324ba2504479895923ee3c4c4ab493b9276249c68186f91c16250481d890892770e8c0d088af0ae6227c45088a324ba41cc6c2889d0372049c49d82fb185e334c4b48e0b0dd61be4aea93c313f125a61d1896f12ce4f1426e493b927e166437c8fb11c16051c8508928906725ac4ba86f90342243449d89770a6627d4419917d13f625a24bbc2fb1c16334c4b4490d8746005c1d2801d121925d61d18017074a007448689fd2c3224ea4b5c3a3002e0e9400e8955121b14dc8d784bb2635108e26283a50a7640b48e58979084625544ac91d909da255c4b5894c884740b44bc81a1084651e447d8d85034241b417c8977121a4e142768974884740b44bc858f13fa47642768e1513fe31c421189f892f3340c2b9925d124a59ac4bc4d03921259844ac4c2f87460e9417d8c37025e30bc3f3936100da4a62672c4c5074a27fc98b893c93d315fc8a587ed11ea440a4adc57f115e483445086cf1b0a4bdc271417d8746005c013813d220104d64c9899f026a05f44ad89e8884715d4210842293d30f4400b8023003a2424276849b01b2253421089e912b251e44b588ff12ae21ec3c3925908f2250407191bf0126249c737807301fa35fa4f4c4ed0b2a0c2c3c089e90b0a1c7495649e9929a45a44c2499780e6378a4c2c9570746177c2e689510dc240624b5d47911f6428c1d18017004e008c00e947f0af6261ca82808092b754bc276899d0afa108427681a10b1e256c492871b069251e4b0c8efd11f6241c485889103ba0dbc681495b8afa06841d19385208e1f8c3f490f710e251e41ff896f28b2440429881270f3e24fcb378e148f3f0bec039911689db0e8c00b83a7004649920bec1351326267c48e817d13d20d2496c82b7130905f64a5891d0342163c00b80230f02459c4f080d9084215f49c280c5208e1f8c4b1817d23ee279a0bec71519ca224a09ac9971326267c4d7852522e24efc0d084ed137a1494a65889f10ea51cc07184770cfa4b6c0be8525299622846c2856f034206ec88d8035220e4e14454885111461fbc82d889f20e612641e8834721a64444850837f2a7a0be40a782bf0f3e04d20bec525299612642b7889f10ea51cc07184770cfa22846c281a10376228c3f790a320b60f441d18017004e008c2ea85cd003a1be49d893f1068a05f4ae28fe312d61c34321895b1e5a1cdc31884411ad14ec6a9e82fb12ce4ec449444eda996227c87b871b06921d8c27693d2a77f26bc8b8899f13261494a65889f10ea11dc33e947301c643dc2b7842128f22564a8890f728f225643bd895728ee4b6c4a05171933e26bc24c9171123e4fd445187ef239e25d44c995a918e2008c00e83711a4e1f447f18567299e03e28b8c99f132626bc24c8525128a06842b985a711423614851911b0376049c05c9171277e030c8b895a9182615cc38a93570e6e1994ad985590b0e349c4fc53bf8746248c90693570d9e4efc52f54259f4e3f34142900aa78f161c6d053b1898a0e9429a91ca93f747dc4fd531b8122105298bc53b23954bfe880937528d94b9e2ce81e6a5b70dccafe52ad842e06ca93ac12f1c09463e39a90a3231d49962c184b901ae11928eed2ff07fd46be1d183a50a6e12ecac751699c2a) (ReplayFast.packedGroup 6 0x3ba477d8f210c2e5764404880d0ffa20d4b0182ff1d7601146ce456183aa02bc13f86570ba217241af939901e6513414f80558d721ad4321840f080e12dc06e90c100a913b60aa86430a76022c0c941d586be166c0ea855b0ac2159c7ce82b0891f202c10a444b82c253ca0c3c18723c50dd62ef82d885cf15cc69b41b78d3a123a09ac3750d3a03dc3bb848f0ed64c92060c69d02aa0dd407b848f03b2144c925409b8af2030409881b68103026c4db84ed09de267c040809b128a067c09a82e7115e227c839844b0b4e45cc370964713791b868b988af1142428c29389df0e1e4f4c4e893c713ae1b5cad044ed928a0b9c040899f013604d42ce81bf033e22bc44f9073263207a4276458f8566308a276c0bf1235112e0df92e7017e24cca69891a85cf020404d8945026a067c173844b09da276c49e814b05f6163c88c89f689db04d44c980810136251409a82e70896169c2768219127e3cfc6e882fb12dd13b6040809b026a0b9c2c7844b837e39644ec42e7935e267c040809b128a04d40df85df0046173400e8e150dc203e417389db13ae246c36b80e51cd239dc2d88e75092e13b44e842e7922a385429c82e70afe411c27689ed0dae51846e88c7085cf13b407280170046036417389f1092e03146ff85b11bf50b9e00b802301b2248c6fa89f0826b026c1738135128a02040df899f0046007407c89af122a067c29380e527fa53ec00b8023133a4f1c06b93df28de37f2173c0810136251409a844b05ce0e8c00b802729f604f42718587136e067c4de899d13021e5e387940e889746942d342e78c3e51bc49789a712f226ba0a2c1290f2d04d62ef809b0b9a1b8c4b383a328da02044a2809b133e388c1d1946d026a24d44b489e51baa247209ac3a328da04d40a284ed13f105160a284ed126e375448f4145874651b427689ec826b0e8ca369129026a269c2498017074651b4013813f07564c0475180c5025e241a09ac435026a1b5c48b413593e624e206dc2b722e9026e4c081450136169c04081bf133e008c00e80f901b6414c173813513dd0b9e433819f0a4e15cc4fd8fb281b7036c4a490f11299036e00b8023086a036c4a48789121203940638dfe828b02040df872f0b4e0b2c8ec81450e461e1c2c2809b133e008c00e80f905ce25244a68337202644cc4b1875902fa1b3c332844a85cf518c39782cb028a1e1c43382e701ca37fa173c5851236404c717409b8b4e1cbc04081bf133e0ddc04d878705ce0d8c24882cb221a2452433c0c328b90d8e2c285b9183214e40f142e7a3b205144a6894b121224a40ce80e524b221f43fc81c724660d2c4ac409b810226bc2939053128a26744c0819f183656fa040c081131e026c4af81ad05ce24a487783630b1f14c44f04363933e13b44868917002e00740498027027e177c2e686e110ce16c41b1858f14be27b44f28497229d163e490894d0b1e252a490c6d7025e25947524917927a248c4ab89f713e2279c7a6849707a20eac9904867802e00740498027027e177c2e686e110ce241c493893906c624dc49a84912461219e00b802301b2219c52f895113da279406280731afd219e36b8ea9025e25123a4c017003a024c01180d9126627444a4891b20f62732173c95f05ce44ac04dc09b135d0b9e4af81550136166c04089c70a723ec437c80810a7207744cf89cb22ee4bf44e48e151386271417385b5092212ec48b89c112424d7a173d0fd068a45aa04dc95f05ce026a29ec2f510cd0b9e17386f70a4e02041af891723aa251c0ce85730b4622846c281bb0186260a173c99f13ea020417389c11262251c2b987db12e60c0449889c10932251c8ad88a30fde005c00e821d122e024c13580730c5a30aa173c99f13ea14f400b8355035a16741d384c505ce2614a3a833728f612f44ff453d893a3d02173d0ef07260e442ce89f5185e14f400b801d01260d540d683a7098a17344c294750e463a7ca3d89e3097a0cc43a490bb13fa0b9c7054985985e51bc4c24c2fa1de0d544fa859d0746005c013802312d605848d194fb13c204f428184e30b0e278c25e80d913fe0e441c991c1276927fe9ef8e5e93fb3d7c13284f717a527e64f686d713e127d64fc85a706aa0ddc00b83a7098a008c2e689f528de51d474f833701b243a442990bb09ee1d2448a8e55018e030c4a649fb893a125448f49f98b4e26144fac96b0a6627861d18017004e04f4a7d84e0930b24bc4d38527128a25e6097925a92ef0d6c8ce4905827a138a04dc95f0136169e040898e8137264c04d85a7205a24144a2497185724742482c9152cd625c22d3c59d205d026e2ce9173013625ac3c7899f120a40bc293899f093a169c44f887512d6167400b8023278e036425e91a31cbe038c4bb80c5133925de4a59473129925ae2c48e9e920b06b42ce83a7098a242448e88af113e21d41b583d701c651cc48f9475278e533a04dc96b013638cc3868e9f12ee24144ab4977a65e269a4b5c09b1c661c3474f917313fe25ac6db497581c625d2482c8af1142428c48249258dae1f7a482d46f0fbe26da04dc09b133e15ac4c9899d092a468c07193df1302596448a409b8ad645cc0d6899f074e131421a9475013626dc387946f1b6d026e4ef890513f227fc4b58959127e055404d8924927f277c4fc89ff12b22afc49f496992d2)) (q (ReplayFast.packedGroup 6 0x110433645f7846a50ca2e1c267048a2f4a2afc5e90cd913f632694410c26206c4228682845f092c15e4213808a097477c42078fa6231445d940b0c65080eac38632840317bc11786150c6500ee1f989c88057130c69a802b040e3512015cd2d00760a341478cdb1a8234d40158d3104020e3467a42019a6a22e426183cd1a7604fc67584cd042631f201dcd2d00762f4c0158d310bf2080c3fd90bf040234fc1318259199e348c263c059042908062fc8d2d0076080c3fe881f100a226c3d1880111a6351c69a820118261d2c6a084c30cd619bc2e085c3086a18cc36d83e9075634ec970927119b6333c13cc107057d00ee1008c131a6a00ac6988d47071e130c1138241045208fc3608d3f1a46333c9fd8d3b05ba34bc2fb8cf5007633aa100c4c303fb1b5c607402b805634d203fc057020201ea015c07f199e0804675802b1a46131c2618d2d047a07f412d93fb17be34ec26686e71a8907f669f81fd1a8e130c3a386e4840f157c37241fd8e02351203fc20119d60bd4261850b09fa01b4121816d032e2b440fe8d45040e13344018d3b0f6227ec696807f19b60a3455b407f898601341e5827907d234f4086807e93f735143808d3e83fb13f410082f50a1601b40cb8ceb02da090c55881fd00da131c26186e704d9157e3a38d468403130c264813f028601441008d3b19b6157c2aa8d4108d60a4c86442018986050417a850b09fa13240a18043033208041a182138e96351a100c3911a8d04fe02495e6805700ac3fd90bf040208ac84a82150c2e016c6a182a719d100ee26184c9008604fa015c02b0456130c01d420184260bd4284850b05e100ee2fd85f51a7635041e68cdb04020a34696402bac0200ac018803b199e33ac67a84c3099204fe0c0813e89ff13f427f49f98c2e50f4a4986848f83203c3e080e893ef3f2471d828b1f2127d69be945f05063e7a4f9d37d1f7d27c64f8828d05220a0c7a149f193e238a41408e3493e30a141478e1e93df1b5c80d49ed913a44d490149e786c607a24f2cc7d07563192373c5ff0dcd0c9e40588c2864b0c9c19249e3805a042403d49df87de19724ebca4713ae3d241418f3c93af0a341438f8e939b59dcb1449cb8ae2149c9b7928491cf1b5caa944f18696239a23ac4f108e9272601993ee938f00cca0449c589463eaa4e1c34723f1197601f865c92f314744bc42ff8af60bfa35fc57f2b6117de2fb86be8f0b1e243c249c182b2598a268c52309a1267e2989518931f0a3c5fb4985851a573a4c1c56f21f124fe264893e876717ec1d940a1850a02824c0d5c1182d10be291945684ef10bc13b418f84c6063a4b9c6c3286124e63958938817f1cbc05f40b5816a54aa393c3a30e4d25bea2295ac810f0c04043422583f608924b4c39d26a1259e290916c92cb15ec933496386ca529a4a8c497293d253629a92c6928f161c787493f8a163f0a2c5c58b2b3924e637a952c926f1bec8734935aab655aa498c5812a351d6e2c4875a9253013c09e43b3807e0eca491c267031209a2490c4292096162c33c8fbb08d20ee4977491f8946572a478c57d11e215342a593f3270923c62be80c5088e4aac438854f11e21cda48ec0c50af636148519385036a153c0938d88922f067c4c5491584460bc2486c04125dd1da638d81a1070e076c5308bad01860d340dd87e320e620dc87b81c706221da4071826f2279241e56b812f168921f639592ce90cf0a4c1438f96906b010451a480da18659b232ec5fb272e07b22e4c5f52041048e18d81232115168614782911c0d08e62c3958c80fb4c3c7f3405580fa089c11c838f070a169c41a827f0b92174432b865d00a913b627685a11e9e08d47bb45a1845e08a47ed44ed9f163dfc1208f348473168403e82450472089caf283890b4e20d413f85c90ba2195c27680dd101a3aac761823d1d8920364068eaf04623ac2406c02b048a089c1168229045636947df8e39008e02642fa82931f720fa420782091f5a4e5a2d0c07d044e075211cd3cf101908de11b8239207e092c1248db8847308dc6da8f7b049a3e1a11bc237047208cc11a8dd6847308dc6e1823b1f7908de1188239046e3732122c24510ce3d8411882391ea1091643e85a1047a09147c0487d9e623cbc1258f3690cf08a41178c38901b20341af883583f24e642d3944d003a03cc831480d906a01f41139081002209fc1af865708d611a48438047101920d603e9081015243cc1af80d7009a01040258463101b0e6c35888ac8ed7162c1a045a783f2004401180af20c5075686090890b92004413f407d86be0754057939904fe1764a0b835f00fa0c0417445618bea506a0a9c301073501f60ea80af04fe195c14f807d0f1a58940a986b480fb0754057827f0cae17442e4835f273203cca26865f01ee0a7c8408561246a1e2403e8643101a2f4c2d38a43163e2fa46018bfd094650a22d3cbd317d6169c51d8a19147e0684a0745a797a6169c3b5480da1fa13aa3b5cb1917ce2fe45fd86e1893a50a22d3c435018e19a4ade42ff892e52aa03ecbd305fe3c8c793807d1dd50bfe1c78bd300560ddc17f85a71d863b7c7738617212a20243fe96031d5e1c048618eec8b4f0a3c148807d1d72012c70b407d85220a3c2d38eab1c0e01340208d8d00fa3ada2d3c053008a012c7098e0900fa35ca17fc02b1d92) (q (ReplayFast.packedGroup 6 0x234e98685310a6a0792433cd311c79142636781bf03b6219c11e822b04863f447be8dc70526018c04880411c790cbe1638d7503421d043a786cf071a0e1c19b834d061a219c11e824311a602e46eb859b071a0e1c2848161204a0bb406b850300824eb46dd9091065d375e17e8aa1202634de5d68cdb8ae62fde9a481ba91a71b3c6ba834d070e0e343a7874110ce08f41c3838d0d9e1d3c3a08d75069a219c1c88bf711a628c25fbc1db05fa2824469c0c31c85219e0d08b870b36076c0ef8161156228e45f082ed0e7244b424e84a30a062f7c2488bdd17b64c345fb4123866e37543a0874f070e0e447a381232116006c00f801302ba375c1a68867047a2c4c5c381db03be50745588a3901ae2f8469b810d2259219e8458013003e0e4446988671bce0a2406b8cda91a742046ab88d29bcf035c7164dd79ace234c840860d1fa20a247c9460d851e18326b3cd67051e35426eac38d072236e26cbce2b1eaa0a0c7a24d5b8e863f526acc38d07220cdc6ac8f651f82356c1408d971f4237363a8874301c135060c080430279234e4698d409b73365c7e04db5a44a09fa6d7c28d05223dca6d2d139218536761c88f549b2f3fd41478f648c1b0a047d4450b8c1a4352284c50b0a120bb26bac387071a35141c8833716462cd46ba8d7d1602076c54482fd22722c4a6bec71b034e0d3493b8f8d11f609bcab64d759f8244e46b4cb13056a28726a3c255041935163bf8b449a8708747674d41824615a269fce891d220a147434d3d8cf234ea1e5c04d079534ee34d93389a6f34dc14782911ae934de6d7828d1af934d608681011cd934c672b828f1c4d34be7bc828f051a3982696cfe507223ba24e0c35d1381348e03681189a0723cc3f581b499eb47542ad84d482af055cacd48978be2225a675c3071eb20642674c57313163ad4b2d819d19d11c4e451889d1142416c29293f907e61c0a324c7130c921cda674c0e324751c46388932699cb2284ae44cdb93e23d4c7cb82871c8127ce4eb8c1f13e523ae2bb870f05f61bbc475432f865e539266ccced05160a4c79e4cd38d822c8a667c6eb09ea491a61cc16106de4b5a61bc57f249130bea3691472195308e82a936698370e3c1c68eee982f14b43f7913525660fe25fec5f300720eba5fdc5ef048e4082313c02d0c4d2fe60178e191db20a1c75d4bf78b0e48725f5c2850202028485282be97d315ccaf781b4888f15342a7913f088d2f9e9ff8de2890b068439c922f18f612144794b19834215fc964922e947f14c49db495b9ff64f947f448cb83ee07e415548b3801e4a8a09ad29f0269087e10f82f08e4f0044940459fa60a0bca09ac8b30e4e232c0d081352a22167c51f853513fa22843c0895a947f1c743c08a3e8b3f54443c0859e948f0b3c179459f826a22cc39388cb03422b248be8c571322264c38e8729067a15fc386855918b2256c6db88a1114627f444e87ef226a14cc62887db17ae40740f58a571e0a1c042cf4a3f9fc2483462c495b9d063162465c1350e524a7c62048b3a53e04d459b4777860218fa2cfc5290b3e01cc25296688edf53d435a86018c0217fc88f476d86060e6a3aecfe11d351c9e38e8135253e316a254c57311650dce63284a918dd04d638e837314c60dc438e83730e5231341bb833d026a2ebc1a38eff236607a2392cc6f185231da09ad5110e3a0dcc09a8781190104d638e83730ace04d463b8b430e52313424e9429182518ae17d8ad489ab0774a1043738c5615fc2b384d5040a0dcc37c87290e3a1c9438685590e4e077451f8a3b0fa21d746db86d7242e59ac5ef475d989631ec530954f1e260be4523472789aa0ddc5cc875d09a918ae26a86f906e6543c2ac870d0e521c7439286f909aa159c10283730c560ddc5cc462b83ba28fc5a08a3b1b6e1b5c59f44d58e521c741bb833d0ac613543158727160202fca7e876f15121db4423884f20e64474add8e8301c62d0450e80e5167a0dc424585b10eed1db61be82f90fa22c4a393c62b0afe135438687271b0a20e485190351e261cd43b6816522361f569a6811d006a1f54b02476d8afe428c789876d15422eac17d8de72aa22eb23b6c57f21463c4c1bb80bf29fa079caa88ad08e4f1c743948377067a13543b688a1115e1be41b8872706ee02fca8781e68edb228445788490df21c9438e87290ab20dc43e88727017e28fc1be8a3b05f21b945ef86d71ff11c9ea878bac8c57135439487250e3a1c342ac8b3517422f9c0cf862b0fe221248bd837d158e0be446544d58df20d14a8784d48c5715fc6c290a303721cd409386cf0dae432c62444d58e520d1437c871d06ee0cf4392870d0ab22f9c1a38b01175a25744af857f034216349ab8db7115e2c645d586cf113e2284451876d12b6361485189fd113a44d426a934d0e6e140429a853303ce2a845d28cfd2406224c5c38439043a40745d3862b0e4d2f9e1bb8b351742312c05f93431b6e079c09386d71476312258cc377068e2c045d681a126ae22bc7858bab1142079c29a89fc94fb14c42214a478572527251fc15929d6060c1764a3b8a6a110a0e9c15503ba074a4ffc2a51f1127f62bf870d0ab2361485181b914fa1cd23b7c76f0eda3fea4fdd377182527262b3820491a71324b1748b986de586a400d46524991b9e20492708db7431c15f46838c8e) (ReplayFast.packedGroup 6 0x2f7c17e8ad0890727d44f9422b84562ac456586311f5e3a9c2668f951cb508ae09787391a7e1c0475340e1a182172c844801305b201140ea8c1f0a8e2f5407082ed0a0620340cb8c49158e04bc17e8d3e81c32f5484480450a8e08348f9850502b205849d0880d158e2e846218c4905fa067c03b9236803700ac8f9877f071a0e1c19b913920fa006c0708b35189e312c2b993db113e228487b8d85045614140ae815902c224a45638ba109c2067c4858c4884570e1c1c6821d22721bbc17886f52ba20aac33e87610a9e048e4c58a5481c30e441c3838d043a0cdc015913920fa006c8f981231a8a2d046be8b0102c2112c50e82f1003e40c409085031302038c07b84e105562cf459f867d093a4a3200dc33700560e1c1c6913920fa087449f83910b2a16140ef801b0d9653cc3a9850501c216cc35182aa803744e410e801b003e05744c082f105560aa428180f9090616ca091c33700560e1c1c6913920fa0b1c10e91f30efe0e441158c830dde162c5698123175a05842258a6105e202ac09080c30a06138493a8c7a8b170e341c381590ed253cc2b585790242138c63d422b866e00ac1c3838d2272087411581db02b20bc4a7986f50036007cae882ab05521a6c07c422b866e00ac1c3838d227241f4163821d2c7e15cc0d0802b23e61dfc1c383371b0a20e40dc9107115e227c87b822b0e361bbc189876104de1e62115c127120e31c463f876b09c501f68f983770e5e30141658c15164630440d091fd0ae62e340ed8853156e162426d88a11b0a06e409384e320fa3692015c77f071a0e1c19b872f005601f460282cb182a2c8c60891fd171a076c11544a9843a176203ec02b071a0e1c10e85d90b1600ac1c6838707220cdc69787510e9a1d0c03e84a90e41176613288350bb11c86140828d1c6d183642d8f548b170e1c1c6858b0c1a00ac39082670d3e0aaa390c21d005518362c587430ea20e4419b874e895312a4133458b87223f942c58391061a36722c5c58b07223d547cd82891a591766132890d0551162e19b90ab0bb200ac1c6838701560b6489c44a98ea6195c34f94b8846315cc4c5422b8eee087432082650896006c009809282471c6c0d3834d27364b02015c33700562f540158337180a2cd4091901303b6312c5d08a550ae6067c0618bf6824700ac19b8ac70246301203ec391066e365c6978d1f1a423732015c77f005601f460a81ff97ca0ad453241798c3a190a09fc2cf0c3a0912055c01f0026035a03ec02b1a8a06843bf838d072230545f2807d176202ac8098c8314ca15cc06181bb0fd236143e588a10952319c09f80dd18e2388471c84a30486046209fc13f022a127469e8c78827f038c072904b18f102ae015877f1a8a305403e8bb117ca0e341c88ad7015616145328071027e411404c82fd1b8504fe56b8be514ca01c460a80c301ba31c46bb8a2f013254cc63c40ab80561dfc6a28c1503ca01f60ed81df15ae2994641912d0922127425184a518f231c44908c6680570e440158f5501562c4c1c88387071a00ac03e8a39027e2e1c0ed81df03fe2ac45f0912d0922127435c869b17b904fe0558391070e0e34015807d14722c4c0d0871b069a05e406e86791a763dcc5ee8285242a27aa055c391070e0e34015807d027e0d347ae824b046209247b88f331b52018c0bc8041012a037406b80ab081a162a0bcc3871a36346419b8e271a9a37346d7413f87220e1c1c6802b00fa0ad451881db1412048e17e8d5880fb0ddc5e98f651eea08c4124834d1e7236c45c6822103b6214c04c809126f216243b8402b871a0e44397802b05962c8c5e98c1123fa2e340ed8ab70a52136c45186ef05fa22748d88fc080571c6c1c381230ea21d34306807d162607fc5c3834d00560a046a78fd31aa2356c5208e8d17be0f347e7402b9626068419b90f301721d343a88387062200ac69c883b1ab61fac52081bb0af22f7a03ec123066e183487987430ea20e3403e823d050208fc699802b02f236f203ec1230c1a35641c8822b0486355c3a1874d0ea20e1c1c8813f00fa353c0bc8dc680fb0d3403e413f8ea204fc6ad407d94820f3403e8f831b9e269c5d589a300c6010448690388c1b048c3a18751071a0e4419b860d0e42275c11e885b9f360a1c72147218e421d3e6aa8d5701c11c8611e828d19be3374070460d8e360e1c58981a103fe2e1c1a68d4d065f09bc188883911f649da0ffc1db03be2ac451c8be1225a128c33c8bda82470e341c8833702460cbc1a68db903fe18345898b8703b6077c5588a3917c244b424884a3093a2f6c5ee876b2439183611e8fe5061b0a4c72141ff87220e34091832f1b720d34306874f048607fc1978391066e1cbc06e8435238a1c7c39090ab1f32216c06b801f05b23cec1868f9a90b7004c0248041009a0b646e08d8710b637223a7cb13170e076c0ef8ab101ba28e45f0912d238a1274252856317ba52045ec460d847a2c4c5c381db03be2ac406e8a3917c244b469d8509893a2f72197c38707220cbc8e2850901ba219a284cdaf05263f42197c387066e1c84197828d0c1a34c4054865e865f3f44149828910ce42ac7c94123871a0e1c3a787411baa048c1638d75065e359c28488d3047a090c6a78fd11b8e0a4c0bc886691a72e1c0d08a390186219c4698bdf0af206ec6ddd3710fc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b443408647112d054e2b9859d02a533b6b028312984315cc2ce86790f12187c2d1889f114643dc44e82f705ea31fc38d86ef18421d8266fc89f114220dc6c28cdda1461f5266dc0e311b9336638d87151989309e2b98ae324ba2bda043c087167d258e25484f6810f021c62442f786b21e2499b826580360e6a043c2f7010e2eac52f91a301c6500462b8c0f2cb6127463941998ce6584a0a1c08904c9021e17b808718ae050c8b989628287315c1b28159037e16740f48c27060a44e4a51819503320b440448142984f1b042c78bde92c731fcb238c7c8fcb07a478542f7810e0bdc37b8baa85ef297c45788a11b0a15cc48b8c0e828b12dca814087967e3124043859d028a40bc2ce81e718fa315c05f8baa828b021c2ce902f010e2b448ca8c5718fe595c5d5412d85ee5242043cc49184e2b440a290ef02c2021c63f86f92a8e477c1c883932c7a0a6476a4087a1de297c8d180e3037e5004372887d12c631f426d88a90f9e227c87b808106a20ddc4d289a118e64564942849d069e19f4420812d17be087489c82ab05a2021c63096650186214a096c4db11521f3c45191350a5215cc03891e505fa04440a687e5017604b24b1c4db113e43dc1bb8393071a1bbc63e870f249a1d841a7867d1082258c405829710a63f347c482b521b9051666c8ad0825b04b40a24cd989b62eac0cf88a11b0a15cc0dd8c0f186b030c52f4c27984e31aa616c01b0bb317640dc4c27a1e23122460c3911181308633e913b0e112c96b138fcc91f3030c0da48778f1a0d64b2f46ff8d3612ba2a2c0e50296164c296807309360f446f786ff0a89010e0ee8539164a23e402194028fab40d491787d52295047608e887697ef4a1417d91cd12052f66a908f19209d2e7e52f8c2920d62f3a520d15f197127de18f89f5816a15a24f9c5cf29fe30ba0c9c53903ba05540c949d78b06466a1d9d3110765269e0128015030604f24d1d10108ae41924c0d37717a509167f792531eb508de1228237008a4f9a49fcde31ede091c803492186d62482494c36f12431a6c9d9428799b23e7c67682871ec5242e04085972661235e7b68fcb051a394a469c535030a5842433c53510b7130c9d695728f331e647b3483b8b963b023f5c0590c2a4e523f4d09f28651f267e685b98b723e9a124c6e10555090e1218f651eaa09246d842438486376411e8dce8487090c98947999f460a047e2476b9f4e54047e64769874a0e9c24380808ea3097ca0c474f815243cc32f87588e8702a49c847398d72186c35e471f8b121c7c36e875685b70b6c61a8c2d093e309a0a9c15318911b8634d80810d1d1a360cf814b1dca59322dcc2831ca90a164fb82850b720a0c72845b99f4a0a1614882851c610cbe261964883ff3b2c7774123982230545918c0523fa2e3202ac123065e07fc2dc80550f12006c34686e1154247f4569468d8b0a404c9ad9359154228245678c2915990cbe09185b90e36015458081a7069a0cbc34646e186063e12346c5b902460154580834d0f120d647c645b98efe1e2400d8359168a07fc3b68ad68b434b5483144ff805e511c1c28d070d1a4d3a241c21d08950f3629a822a83ff1e240ff4385805e1da439c8ee883ff006c2418301070a07fc01794470e9e1da20ffc38500aa07fc24183010246068400d833703aa044c05c83cd28e234da1e6c16502820f321c2c05503fe059400d83370ea21d343a183852102538c9c3801f0e4e13fc9db83cda7122eaa1c2c4830602307c3a1874d0ea201540ff816500360cdc67b89cd1dba33bc85685b914820f343708baa83ff120c3bf83850246068400d85a1060207fc7774769805e3b623a7cee904161ce61408eba8dc304bc73c82811cf916e608f84d7224d168638d92c1069a1fc4771883906220a0c14282811c21120e00d8f8482a72eac63f88cf18f5044e08985a11d760a3470c41139d5e559c706405586be120c00d80550b0a1e2c9aa839b060202640898a89167228745898077056a3642089c0550b0a006c3c5839b060245542dc849126fe03dc07193550906044c3c5801b0b0a4d5418085b9092214c40a98a3914be29643188ecd26b2296a0a9c1410f16006c2c293550246054c15a935917be2f6446b8bda82a7026473e8d91025e283a089cacb14122b3c55880c3056a01d48e787c9022501562418123003601545448ad3283e03dc50486e1159d015600d8055143a1e24af28eef06020ad4589405580363bc409181a100360cdc2b984db114236140dc81bb024e054c02a8297283d054e00d80b92cea27343a58153183d1b2e9e489468b170104486960889070d7c00d83030d95048e19b801b09062e842c58c4b166a15cc9ed88a11b0a43fc0ce81228d971e241cd45d9833a43fa2c5cb350f16404c8aa853102822b1c9c48c4889070cdc00d8b3514aa067c0618483189251c466d8c4a8907067c2bc81bb0fce44d42418c4b0b0a1e2c8099355158e310c0a58b9e890715e45fb422b8b1247cc8dc8c2081c31624271407da272013c872402ba372447a00dc02b0efe0e341c3833700fa006c01591f3071a0e1c1c88337218608342a390c1183e422410581d50b96004c02282d91aea03840d084830b1614140ac93a1101a08aa2c5cc1f0416120c0d091a121120114861820d0a8e47cc1768503101a065c20c822b8456) (ReplayFast.packedGroup 6 0x15fca4d80c3056e2124425884d17ee361444e87cb037606d4a448115021e1524309816700e601c4037886108e20e7a3b1c79712ee2bdc3b18af492ef2ad43cbc35318ad021e0438a4b0f2e0d4c4bb8ae3184e40bc56d4ae38f2e0d4c817808714962ad655a8c488d7f4a1491686be956b586463f497786a62bcc8178976810f1e5c1a98cad0ae64f6c4508d85010e05841b78ef3035a322c4d28c0694971e5c1a98b988f2f0d4c3cb8c5717562b44525842518fd292ea4b8cc28f2f1e5c34c954723322eac1a985b715ea53f4649479794be0d4c5718cad1776021c3cb9026941f0db41eb497799225864661476395b60d24a3c88fb1b0a20e466e45b7837e078c05f4357a28a1cda1a9cb3f06a616dc37b8bab06ae31ac3b18a5f10f357243cbcdcb11411d8e1a98c7b03c21e3452545b78ec60d4c2db88791922076c87f819d0f2d21e63c689768ec70d4c2db81a106ae31ac3b1879786ae2f7c635476382aa076c1ad81d701c60c0c0fd90ff2bca03dc52f878d010232ec24b80ad20be10842818cb705e249cc10e88790f2e30022dbc3530c3e16dc62445bba4b24a744f545b786a621dc2db875f0b761d8c66045bb8b7647f45d545bb97961bbc65745b786a60d5c6358a0f0a7207843c685b70b7615642ad84b3246a2e7c65f4a0f94be0d5c635929f198a330c29389c492ef0d7c67a48d19b764d323eac30326291e5e3f791ce86a72cfc568897706a6077c468435392ee1e343ea835718d60d4c52f80c511a21e5c19b91d9265a037450780991af123461ab8c6b14be03143ea835312ee1e34b12839b0602037450788d08f2f0d5c4bb878d156a1a6c257846f18d6297c06287d504321e5c60e4ab592ee0d5c63587d50432297c55a879786ee214c1ab8c6b175631f40cf8796956b2f3c6148cbe90db03142be84212afe21b2554cc35090d234604c8d728fab1f5446889770f16077c525c35718d6297c06293d091a325dc3ea878b06ae31ac5e688d115b62ecc8ec8c8d14be12840398a4b018a2ad464748d192ee1e2c1ab8c6b23b2297c4688aa915ce12845258aef0efe12cc57b834d06b24042525cc2914bd23461ab8c6b14be03144bb91d90f1623445258bc1181e2f1a55ac4b31569292e4688a5f06ae31ac062897723b21e2c3bf8c1d26e2292a60eca5f18d632fc65c8c0f896612840398ab59cbe59446f848d194be0d5c635897723b21e2c6148bc111a2006c52f84691781275625080088fab1f5452f897703be58943c6835718d627540ef962515ce12843c6835b21fa4dfc9ad80e315de108493988792bca1fbc18091cf156927561ab8c6111a331ac52f80c500e63874b288d9e8fab23445548adb15ea25dc3c6933f0faa2bda468c9d511a2303a5e6c19f03422eca4eac35718d625dc52f89d5198a2f3434b8c29197927564bb878d267e32544ea8bce91a32eac4688c48981f324ca5e8bcc92ef2cfc60e8357181e25dc6078cb11839247e062891e92ef1e2419b83770f0a25dc06e885306023ab47ab4cb183ca1e12607cad118fa31ec26d88a106ae31ac6108c0e986b158c2b283309843428c6c29578983b31241ab8c6b18f62cfc0d08bdf866a297a4d2c1a1220d0d5e61a9623186a077c5d58c350f1a269425c8c1d208a07845688c6114be01cc1a88357265a02646f143578296140c1ab838d18fe1bbc20094a317bd26966248c35134a294629c81e125f9269661a9623186a077c65889a5186a077c52f878d114a140425c837714a2214c0618c211caa4bbc052800f257a03e2658cc3514be4a7c25c878d183a41142808cb914a2401424d92bd197d294694f8a51186932beaa58de88fab0d3493b937111f61f8c47488390fa930d621a808718f530868028e73020a3f32234c0731bc6560404c43cb8d7a118c1e5846894a3006c0ef8bab15a231f44eac8d118fd010e181835b03f6010a4d2c9a51529274e1a694c0934b52f45854087967e019e242808700ce15cc92e8c7e80cf019c62b48dfa7324b540eb476781860adc8bf42e7834215cc1a388df06fe1d9c0dd810b01fa0b9a3b3c7e31b0a41cc4508a508ec733148fe8bcc80cf4a7c0334153abf21af2033cc6b010e054c3b1830b03b643fc2b2830306b607ec87e815503ae4e640d0857329e6577c03380ad1b5a146c2d188a11b0a06e40dd81270172064402395e32bc91d8e3b1861f19b23314a7c8db68ec71c6c8fe861f179a4dec6db461f86060bda0a9c153090b04d46934153810e054c635848509b622a442888a12146361445181a10ae6167430f89a506de0ff40b094cf0ab615943b38cd9037602e44e98763198a1cdc17d8665070611a42358491096e0ea452f8cb9020e305a4e9c4db114236140d0857303763364851889f21ee274c4ea8cb1194e32bc90686d10e6e4a1433f8681186a225a3b3c59d0c3e26941b794cf0aca156c0b083fd09b622846c281a10ae619e462b81bb017211a42358a5f096e0ea43b18cbf197201cc94d4763913e43dc38d83490ec61bac3b349a5979e58645dd461f89b6227c83991fd222232c2242c08702a62b8c2ce8c270df24664693837115ea187c5cc870d23de587c5544153a53e021c1858c6b18422b4452f815307fa12124d0c1a11315121626d88a12146361444f90f719b206842b9859d18fe31f44d289a1090a31cc39b898b250a)) (q (ReplayFast.packedGroup 6 0x554406282f316320d1465f86cf026e31e20adcad702b60d24563415b85e655445634051890a0144315815b049232145d7852f033e53b41a586cf2c6a444a124c05115a9056e028806b0b0214c41bb81ad04921b3c8658a3f0e4e056c3d285310b024ee40d189e10b2a130c64794f519ed0926242806b00a20924297862b190a4c8c46d886f1b0a0dac65f85810a62298c6378c77018a32f41ff424986d632fc028806b0b0214c41bb8aed14262bc40628497234603b43d283431c9a16c472a41a983522b5a028c8330b020f9c0288367192501462c083e7147e056c29893b928da092409381ad00d6068c4f084850b2a130c26c8051068a0eea028c58107ce0924a3680510a624ee40358377228e4c2c300836723460d0c196829f073d13661be82f3108e361487b81b5249e31c40628a6487770eec43e819a87cf0924093806b090a1b3c61b88db0fb24e341f3863b2b5e2bcc50443e7890a092409386cf186e0bcc1a288db09b214c41bb87050c5a05842a784bb082e350416883e68a9f09240938c3711b61c14316884907061f649c6806b20ea2824a7495352b250bce47d88490d2109260d6806b0b0212141bb90cb14fa1b3c39586c70d860bcc124834515cd0926124837c85e70bd490842498afe211c42490f71b0a428c927873518e2153c9c28a6480d701ac419424585f618ec0d4c827154101ae1bb859f067a14c42c081a313c21654261806b024e05841b7824928da4ee451f912126c606a483a8244849314c42cf806b024e09241b78161116612e42ca84c306ee136487083fd07ce0bcc17a913912690f9e1f3830927ba087466e43e7a3420bb44b9841285e74bd436783e70a321bac37a86592782236c6468466849301ac09383770b3e0cf4298858103462784124870b22421b3c35242498a62049c1b781610b021654261837720ea2374367946d277228fc9b181a9048b092449a83090489092610e82f30df61bd42f282490856435a122cfed1ba60bb489c80ef2432421c1228a3891bb27a4352cc3711b61f649c68ac681df043408486a480d7160429881a313c2165426190cb14fa08e432d86c70d8648f40b0906906de0584179806b260a00a407788dc835f1604298859509864ee451f887d26c606bc0ae819a8cb35754383852b15d1167e1bb81e309720ddc29889e10b02068c32c91210d8a4bd41da859e8cb312e42c08531034627841bb8833035a0d9c1ed81b10cb24bd426c86c50b3f06b425c85810a6216541a1930d22a253d423341b18b02165488090cb0b3e0efc97a94d5036120ce1bb81e28337066c37d8a468d230df4927863a836306c421691528cb3160451f81af02ba33122cfc5810a62165426190cb14fa08e437a86c702c6167a08fc8330d2e14c44bb87810b02165426182192396543434883e7001e0064a73811f0cb133be6779478978f55441a38bc699ef0d0c16584f719eb47cc97f4137892e04da677d0f72ba5337628982f299b34eb44d180ab027933162c08531098616549b193b9191d330eacf8305043a1bd451d813b0302558a0dbc6f9036d33061b78cbf010205842c0853103ba570c4039399294245dc25d89f325a932fe07b869b09664eca413c57f033e0d2c6e8870f0d9e432c0938826997b49ec0da4cbb8272049265cc57f1b0a428cb278d88996f0dbc7fd4cb19fae4e12657c6790ef312dc0428778995b165c37d957a984f290404091a3035a14d45e58125047230e2042c42d0cb60ed425b813901092bd62108c268bbf17342ef8af4992b11548054c9386ee0bd449a8c91a272528c9dc4c8f90fa0d9449b819a991b3614abb419b8e5a066c2f249d7a3b61e544eb4c1da5264ea2536ca13183a29b2645c6cf2215318637090e2984f124c93944498cd20324a0793810a9a1122611c13b047130761a391ea87db130c1f64c0fa67649a2601c0c31ca92fde6c290a31b324e125efc2b918052f360d6836b17992cc6ae48b31066a2f7445081270a9e0ea485193c30e692f7606290292b912f36b1992d6979704e409d92d4877b0ef42704bc790920df2244c48901012f068f9905897770eec270470b8cb61c2c89042a983ee07e41544bb380ce33025cfc679208a12e42c183cb88520f2a431c51f0926218a272c4e5021d2b466d18ad0973b1a6c2554317862e0c641764b99ab260e0a57bc2891cc12bd637083a726960202579c0c5230e06d2577cc2303692b9e1a1833091631b3c9cf46818cfe1a04458444d889a0372571d11511f12b6e0cf834b0ecd2b461d59002956b58c45d34a4b86ee40ba3b3c767059512ae25586e891f323e41654a4181ee59124e4d2d52c8926060ce836f299d134e9b284d292ef1e04452486da0e656ea430c4a3018a516a3cbc06d0e211d8e7fd83791fe115262c184ab243911c64568980811b0234134428b970e28e45ed8bdd092e21b20e9c9c9042d059e18980cf8516033a08cc4d50ab6074a08bc72f0595021e039849b022d01be043952f15a231fc3cb806f05f61bbc5ce8baa80df2b443cb82fb010e01bc52f91d922521cbc4bb82cb056e0e0c425884d113a44d43e581190d9e4c8c1e38a4082331c8c8ec878723923184635807309420462037cad10f2e1d8c63e8a5f2346038c63f806f02cd0e7e35b85b10d69059e17d852f03fa0baa037c2fb0a5e0bac36a86ef0b22) (ReplayFast.packedGroup 6 0x5340cf83770b6e14e40ac843b0c9231c221dc5210dae36fc093857917ee4e1442487c70fce1fb41c1888711ea0bd42678733032e10ec6914649886a09140a68521033e1b5c6df812706ee16dc2c980510dca26e43248be52b3e483c7ee851318ce126c5ce8c788c931b5c17c87050a421b5c6df81310af212fc1c18477108e212437886ed20b6428c26787330c9217cc44a470585f218c468583828d931b5c2bc8f1511fa2c6447480fd10d909be09782fb04dd0536a97814c8cab0664231426f9bca13e4961414d990a053412286d704de2ec223bd1c30e0d09be29c81dd25fa31c40628b192256313a0a6c24504de32120a4c2fb025e15e42908ff3070613e40a4814d1092212c9618d8520b644d48c886d9036a13440b783f312d109be55f8ad6848b54bc0288c7e823f01443c391bf232a2f3a034c4b906c5014602886c9023e1bbc32a8069033e0d2c52a82450e3651e417988bd05f223fc41c80e3147221ec188821d04de0ab433e85310b0230fc52d878722ca54e452c847714b901a602880690caa1e1c8df8a308cab047c382834b033e1bbc36480510caa1c9417992c51b0a4e14a9c8c688e4b1604622878722ca54e462192f9188d1c1608f86c900a201a42c08705034251e483688fb05ea36149c28433174e266c4ce88b8823f01440348725037e1e9408f8a648f4b14c402880690e4a30fc0df9539023e0baa392c05100d21e1c8df811f17611c163828ba0823f1c7408f47058f0e1352364c05123b21954028872300d21cbc2988581098616543c39539129a0b2c11588670d86030c5b846c38e463954715874d1cc20a244fb8e368cab0144219c531187d0b7e03984a123e205ba0d4c34b11b105f6621906d18cd01a603482fb06ee014440c85310f0e22942c0916501de56bc50480c506de30c2034c37700a220643be85310b021e1c452916502fa457407781a900d20a1e52a906d14c906a61bb805110321df429885810f0e22948b2817d22ba03bc03481a9050e03142be81a30866068483693290fce0b7c6334433818a35fc0398c4285bf14c42c080510f0e16cc24880730f3e494460b41a986ee160429880510f0e459445288190efa03bc0be915d00d206a406280510f0e16048b28531114a0ddc07783391ca90a1e638906d188906a6638906d15b101a60b095390a621e1c452858122ca1cbc2618595035a1c8c8d18367127215a49ec82cb045602c40cd80b50866174432a828705be01a428c41a3a0ea267a077c5310b024eb406c87271261014602880ef14c501460d48051034506a602881a90a624bf466041a9835203bca978a551412586453246a5892e467a342c19f12a1185e30b8684845b08b4364469181ee2482347c5e91aa5198e2a3880c847708eca2145df874a177a211c1e1084519660188bfa8a9f11045fe44d18af2134222dc5ef130910e61a98b5c84ef14d461141c7896209da0e2c70f0afe0d2c92788fb21461cdc2a78593033e1bbc81b84ef112210e40e289010fee071c07e8d85037200d4148809d2caa046c8b5845a82d714ac0b5462b804e577a2aac55524bd18062bd951e8b63544c945459f87d253ba2a7c57f260d13ce181962089b31da48264493892e455a1f3c5ef1cc90eee3028cf8868f1e0c76b42f3869a13ca0e8c49326bd06c62bf8916835303bc531805121de068e07780bf1461056e50980bf140503be028880714d61abc29892fd01de0ddc06e8cf681df03bc0288a6b100e14c497e84b30f02056c02880bf0afe0ddc19e8cfd19fe2e840d087152ba633bc4498bc908422f120adc051100e12ec29892fd02b63854077858106ee0554a5094e7027227cc19e8ee125aa074473380a701fa383a0adc0ef00a2068c05f8a6b0a624bf43c08ba703522474179948702b5068e02880ef06ee0cf42c08531034627840b0836f11be44149d68d951c1e041c77040ef80a20ddc29892fd017e43bc5d380c501ba2af2028c0ef14c603bc0d886ef00a207741a38baf033e0d2c62684f3258a22f46c28c7701c64e1434d933518dd0d1e0d8834701de01442c08245198655621cfc4b30e490d1e077805103ba2eba077c1b119de209c077805103ba2e82077c1b1104e01440ee8a310362209c02881dd0b0203bc17c839e81df06c4413805103ba16041a390cb024e06040c180ef05720e7e6618b8681df52340778dc2868f01440d886cf0fbe23a447788f521ee227442892850e0a0e0c33e862d073e4f04361959f2b2506c62428c85036201440ee848507760be45d88a65189e2f940cf87152ba60d1c10e9073106e56ec18880e301ca09bc156869b18f10eee0d8848507762f1c62743bb80a20774124c485176106c602884850b0206c417c824885d731c46148c788363121453281b10572014424285810493330c5f241b1890a0e0c42481b118e2247453241b1909236141b2857f00a2077470a84850a62130c6118bb1033e27f40dc81272196196ca7f89d7036109161a586ef2932475c1be812710963c4486541378dc2560c630406b8e5a1a3c3314051890a014403581370c560914124961918990926242806b00a204dc6424245a5522bf209bc137048a06a40ad86ef0e1e521c862415b989e53f45d8413782b60bec29782490dde1c3cb0c82eb218a311452a86cf068a031465f8137188d09266278c7114ca))) (q (q (ReplayFast.packedGroup 6 0x309c0ec4157870621246c280c3036a049c42687cb00a2055c63142df80a230420a1c04f02850a0eb2280e314820144175828307060b7c8f08a5f05723002141c0512a96212442582832146227421a87df264614845d942eb82aa44bc0d6836f05d617840fd9633134e156451d42ebac8a038c5208051184e0a0c1c18a6100a20ae45f042df97be29fa141c051109a1f2c53081d980a231d45f0897118d905d60418175029a121453288af11521f3c42888a11b0a15cc0aa8ce9056e262c75a849d094a0e0c0ce834505ea076407180f7029214ec65a415782aa055c830806d0116336c08741d386861e3c7f84175810605340e991f702ea2992102c5df2ce105d60ba836f115e228c3f788a11b0a227c43a88370ae605541028305043a44e4a7982f1058e40c4090850301c603dc907954500da313c0d09329017631e46338c2b280a11f427e854b06250816b358be483a7121402883770f1e05d41b7833d14ca59ac5f283050ec63f320bad1731829056e1b7830503f6567c2818a41010206b40aa8125032e022461c414d890a01446414149818613940da413181ba161c986411f83065692041c083023e04c42b988af114236140a4925d1572282c48b8aa28293020c09888af113e047c0a48a03140e1d94adc858f0cfa038caa68a04829322bc4508d850ae605244c5819f15410526457889f06ee2a7c0e287652b72304c33e80e32a9a1b02098c11f00a22b045088aab01860adc0cf834b22fe3ad42a08174823f01441bb811f0ae622bc92e88a11b0a028c55c8a0b1302262a08fc05106ee07ac5608a11056e2b0c8778adc810701441bb81eb023e05242b988af114236140a68083142a46640ad4083826246640418aa313422a7a0a6c149115e22846c28573023e01441bb81eb029a45cc5628917155d053650a919502b5052608f805115f62aac37c91970105047e028837703d6047c2b988af114236140a4961d14290526028837703d643bc09892af040a074c8fb86a9033a0cfc78181bb02163b82098cac513422b8208fc37703d643bc57d8ac1142247dc15b8f6a81470144525408380a20ddc0df81e7017e2be457e88af22e6349c1b886f915be1c34b0f405180a2053452f8579097e047c0a4834b0dde067c2c98913121e020c0518a548107053408f81490696014452f91791412020c29c8a5f187e476452d813114b109be3c384b306c505361378149023e06fc041872f00a20ddc3c3836315b612cc2bc814c84df047c0df808306ee01a63c380688293020c8848a65010644240a4414d98e630a46354149823e06fc04183770f0e0d8c25984b905d504c61d58218823f09bc0988539010630fc3c38c190966476408f814900a22e8451881a1029909be0988539023e05240418051187e476455a8219174d04c6098811f0292020c8ec8ba4826304c408f8149010616141bb87871722140c282826f0342586438d9479069241b447d82f505f220e454e830f058e5152137c11f02922e82098c05100de047c0a480830e5e0b2c098826f01922bbc0978aa084df047c0a48ba68263020c3c3872300a201bc08f814923922a8436781308293020c902814882eb5384423414982ea020c8ec805100de1cbc5658a59132a0522122d01725c2397a0bac08300a201bc2bc872f02ea0684b0c83490ece28220bac08300a201bc0ba826f0756086452a8ac7025e0bec16f4219a3b21e1c2c2872f0e460b2c06e80c91cba4bcc10c417581061e1c028806f0dde2e7c122828314aa2b1c6238073025e0beca44849b02e90a0e04180510f0e2e7c25c806f0e5e1c8c8e482cb0d9e04c45048acf056e126c7ef426f80a201bc041872f14b62b34ad78073025e2b8c0b742458c5a020c3c388e284330f143a9411f8106442408f414d97522ad46588ba6823f299410c811f00a2020c0a685790a721e1c8ec8c3f237e30646388bb5178612cc06283ab17923f5c994421994ca047c028806f0af2020c8ec8c67189e2b5c48381a10f3d05369028bce826315e4137411f810648cc122811f010608648ec80830e5e2b5c53289070c76319c47c80732401047e0418051023e01ba051c71b05e648ac56188bd1122361441c814f02a2028c88d9329062204c4141864e8107053404181c514c60534041834b033e19242bc81c50ecd19260a68083038a014463e408381062ebc3248539010605340ee912b06de507c87e80f709aa16d404086a91196586caf08c4c8c930144037808314c626c456a8149829202c615b82ca810719240a686ed010602c4a43916a816301445d54083829a192437686f105f20bd40ac85390afe01441b281fb1756148436b86c90fbe049c47488f3032e43dc4459285099e19f41d481250a721b944af8b8710fa567c907808301121bec55a80290b0612e4aa680b10ca91bc602891e117551bb629c814d00a20774895836f21fa507c26a85b501ee1aa404088cb11720bd48f0906d18911b2629086d709a51926028806f157e2a840b0814d00a201bc36b87df11d243dc942867d11e61f348f082f5157e45ac1a281fb0dde1c3c290857f231e18b41bc834906ee1b945048ac7125e24d443e91a3280223940718acf0df6474456684b903321ada21dc3770b6d0536a97814d14c909168958bb0829b54bc642952f048a05343648c4f08760adc60a443b848a) (ReplayFast.packedGroup 6 0x374729846b8186032453842f38a72112c8bb8cf5100e29ac29c834325fa1abc179444b83ba0b7a223c5310e463ed426185850b2a4764a9c86c3185d0bce06e84f68327064c1798c8287f70604abe437d84ee1de2179c24905e62b5a1bcc0c327a10bce0f0853914ca0cfc17943118cd21802163c3192271064e0218c8315ae2ec40288c5d0dee313c8098341190a05540f08a6501860b1c1a986e529f220ac72981270b16064a163c05118ba26f40aa81e1137616049c540ad815a075a0fed3751edd010e02181fd182a52f4602819f18220b2c387857f00a2301c0b2852f0dde45f41a985810a620b1c5e983fb05ce3022163c30102ae087436791b90b8618b48c741fd9822045c1638311156e0784b3383530af2304c4a781fd0a3e57dc26943718dca1e3490b900e86d314c419fc78d11490c46163887715ad0bce6388c2926e631e2021c043022e30420adc16505e5010e02182c702b63042187d40118e90bce1a98141025e3a72077c1a301de35fa0adc15b175e2ec42bf82eb212e0d4a175c58105ce28c40b28ba500e628c4298878d114a2e9c0d180ef23fd0b9e3c6916482b7056c1a9812f02ca05040ef878d1d09057e0af809285bf01445d142c780a2301a141c6f505a64842124c05118b9010e02182490c3e010c08b81748493010c08b8ad2843f077c785404380a2301c0218ac11736076637b834109e5010e55b8b8d00a2301c895804283a714d40ac8a3b22461bd436382ec838b0c04a6f418d86be0c04241417580a231620adc1df267905260288ac8814714d46d080ac80870784181815906b6010c70a862a810734946f140518292020c051814b00a222bc45191350c520bec45488510706067c2b988a11b0a06ec083965714c9014602881498df2052438e80830146052c0cf82fb0ee63352028c0510106028c0a5819f05f655a466a414981460144041816506ee06fc0f380bf033e304c0a48573115e22840ad8d85131645cc536415b81460144041816506ee06fc0f392ec829b111c88341438df6087a051c4850286028c45788a910a2020c17d8383029a5864a42414d81060bec45788a910a205341c182b714c905360418c052c323052051c143115e22a4428808305f6028c5c68383056e28c2051c08302ca028a0a1c4850286020c028814d1905050e041816500a20ddc0a1415786ca32420a7c6df0d150536b0c8c4a8293020c028848502925864641414986ee014404181650292325c6639497205e2f420a4c08302ca01441bb8c4b190607140a1d02f175903b62c3846a8107050c076808323fa0b9c2428a648107050c0a480ed029a067c457889f01061f44627834b291622846c285730376266407e8a54829b2f5417c88af1152214424291e7189d03b60a48143115e227c87b80ed174251e41244149829203b4041805106ee0534182959f03d2050c04185e725bd05360a681490286067c45788a11b0a15cc1bb8cd30b1e262c51c414da2e60524076805106ee1e3c1b2814d069607a478b414d86ee32140f480be829303b44af895d02921c8c041805106ee0d940a683052b3e44e428786f50df619c45c681e909fe0c6453c414d81da05240a18377170e163c6694149a2e603b45d7814300a20ddc5d8878f22b205241bc83431f9905260a188af113e43dc45090a30dde228c44e852702921c220a1c157029a020c076837702b601440a781430696312c61982c72b464dc43f192fb0dde22f417a81e914c24b7c07e964e82b7053c0288083029a050c1a5815702b60bd4076837703d2014439189ab135e567c1b2850f0dea1bec96f8eff227219c4090941709fe30420a7c14d029e050a0abc143029a01440ab814f8696067c3778051218a0df4a4c91d706d2150438c8717108e2124274814f02a21d94a458d852412184c0dd85eb006a02744d689a92471056e0e280511901055e17c8be0828703b40288bac81db020c0ba80ed0ae649740a18a552cd622bc454885102861f3c2b9925d02aa2f541b78305043a44e4178844b0a060484818920f01c603dc0ab8c43188e129429f83790aa1055e92e8383056e30120a1c14302ae056a0a1c15b02860ddc360858f1471056e0a18a4101020dacb2288af1146227445090a3113e43dc293818d03a60bd40fd8a6302b656845e5921683a7055489786ef0e1218b410e811f02b506360c682f914710636028875f06ee1e3c377870914c6052631686be82870554520814902ae22bc454885117320be40a14149ac8a038c52088af11521f3c4508d8502aa59ac0a1818d18260adc18294a3029106360aa8a4100a21d7c1bb878f2cd6050c1b583432a2622bc45090a32b4206340dec2b71f99063652080812c8a07f45e5815a828722bc4548851114236145e9850919d103b60ba808305be0dbc02880ed05ea0be40fd8a61135e2f8415b821d22722b0c625964502b60b440a192d481db0dbc3af805106ee41b40768305043a074c0ab8339037a112c0558e4482af0dbc1829139043a0554520815b05a21c8c0408143179903b6836805118961bbc16f805105062f840288a6105660e0c42687cb109622744248d85035a0dbc39196332c8a03b40718a41010205548978051018606d40878115024e01b403a8491024a055c0c682eb03b2318caf593af07bd0bae0d6836f0e4658ccb2280e31482)) (q (ReplayFast.packedGroup 6 0x7468058755052607f20c9c15f00a21e1c3c48c5882e304f4ae394dc82bf05c4034815f02ae056c0218165032629840618e5501ba06bc0ba865a835f29840b28c6300e6378c0cdc04124f2035a0c9d06502f61c9c5248e550186032425c8a5a82f733d47b79065220205ec72a89a301b905ee06180c90526325452d417182be055c034804300a231640b2805114ae05c40618e9d1caa04bc06e8c570b0607420b8c1410a621c9c5248e55114a11aa0afc15700d2010c0b88c83190215fc0af909718f5057e021806902ae05c46408c830e1e057c0b28727024e15fc0288c5914c2292406181b51c1e1fb41c9819311ea391471d87350e6e1c044c78e4f23e623da0afc04300d2055c0b88c830dde3204387805118b2059453080c30326196c631807302be2eb40f2819f029623446ca9037189602641a2830105e5057e5308c810e1e064c32d8c6300e6030c0b2817b1c1e36542c5804102bd05ee640870f0326014462c8393071605ea0c9ca61018615fc63680dd0cd223c42248e510942125c1d486ab18c631d4299913082f7298406186ef032605ec70141938cb6161c0c9850b0d95064e5308c6300e605940c984a92985064e6e984a9013105ee530865b18c601cc061852f19023384722816907fa0bcc63a8c4b093613ec3808b1882e31e34028816502f6050462b812f02e105ee0288c5d18b61c3c52b80c319ea05940bd81270e4e292471281931c7505ee028852f18ba316c38780c31972236c29885812196110c367835716324c8c16f8c4105ea0a0a0b8c6e50eb9055e0348165008601440ab805518b20ce43c381710282315c097817b03c63a120bdc0512346295c8ec80c318a23814039890d1b1505c602a8a6b03c6015419c87230a623ed467a8939098616142ca80511322264c1b38161035a066c52b930d06324ee40618e2b1c6e1d3457b415780d20d0c0ab83530af204bc0d7817b06860d046c78353025e15e4291816502821b94754962d033e052c0dc87e30fce41cc89a92171d1e49ac0808170835f01a41a1815706a604bc2bc821902f7320c3648c8082af0dc40218341068601a40d78c8319021c3c0ab8c810e1e2eb40cf940f18da052c1a886ef06d20bd4180918b297d055e640834102ae2984636866911e2125c1874157868206b44d589af0b0e0f6c1a1834114c2030c8d180e321de0e340d6859b19020d44261816518ea055c29994d718c60c741e8849b2cca15a447087c482af0a0c22181270e4e29240bd8e432986064c0ab91b91c5506be1a185310682363c0b282eb033e052c18881af14c61c3ca07833f14b506be29889e106820d0c1a88a6b071a07ec83281af073e14c419f8342835f030c0cf870f06ae503c65c86cf0fe206bc98c84b318d10c460cf8531190a299406181b10fc60c448398c71263241c463c43798b0e4eb21b8c04306820d0c1c890ef071e0e240348219190632045d6870f033e503c63683698296067c640857f02ca14bc37782f3024e06e43f187e720e643dc89a926b250a47a4071867d2a9a530a179c5870cb6318c2008be1294644e4169844284331e341a141938afe0a3c1468d030e6d05ee74a8e4902eb1c9c524414980aa0d0209bcecf2112013c0c84069829205d430f80690326010c09b82f300d205ec0ba8149175a0c0c37b835b06820e5209bc06914c201a46408043018605ec0ba814900d2064c2bf870f0432067c1ab81b111a21b3c3f187ed20e643dc47a8801124a1cdc1a283530cca00bc9e382770b0e07e40c1860f077e312c43e813725de044a10cc14900d207645d6417b80d205ec0a48175043201a40c9804305e732040cf870f281e31b20bdc06914c2010c0c98069029205d410c819f018605ec1a9857903761fb447a8925190105ee034814902ea08640bd8c80830714d48f991b90c1d05ee2c393c70a6a010c061819f00d2064c1ab81b111a21b3c3f191230c1e41cc87b818302f60efc40083451356312c43e806b043f1bec48a421983b62eb20bac06915a505260ba80698326010c034814920261e2c02a8219159a032406e8e54843301543c590130b0a28240618e550c1607462988cd88293052410c8a512cce0d4c0f081d114c61e341bc41d183c214e43c6938326e60de452c8a5d14b603240e84219833e2b543878219281e2b3210cc36906a61b5c1ab8a08829305243c590131542015410f414d80364d620a4c1492cce29440a686f7068208620a6c6e52c5a05345d342198f1a0dc406e8c02829b1e3406480dd1cc505260a4814d04320d4cb128ad5159a2b2c4b290d911cd0866b11814d83be2a820a4c3690f1a2834535906503be12445568aa70afe19a4188814c80d3064c02182f3029201a40df844723b21e1c02880dd08d609bc72a833908fa120c10c8c5288fb014452f8c6b1852329a223c78719ea03742358e55088e0ce2034c1bf00d205261a18051029213947f086e508f913960a4846b00a2112c62d8c53062206c20a4c05102923f8452b805118b60d5e8c381b0829312e40a485390b060d0c2ca8cf504ee112c1ab813101ae02a4362946d08be0f621abc0c3068601446708c5b033e16442bf870f03621f8c3f6889311ea0d5a225c05114ad0bce02181490a720bcc22591768907314c1d58c5088d7014423542f385e601441a18fe10dca112c784447d80a2) (q (ReplayFast.packedGroup 6 0x39cc5ca829b0ec6288202fc01f0b3a12f407c8201008a0a9c304820f04a63e2412e80dd1caa5054801830f200e3f346b08d5f1ac6359407e8f0b1ce612049538165031606040bf8e9d0a321bac02f85b9018e0adc5ca8b5880bf00e45938b2927ea02f402f889e861f080469280f884033f3407c82a71ede0c3c80280dd1caa3d5c01b83eb20060f24969900707d2116c12093a51006201480687bb1136423c100838087d73dbc01b81d1054e17ec21e83eb01aa0fa43dc908306d10c3e7b78fcd01f20a9c00f845d1caa0c3c1f4840f200e17bc200430f9ede007c07c82a708ba395401b8f571f9a1674969900306d2200c3fe86ad0d461eec40f9007201a423c1208e73061e3e9c785829b057a0ddc3b183dd831207aa07ccde3054e007c7e6843f01ba3954220900509fa13fc20b83a3219e14cc85b841b07ba03e427d86570b7113fe6f1843f01ba3954220900509fa0a9c3208c1e89fb426c801843d07e22d92220cde31f9a10fc06e8e550882401c15386a3201a0bac0f040f98c1207d407c44fb9652125459544418d5a0a9a21fcde31f9a037472a8f5709f50a9e7e680dd1caa402c153900503a210fc51242a789fa378c06e8e5520163f34148801f0b3a286c59480fd08820a9c7399003097a0f249e544fd81ba39548058fcd052213ee0838a1a89cb0a9473942df85be3e22249cfcd1f4e1daca09447d8bde185410088b5116e42fc3fe821b0002408223bd44100064082234d36d0ff642fc84995ff0b7e3e24739825b290511767b78fcd00821674a648fa707e60c3e35690070bde090418783e9081250fc80188b70ffa4db2187c6ad200e090425e92d308de400c819916f26d9084e6f190032be200cc2f6807f272650fa01ec3af007a3a720fecfcd0082402ca0a90030be653247d3942503fa0fa42078469200e39cc050845d102e424c7c48829103a018c785943f057a084c80682a30ec507f680584bd08de0c3c739914304c211ac353806303f911ae0208d1288d3012c820444980962faca648fa6873f5474a498616873b0a5c7c440cb805a032ca8a807e83df0fa415385f30a9e0a440f787d307d60e7c07e88c5200a027c739839d1f4d111e80682711f4d100622d8241100a226ca1f83f38d4640321f5c039021610f498e80d4873f00e4b1583ae873b103c14f90070d1e40321c5c059070327fc73941ef80720a44220854f211a0352099c29f2019046e04e85f700b61f0202fc1ef073a14941f583ab111e017c08d813286e33e9c04f944086d33dbc0f6845b044e08a48038f890bfa482a187c04500c24f2c130809485d709340838d151f4e00b41f985ed287e1fac45d8f890f62576c16fc2971ce503e62f2871f0cf5029e30392be803f0b7c7e680a701ba395400f8a1b1eae0a4402293692015007e06e8e55014e01b47e6801f03a203f48028f0b1ce616b42d48061097612cc17584d5030203e44cf827b0b722cac5948b2710c62cb2175c0dd01264ac4022910520063d5c81e8b2c814f3f346f180dd1caa041c5128a1b0f923d5c148900b0c12195c33d91d91446029c84d82ea85731bbc23b42a7887e110480282938812400a139ca19150a01cc58b40a7a0ca029c8024271853e39ca065c09d01f6032a10bd0bf21264d7413882731ce6001c2e0864d043627fc80641fda01a3e2432389f883c347cc80140a7887e10f4149401f83c2007c78581df03ba3f3410b80a7039e3feca8881fd145a287c1a48a2083fb3c2c0ef81dd1f9a085c05381cf1ff6544407b80e303fa2d141a48b3483fb2a345ac8b5716b601cc6f18863034610e2053ce73014e287c510914903fa28b210bcfcd1e16077c8b284bb0ab2401410b81d1145a287c0fe8a20814f040407e82a6803f07845148fcd03a2401400f8f0b039e03cc07b84bd014e2d7c0f582b90ec60c1458e40a794523f340ed8397152e029cac08b1c814f01c46f1840f04260c3a00fcfcd1452254c4aa81e11ce6040407e8de31caa010406c80a7003e30e2175c6ad05d50c465348f8885d757c480342a79bc6594472a41fd869232da0f0c1e116020c440fe952f0a720da41758ffb06e20e2c5aa8a1f16962d340728497039239cc42382a705360a841bf8381201a3e9c7c482b721ba19fc8538272871728741c58b772a762dba1c5c38b200a12ec59e842101ca56ec3fa87f910f6240c939947916d90e2e24b81d125f62df21b8c4b30d3640142d985570916038c7e681d1145a50b450f4369968e28845b186ef24ee24043fb89eb117a2d6c07184b3181d0c463f281e1a53e357c6b18f0b062207841b48fcd06e2074480284bb09660e2c4e98a8b16922d340a5852f24f90e2e54d8b7716aa2df45b683d109250dc65168a1f297a28021b4c1e11506285c7e681d1200a12ec2348b0483a3042c082810d03a10c4694f8b8316a22c34915814b0faa2a5a187d00704823dba041c235045208cc80380831edd0bce5838b0507562c2a175c7f3168e0d345b142df965e2dcc51480dd018e3952149d00b078a400a0fec1e31e1507467398be71ca906be84e94408327030c0648a7a82f71bbc387893a82b7169ca71406980a215f42bf8ca28087064c0af815700d20594021815b0e4e292472a80c30192074433c8a5a82b73a7409781fd02b605ec53080c31caa037432d81ae83fb014462c817b18ad) (ReplayFast.packedGroup 6 0xdc72a845f017a400c7d3865d07d211a201bc03702161b6c06a40bd97a60a6c13180f8812300e43b4900d000600b400f84351ac2359414b8fa7017a395401b8090817b096c0fb8041014a520c0b184050822146433986f50c6900e60168039000601149b44091813e06bc06940398006007c22c8e5508aa400c01c8fcd086a3dbc7ab85fb01221ee4841885927da0da2048c0bd201a000c00f84591eae395422a900300723f3421a908f01a639cc04f8090817b000c00f84591eae3dbc72a8455200600e47e68435017a401c120845b0c261fec40190bf0f76423c0698e73000e027c7d3821b073902f6001801f08b23d5c7b78e5508aa400c01c802d1f9a10d420783690ff6200c85f87bb211e034c7398007013e3e9c14b8f89045250d2048c29f1f4d000e06580030d7900ce4868e728007402c06590070bd23f34001802d003e10d401e8e5505220244066900d017a3e2411a861500663e9c14f8e73023703f453440cda016007c0168003019600f472a80911f9a0a4480384350d1e22fc85f80bd1f1208d486e40bd808a018c1298094812300b47e681ef052500f68059007086a115c01e80cd0bd23f3421a80911f1208d430a80331f4e02f412e8bd2817b0a7407c4091808a018c12984b7012900f6801900b200e3f34806803d1f12033411a868f017a22fa01ec04520163f340318253012a02441f4803d019b20d4a12403d8bd249bc347824b11863fc442c81850079032e0168d250005017e0858037226e116a019c64b268a2042001d00b1f9a00cc802801f1ede0a3c2fa843500be3e2411480cb201a0334739829f1f4e192c33688bf1186424c8418ccd00061722066c105281a0afc866940a819708a414785f51aa622fc46190bf210650d400085c880bf402c7e68f6f051e17d400f843500be0a9414c8e731f4e192c83c80a080bf1ae4019d00b1f9a3dbc00f84350066395402f8f890196401c12090850c8e192c80682991f4d017e01b8fcd051e17d400f8435045217243fd8803100a424c3dd87a3171e017a065c02d1ede00dc7e6828f0bea007c21a825b17a608f47f882e105ba3fec7f482090ff6200c40290930f761e8c42e805fa11e354c2234033a0163f347b7828f0bea00b400f843508ae400c01f8033200e09042e483b3100a132c3d1866f0e5e1b5c98140339ede00fc8058fcd051e17d40198f89045217243fd8805217e424c3d18d53201a017c7d38ccd000e50da02fc29f287639ca019c06304b611aa016cfcd003e10d46f1805f0236032c0c59005021a00cc72a85b903a2401c12683f5005a39cc14b86271f1100b6016809d2bb6545406641d19bc6007c7e6805f0236032c0c590050066395401685b9021a10d46a38f8900b208cc0e8900d053e39cc04e80cd091e1ee20e8c23300b2007c0198e55005a043421a951d1012203c85f87b70f62207406689e3058602741f88e7320060a6c843825f0ec500ce086843508be33ec801822700660fc410090070bda271c3f58f8904a23fc4164816d26ea3a720c5c3f3003e116472a845520060bac0c540cb8236017c6f18fcd003e10d40e89005021a081c72a802d01aa1ee43da880b0f5e424c10a823b200e09341fa89e301960e2a11dc11b003e017c7e68de303a2081c72a802d086a401408680d50f72202c3da90930d3e085672a8de31f9a4034a8e8f8906e240347e68de3200a043414b8e732b3211cc52742079bc60744802810d003e10d422f8cfb20060fc41008417164d0806019822704aa3e2402c807b0f561eb485f8857075e16f410d41d1803e10d422a845920063954019810701aa1ee442c8edb03171ab4803411b80be378c7e6801f086a402c08d8e55005a0a4408380d50f721ed43de880b21261e8c5c78fa703161ae472a8291005a007c21a810701aa1ef43d187b50f72202c8498b8f1f4e502c14c8f89046650e4138418b886a0a440c5900d053e39cc02b82991f1208cc10a418b9aa6547434785f31f12401c801862104aa101cafc411ba016017c6f18fcd023650940e8900503160a647c4967b200e1074a11823a8317378c0e89005021a007c21a900d0c8e062c84382270402401c2f483f5287e22d445d90bf10fe5474b0682de8403089c086875104aa3e24a8e839f217e11cc40e8e7305860a6c3b141d19bc6007c21a84572006062c80682991f1200ecb3d90068317400c2f98de3003e10d4b3d9007049a57c476d817fab0e50fa08dc11b0d7a59ec02f411ba016017c6f18fcd003e10d422b90030be659ec803824d2be2081c76d40f99f9a1d8c1cb8c0680bf378c7e6801f086a3dbc018823f00be03e472a8f57020e03543dd882304f103e67e68f6f047e00c421a845908be4014801810d0bf60fc432e83af0ed6217c3d9807f00f639cc02c839c80bf007c21a8fcd20163dbc2fa828f1bc600c411f85c9100a1e8c6a9900d0ff6424c85f80f91ce6015c050805f1f4d03e67b78fcd051e378c11f80310b921fec85f82a5098e3e2202fc299042a3e2200fc01f1f9a0c3c02f900503a2289424a86bb0d36289a02fc30f200e03e41008045054e1824a0a90030bda017c1f486a3041e403411382530c2618cc7c488b5017b42fc86e405f854e080430486a3201a3f3407c8045041e094c7c4830f200e097411380dd1caa007c2ce84bd08de017c68a811b1f4e))))) (q (q (q (ReplayFast.packedGroup 6 0x3f3404190070c2a08cc02c800100a200143519005021a1fa473980a50199020e119800100a2001434f86ad201a020c80240cda0fe086a052c29f0ed64eac2dc407b800a278c03d8e55006233ec7b740a19bc639547ab95db210e57c2041c10d035d017e281876e807f017c01f808281230e941d3848880bf017c6fc40839cd603fc7e2405f9c7604147264019803243d2020c47f016900fe08580fd1ce100f67018e4b099a394a003c0911b8a38ec0848fc4800b001c10e8007000a0a648058007000a00fc8068fcd0002014414b90871ce6400c01e85f3052203f434190cd058100fe01f821d000d00fe7b7900b1f9a0a3c002800717a607bc7b78fcd053208f411f82411fe2378c80383030d72103c04c4005800e00fc00282270082094c1288de3072e020c1508e7280830014113803f20163e9c0008051000e3dbc14485f51f9a017c020900c80bf0af4410881d2106424c23b40418082095c15183968083089c6f1808309c90016a1280051f4e001c7e6900b0c96421c80185f300820a9473980a1118e206c72a87a321690106843900320161ad4a0c88c71ca9001601f900b1f4e192c0038f6f051217d47e68bd3047a3fc41ac82dd1fd2256c002403f80020144a128c06807b082c72a4039807e3d2c6e282471f8d00ce01c80cd1b8900b6007801901ad001e01682270002402c7c48051007a3f3400380331caa0a44020900702fe39cc05281d100bd01068058fcd1caa089c0208e73014a097c5ca40a5a0163f3472a8291000201440c38f6e80830a440008051044e016c85790b880673f347c4900b044e00cc80380a51ce603540b190071f12089c7b7826904ce0104183847d07d24a9a06ac2271f123f3480380a51ce60a3c4868f6f1bc60ec40f040a5800201443f48101106a378a019d00b1f9a089c0f68e7302c63dbc0998de304c62e52003cfcd00020144805802d044e3e9ca12864b000e395486d93e8800f50947e6800100a23e240168227000e401c07c817f0066378a003d4251f4e3f347c4900b005a192c0008051044e0af40f68821103a207c73990831016424c455890d014a09d46f180070ac2086c7b7940b009610d406f403d9f12402c016822703ee401c30a8fcd007a3954148800100a2512202fc11b1ce60004028805f1bc500f60fb802d044e07f406a803d0d7903560fe81f7005a035413341fd83ee401c7c4802d044e378c134816301f33f340008051284a03e2041cfcd000201448058fa7284a192c04141f7800201448058fcd03ee39541488c0683ef00b47c481ef04c2378c02c81631f9a00040288227284a42bc15e41efa0163f3400080511ede0a3c6034133851e0004028805f80be04ca0f6c00100a2089c02d81ed1ede09846f18101215e0b0a0f6c00100a20a3c2fa82bd1042207c841880b1156506c0f694391bc6400ca0584350791074612e8b94835f427ca8e418b809602ac09e894682c702a49a740cd819a3f12016c02d1f11020e08082ba805b3f348058083200e1af411a802d02c600f472a829117a500f601e81fc82c73f3411a8163201505fe85885f6805b020c8038fcd046a05fc6f1805920160004028802d1caa041c14882c51042202c914402d8d7a012c7e69007201600b49778e72805b08d4016844882ff402c7e681639ede0a3c5e940838106402c7e68bd305220a3c72a94191edd020e0418fcc81f342c420e40eb8ab2434206ac3dd1e15034e0698fff07ea376a069c3ef07e2377a068c25304a20342066c1031cd50246066809081a351441cb40cd821a041c7264039807237740828d8281970114a2740bd82c60bba04fc4ab0a0241c2048cd790216084202fd0b12a3900fe01f8da7049a3da201fc241047e377a01dceb3051e3c1a01cc10d020239c201bc1f90e5a197a016c43508ae00ec801401f881a119a001c6131bc610d422f90032be217b41018eda8003007c21a8fcd005a000c01c9005006e017c0228609007e401c048820f044e094c12e8f890002400c22f8e550b72042c14f8e730bee42fc40e82c3053a1d8a000c6150bda0fbc00040919f9a00e4802803f200e017c01b8003005a007c21a80911caa042c05e8fa7013e03443da87bb2126208c45382bf046a092c7c48ff105460b744ad40bd8c12011414f820f1ce6094c1884091886a117c67d9003044e094c2f683ef1f121854000c633116a22dc85f8857043600041d7405f806e00e48028003003e3dbc01f900700be3d5c3b58299053e117c7c48e7320060fbc1f3405f9ede3f3401f9007048200e48028003003e10d402f403f80061a7c01bc039200a000c016801f0ed200dc01f8d250d7500fe8068fcd086a35846b28f6f1eae1dac22f9003007e17ec048900704820fbc0bf83ae8123118422990f3064a024448682b0812317f40fc8063052e024201bc039006e1aec692802c806f00e480280031f9a007c21a8f6f006e401c120805f80be395422f89df200500de7b78039200a3f3480680371ce6041405e960b1f1102f601c90051f9a3dbc01b8e73020a000c2fe900d017a124c157823d05c23fc205ec02d00c607dc8068fcd1ce600e48028473020a1da4001801f086a0a547fd80911caa027406887b50f761efc44c882301d61a1c1a582c081230104879879512dd00de01c90051f9a4034001802d003e10d40488f890452) (ReplayFast.packedGroup 6 0x4834252807311461fbc89a816a82fb327453a817d15c9000ea97800282f741941a9416f8e2a068444941338a3e04ca083c0e503921f1406395a6816305940388272810f01440978ac88007086c50e816f0162021c083800314d603740e8817b03be160429890650eea12ec259820b0cd2031c73094f5077630ba105ca8715fe2cac2a28b2682f7041c535801b1685000e04380030e5e0154165400384362d1404383530416021c1bb81070a4215d43728b430e1e000c36b873502f623a4479862d21ee21cc445928511ce133c33e8613075a3f9c12586330d764d0444d84bb16ce209417f822e8417086c0e8c0b1167505fe1e892592a6221ec27c88ff249904060c09610810f08ec0808087020e05fc53581dd041608440e8821304de1bbc028825083a31cbc0838581098614e405885950e46253442d822b05961d3411e80c71c5639841448e37063e54e40e8420b810e05fc108810714d6077483280510162037c11e811b2a4a23fc43d8b3924b2082a108c10710a905fe080817f0421094659a92c5167905fe397817e847b014459d4211867a021c10b80df00a245ac1a58210810f08ec06a808705f601445a2906d1669021e043823b8b3a055c59b4087810e0144083817f168a014411e9065041712cc59e410b8216526a0bfc0510162041c06e82cb056e08ec59d408784160d0c39782cb056e014454482fb070621340bf87cb2346038c043423d80a203544758b3e84170144058810704161cbc16580dd056e481c5b2823b818e390a105c0b1020e08ec8b284bb0b0208f424b823d00a2037472f820b018e2a1c59988eb182508f60288b7515222ddc4758c6a8477014459c40b1820e02c429c88a4846b2dec0288ca884672ef40288b0e82fb32a42a28bbc816302c4083814d8d36027a058c0b1029a041c9ac8107070e0cfc281932a829b05340b7c59d02ad05360b780b114022a4c083814d020e4114547849b15320cfc25c853106a61b5c372901a82df02c408390452c460cfc25c81df070e140c2988b3926560d4c25f801b0a5e05bc50b8a2b144e28b40a585770dae0f443d0416f967a0d4c00d849b0dca27bc5a140b18686160c0839045187e19e425c85310796041c1a184b9187e14c42c19045016201ec59b816f159219e4097817d111a1fb48f681b5034202e46438c8908ce0ea453383d100e6126c990417d8cf2134421783a9116105be03d86790e46301c8e286cf159204bc217888d0fda06d40618a56816301440839359068612e44f38c3f0a06411411980b1151628045478a93093605bc8878a9a82df0d241b790108163041c1a1823326b212e44f382fb01621df414340b1820e0d0c9ac84b913ce30fc281910f05f6041c1198051187e14c4080906d169e411417d817d09721cbc0b780b1070505be03982fb00a219e4423884b21ee227489a915f02de13e41e394890d9e133431691c9182e1acc386849b0cfa1d845be423380a24d6425c89e7187e146c28186790e5e4a8439182cb238a1b3c5448051143a0bec02882b705722d1210dc59d00850866958927e80cb0194833410b8216212210bc051167d085629782fb1e2a391c47984f9263d084e02881dd160108468958b00841731ac7948b2c841328cc0288a16840f2edc0288b0482d329bc0288a22821312fc2bb80030dae042402c817b02d223a4479888f11164ada101d4d1227108066c88ee7048e3aba0fecadf069a2ab20fbd0a300b107be9cc85a083db551c8d1867d24ad020e1bb808283c354fc92641d1864227d20d7d06d169505fe028817f1601061e8368b4882ff0144a4a8b4482c7010c59b41338aea219208dc0511601042e85195408213148436b857709a5041e3c38218820301445a240f980a22872074c78701bf01445a140d580a22a22066c105021635c2052c1091bed028617e80c30d19020e0288a990b6e2a0a03fc6d706ad01ee037843880b315dc9a94031953645ac54a4005891a122c28085570b69000e2bb86d70a4246d2000c0031bc6000402880051f9a0164018823f049a3dbc8038cfb0c421a7c3568e55201a4014003807b1ce60a5c7d385b90c9a2054a03407b8c12014402b809d08e603a43e187bf1102207416080c9094e0fa432140319f9a000c6f18005006239cc04182a5201a3f340008051000a0a5c1508fa7072e345416182dd1caa20749d5895b0ed6085a018c0591f9a378c0008051000a0404052900d0586208440e90830f5e1efc03d9007042652cc8438f6f0062196403f80d5014101ee02b80050bfa1ab4802847300f603a41f483f1013a400c72a845f257d029608080570002014400286a30d3e401480383f500f61ec441182c280b33f346f1800500b2020e083810d1caa401422c80dc80b3000c02c8de3010603348034059844e3f340018de3000201440028e730202016480380a5201a1aec10984550586208484187af0c8a3dbc018845b00fe395406ac3e9014d02967398fcd0202029402cc227000a1a7c02c900c81a3052c2949260819b3f34126800100a20a5c15082c3072e208412890831ede1dac32c40a59f9a401c126800100a20a64068876b1ede43ac32c408380060964150839680b3095412c8397052a124a001cf891bc6000402880051f9a08cc041900700b24034a8e90bf103a0b0c0838e550006037202ccf891bc6)) (q (ReplayFast.packedGroup 6 0x227c43a8c5503de314432d819118a507be2618af5280a314c0ebc41f0b0e4eec3958568821f011c08781d180a231020e2c04700a2316c0238051033a315a0dcc57303ee168a0cec70f058106462b98b30810b14ec14c84b70b0e0ed4890808508ca1b14098416d808e112a087c04700a215cc22588af11423614087416b80a2314205dca73193502b660d8b2481474d5c64240478036076c87f8565033a05541ad81d721fa4e6418181fb0dee15cc30f80a320ee0d4c81588a11b0a05ac0b682a703de5794279905f015a02eca6b812710c206ec16c81910172172c02280470c863af4af18bda82db076c0aa835b0f264e6418181fb0dee0e541cd80bb024e0654675837529ad05ae52a935714c5006e00d80511592136c4508d8514ae16740f5857321de3104087c9a1180d02ee1c885d880374a7c1ad80bb0b3601443c4816d003606b419b872321de43c41998ead01ba50047ab80b5065e214a00dc0bb06b605b417b82f5054e0ae429484db113e43dc4508d85114622740878789226a15cc0b5858900363ab40da8bd311da1f6c0938c090a66448cab88c14836b1dac3a78f56803716241ad8055003630b44be829503de049c3b88c0882db1e241808265265905ae3c482b909b622846c2857300a20d4c0a0812f12f22e4c7428c2d0d9e214c3aa89a10cf23112087c78906b629940878a55066e43c49968a451d5a03747ab410f8dde1e2438d87610cfa0bdc17a87090c5a1ad433c8a5b134a291205dc10f01760ae453191a32802038c63b8c13093a136c45487cf0ae6030c9f1966502220ad4632806d29622f8a087c0bb0572136c450905b23465004071810f02d631e48c08353182a136c45487cf11423614061823b036a59949ea416ba346038ca00816106160d7c15c84db1146227445090a3113e14a40df857300a21c3c0dc816b02da1274aeb867f12fe25ec3779159069e20fc421883d11560ab440e87310e060af42af416da80230320b5c70f09b622a43e788a12146361444f8875114614a40df857300a2030c11d8289130e1cdc0da854d024e05ac24e966508f6309423c807102da13d461e834f108220a413c8d7a82d744d43f78c690cb6161c0b58c5e8373136c450905b23020d4a087d40106160ae426d88a12146227c87b81bf00a2244c532890f14ba4564942834f0576210a05dc2b90176298c26d88a11b0a227c87b8573189a32140d0871b0dde1d840dc867d09b62284626816103420d7c4519135113e21d42b98127025e0d4c0878be3060208740c6922722720bc416a80e301ee140c63b844308ea161ca908c6e821f47943ed84ef18ca412432d8c7725c631ba05dc1c505720afc15c905d06a60d7c26d889f21ee228429481bf00a2058408780bb049626344c48bd5060208740c69159250a44e4178903105aa04840e840bb85720d7c82e8353021e058426d889f21ee22840df8051024e02ec4c6898917aa0c0410e818d22b24a1489c82f120620b540e8c34f0a06038c07b8843107a110c623881d0b0e12741568c4525ca0af205dc1290e1e136c45090a31b0a227c87b88370a5215cc0d089c513424d3491780bb2b6217c494286470cda22fc84987e1199a33b2087c16109b6228c44e889f21ee15cc0288071021e074429481bf131a26248ac928505fa1f6c1a793231886210c36886d520921a0462341d18e1e136c451889d1142428c44f90f7106e14a42b9858d034227140b7922f2b621bbc94286d105fa191c384862f112e07c40f98312838b0d7c15c84db1146227445090a3113e43dc41b85290ae6295453281a1049648bc128871b2b62049c36783530cca1bbc942867d03a2071451c41d192220a9c1af8529044e0bf43ed870914b218b429981d1045e1adc35a84e103de083c1c8840900710af626d88a90f9e014406284a3123e044403882bc857f136c4508d850ae6313c4d08c1485730ae40d682bf23be43bc46091a2857f0ae48d180e3057e0cdc1aa8a09115e22a43e79401156e2b3c061849d022a0ad43c4932d15610b060fb88ae857f2b5456b88af113e43dc94288a121464564496892b05720c2c0df8051069e50044218acf05770ab43ef42b994122b1c2b993db114236144d08ab6855f15cc92a83ab093e260c1e983d50256111436986d920850ab636a86d10d01043e45487cf114236140618289056a1a2408742118ae20842080c5350201041e24b8106810b0e9c0424299a0a60a6213cc5e9287d094e36f82788197094c06542a98006182a053c45f014d0a9e2f185de8547125c5ec42a18552318214ec4c50aa9021613b8084853309dc657429582ca167a11bc227046d0a4e001948e851315fc4c54287a6ee538c27b42798786038212dc34b04b509d65158b0f069a1bbc4678e81117a15bc5bd80e325a22dd20fecadf03fa1f7454c40ad82aa02b4911427392aa01444ec4271962201445df42639a4a27341c2890d0d3e0ab2130cf791a5e0c3469641f783ee228212ec60d0e42365a128c51d04a1096e1bf884709e241cc87b85430a82519a12cccb300a22e1212bca99297a2c3a128c12f04973bd48f7416f874213040b7423b984233920b5c07302d508be29983bc82d712940b54213a6ae0d4a108cdab1d05082e0178f2a80bf1a641b088cb0f061a6491a836126561bcc2ac805e83a314cc5dd41c99d06) (ReplayFast.packedGroup 6 0x15c01a808b0a6a05948fd819f0986132c18181590a4e3a0c906824b1142337c367812713fa0d142709123032e154c02e8c71066a299202ec1591382472cae282cf0d3a100a02dc05723f64a7c02f8a6480af00d40cf8c45066a295201ac05b00ae017401a81350ae61be41ae816c80b7016c02b8c4c80b7015c02e808b0b0e313c8ac88af068a228402d8d85158e0c0ca3581d280af4a7c02b805d013747f4642405780ba00d4045805723f64a7c02fc2bf15ad017600d8ba100362ebc02e80570115017601a808b0b0e006c3858ba503922a8201aca55011600d429a85270ae601748fe95bf013622846c2858715020d7418192f703a5017600d8a37011600d402bc5350a4e026a01ac035189a00d402b80850116016c94f8c4e80b722bc44f907324d6038c8f58345029643dc45186ef250a19f49138bd505fa27b48c58c4280af2b1c01ac08b006a015c8fe89b700be321202bc067006b02ec26d88a3226a22848518d85113e20dc839911d0342149c21a85730b1a1c549069347049605bc10886d50da200d409480a323fa052c93580cf013a0c4c0f982cd105e20c43cd87bb0f3a2114ae680e700ae017402d86870cce05dc2e286fd0e021862051c08b0a4e02ec12581270b0e483436784e3077e1c541088665268e02e4ad9959502521b4436a858d09b6227c2b9816f0e1610d400d80a303e60b34418895d174a2ea41a3849917621a044e540bb8116006c05d81fd127a017c57e40bb8a4e10d404584cb0e2a56fc906824b042222843688d85269a00d438a88a12146361444f88370342033c08e8312814706842b988af114236140dd90a3113e20dc38a81670421026ea348c8b0495022e00687890036167430f835903ca0e6400683530036167402a8ab7025e0302006c0a3022200340618c12801b044408780bb00362ebc2b983530a3a028c8d28c8502b20c0c2d188a11b0a067c04d89b1136626d445187ef10de4bc4093812b024a003463b869b02a205ac637808b18ca279446682af07ee0fe4a578be281171a6c2589061011613620b5c69b25a212b437480e30f2e4b320a8c4a3094a0dca006c6ef136226d424e80e5001a1c44b218c648223043c0a880a306a614742b985a3114236140d891a50221054608791a500362ec40ce8352822314742b985a302222282006c4a5113e21d483995852596039498c84270e220544389800d0db21b4c340410f8146006c2b9810f189a2ebc8fe8c85026a0d7437c8c1d2b89043e109816b014615cc1ac810f026a1be40b6d5c525261a74623410f8426043c1a9416b86a614742b985a31142428c00d80852c5a48ba05dc3530a3a028c05d902b02d62b544508d8503622ada0b5c8a3226a22846c2889f20e6067c097814b24d658dcb2640bb80360d4c550962d12f1028e051861f01460d4c00d859d141204bc3c480c081470d4c0518a631d06228405d91a514c905161a8876c822302ec60a40a381462952087d02b1142313405d8c4e818305040f28e848177428c2b98e7a81470304051877f0175028e0608353253e47f405140c1803628c205dd1fd14c9021600d8ba080cf2ebc00dc01b021e2904087857302da02140f8849d0b4a227c43a81ed03e2043c0338085026a06b426180470b36014420f84210ad2161c629408582da043c0d6801b00ce14d405d80470b3601444ee81f7195622bc2c48723065e127444f88a1083e21d443781d7193e021465280c507fe0ea426e812717d1019e03391f70176011c1244067803607dc060810f03ee22bc44f8875008e01447f0816d0b3a283c071872906da04440338ca7094610840f64111915e22a43e788a3113a228482d889f10ea149c0fb80470036014446493f902d6049c62d83a9093a333c984870305ea18b41278bd72b563144b25854b037102ee00d81550b3615cc08781ad017614ec088814503de1c8c4b58589065e555c20f81c52b92128c06288a110de11141d484dd02722f320e2c10f017604440a281ef12d6011c028801b035a4a444e7859b0b121c8c29d885b065e15ccb22904906d6301c11580e3179602d465083330186448c24e83bb13e24f8a0a2c111003602ec087875f008e014448c81c50b12555c4b58cbb12322722088c01b021e29040b6801b017614ec08780470ae601440a28ca700ce1274ae480c52c8a227c45088a9180e038c43a886f0f9e247c08882b500da083c5f8414582da40ac450886f113e21d40878145003602ec29d80470ae60144b228c0701c6030c62984a3123e1c4415a806d18aa2f5c107c64105450516087801b148210d4033816d2056227c87b81ef021e22a43e788750176006c0238051041e591460380e30186045415a867918aa2f5c947867d0289083e023849d02d507de02380511322071205dc10f0036290405d416b80a2315205dc16d00a2011c08780bb180e15cc2d280c300365914071889f10ea22846c281f102d6458ca0241f180a2011c62a41ef821e1d7c02381c506d60d0ca8941d7aaaa59120e2c04700a231740b68047003605542cd8051038a14d408781ad2c8a29040718081179607bc65488af093a227c45088a910ea21bc3e781d7193a196c65180c524860ffc08883cf075201b419d841912e613820ebc4c315ea50140eb8ca283df006cb228a4101022f2c07181ad0a6a011c2cd80511d06))) (q (q (ReplayFast.packedGroup 6 0x6fc1a085710cca0544479911d00724e9c04e403982c20d6c2cd90ff0732056c2b386af0d421aac9bb81310f32162c06e8501093a00e43748b1a80bb1cbc02f40498e5e00041a08035253e15c401d81bf06b60e5404e8b350a5251a48f786cf1142428c0a8866509ee0f6406e802d015602a42c3944d149255ba01dc72f000200d494f809a80031cbc2ce83510076011c87786f7234600048f9804906020a0ca54805d02da05ac14b846c80bb0c048f98351253e15c4397859d072201f428d853329ae11b48f782d104aa22840b790a30b0e054433293cc809347cc8d186f721de0d443319089183e430c1068533002605bc2c3804908da0e4c1c686b5053e05aa024d1a3054a1adca0084bc800300ec8d1816106a20474a8980010602050c996828312c61abc35086ab0ed2099c1368199052e4ffc9bb4001823a00ec8d190ef0b3a01241c98f57121a0002024c03b0506047487791a30dee011c1a8929f038a017427b83d925de0a5c024846d0471047601d90ef06a20e341c880f1007643bc1c682830722468c0d686f7008e166c1a8929f098607142c3805d033a055ca6b846d063a0a942b4844d0d7101762b8872f0cca4f040a8912111e6052c920403b86a200ec180811d00ba1cbca51807c82a356c45a2411d86a200ec180816700760c040a8803b06020d441cd811d0729015e02b81139a12044c1c283210632535c098416da3e600ac2ac816c82a747cc6a3863d08da408c0a9416b865a4ed4168817682cf4cb4078c4a901e105461a8839100ae258a017c2c70602054401794470a16435431e8e1a82a30d44180839b26d21aac0228638823b015c0b3405d80760c041a8872f02b214d45cb805d023a47cca5484e117820fea08ec05d06a200ec1808159172e1cbc047932d02d61cbc0a880dd01e30b1c12e408f860205640a181fb0722023c27b80dd036205d2047c5350d5e1a8435593c10ed209b40cc808f03024b4c270405d86a200ec18081590a6a0e6c1ca819525d201740c180779a86161c174831911a9017602b81130ffe0e1202bc6ab0c7d00ee1a8929f0ae2167407882f5060604745898a890a5247bc451889d00ae00ec1c9838d1ede3b3c000403b96262a2401d86631d9e14cc02e91ab1b3d017603b8b38807715c417a8b13151214a48f788a3113a015c01d8ebe80af14a45a28b010dde015c123870880770bd41c7805d007602b202ec6ab0ae22c4c544805d00da06e208ec59d03ca02b42618571023a198c84490c30a36012c9e491ef0b0e22848518c2118e256c414894cd1c1d047605681c90732343c75f8281051e0a3476e8f2b023a387418f8321217a135c3a141c9815a0e3c759828f1e0e047435584368373015c580415389ba13842ad85ff273904760e48be481e30d4494f80f1037214d408e866302a6071606e81c502ae19945a281c98e1e08420e2c0dd072213dc9bb86af0d56287401f8297046e2c4a0a9c0f1037204740a941b98b3a07945898a1d15120bf415a8ede823b03c41a88159172e0474397858703a606040fd81b1018205d41c8824316250476397813681e3167408e80dd01e207941a8839b072a235418c815d2342535c1748663052e044c33286af0d56123475e828a81e304740a985350cc60d440ac8b97197603740fd872f01e20e5c0ab825d07760c6432b82e90cf61734303827b0442471c27040f18a6a198c65d80dd06a21cbc1c884f726ee199435786ab27821a8432b87690cf653d4303855909c204ec0c080390b62088415880f10515054e29a866301ba1cbc0a2d2e902b206541a88145072a235408983190cae1abc8d082e90cf6545c694411d86a207ec397859d023a07940ac8b9702a606c69e381b082a7161c1a881d3024e05645cb8277018205d41c8815102ae02e406b8be9085a124439c815308c505460ac8b97278e14d40fd819927821bec087831702a2117c6a4417584ee05d40d0c4f7146a0f620bad3c70a6a05640fd84c303324f0437d8cad021e0bc4982845f19c504762c3929f06a21cbc09b81750a0a144428a85170cc604741f681a1076a12dc20a41a18e5e4bd43678d4b00ba25b45f241758e5e0d4409b8395172e161c0fd821f0342535c4f08663088606640ba81128343161c168831906360c74485806b03320efc1c290c302dd04de1a881fb02b214d409b93c7172e06840d8c37d278244820d0c35102b22e5c974819503f64bacb0386fb14920664089419da3460d6c0ab80dd06f24bba0bbd4d102dd05c64348b8c82df4f24482416da30a53442708bc102e101f68f9820300fa13820b5c4a902ad00ae8f9802a82cf0b1c1c2415d8632469a0abc261072d05461768317063a04c412e414b8a52149454741358bca01ac13e80dd04b904ae09d95488253010c5a041258e8a183a08ed3b727720574176411182ae2d02087c5870c1d02f60098027024202f2073c4330551033e5a2801b1905030629a9087034a531430740bb8dae259a051c2751709026e04d8b34813b2c040ed8a8880bf017c04dc571168a233c58040858efe010a038c01b0085019e2ce815e80bf095c5c2405d840201746c6824d1d7101761008241047e366a02dc07100af14a40a587a9274d00d602b803500cd015e02b8035253e026a02bcc4d006b016c02b80350036149c5d389c51461016e042805780b6) (ReplayFast.packedGroup 6 0xf341818305005600bc0068bd319c61a54054936a806b0f342c4803517a6338c6b280a7024900d62c48ccb0cf2234a017c55d0b2a35743ac86c117a6332c68e81890d6218d45938b2f16561264682402b860a0f3437d800d02b214d4261921f0c3a14641f2802b005e13dc5e98095115900be015800d060a130c29a8159243e187437d8519005e188c01a873b0d6900d6015800d098614d40ac861d0df614641f286230bae17542c4902510ce00a409c84dd08ae1ada015c00d060a130c29a8159243e187437d851907ca00bc2eb85d50b121cfc01580a7204a464c26e402b801a0c14261853502b2487c30e802f0e7e0f342c486790056234c238402f879a171c2c484df0c1e06148a388ad17a619e40d0402d8a1a1bec90d402b8a6a130c0ac8cad016a1bec2eb85d5243e14642b4924507ca02cc8c9400d805604ec2c4955702b214d401c830509be0c0c0d293ad04ee00343a287870ef613dc017400d8056162429a81a5275a1cbc0068f570595003600a801704ee04ec12984df005600d42c495570986056429a8039060a00340bc8303034a4eb4882802c806b1c740a7402d805a334a017cc070d822f4c5978b29166600bc593402d805a2c4c5a08b4516762cdc59c802f8ade127cb1c402d80a224fc72a80c917dd00ae09d84df0e9a1d1c12985892aae056429a8039060a003436e8017002a130c0bc8790801b04ec26f86cf0b12056401c830506060bd429a81a5275a555c13b802d0e8e1d34006802a805b04ec26f86cf0b1214d40d293ad2aae09dc671802b8b2e16642ca86c105b62ca45998b2f0ade1bbc86f400d9a4237b46734001800200ac0068301005a00d45f180ad18260ad4515402d805616743bf802d005e006c091402f964600b6015800d060200b46b480ac805b1e24045858919a205240da400d85ee00ec0158341000200bc1ad8c13001a087489c802d031a11b48f98048805f00bc000802b006a2d4c1a08257170a0d748a0403b805600d4000802f15322c7c1a08c1305fa28ac15a8fb6805f076494f8001005600d40518b52801b00345a1402b86a200ac017833721e21e24996803b066e3ab406e872306a20ddc2ce83991eae4ef40f28a1b10a62ca4199859b23460cbc2518041200900ee30f802f805600045a1402b8002167400d802b03ca00bc3c28c12805f006c2ce802b03ca1e1400d859d005607941a88001005e15cc00d839505ea0c045f18a6315aa016c5d7402f8056006c2ce81e501160d4401d8301073600bc02b403b800200ec60d8be3056a298a01dc01b0b3a0794045835100020e6c5f1803b0cc6017460f85030a0a0c5ca23403b9d7a1aac089402b80020c0c01582f7182500ae181802b0f124a52015c351060605645cb808b0a6a0594000803b008e4cb41ca808f23e6054c01594a9021e4ed45e084e101ba064c9b481270302047c14b8be91c9635e472880791bf1011e04585350cc600ec1a8830302b22e5c65d8001072e011c2a985590ab6161c098819309ee1abc9e086a10d56194c3b4867b0c0e1384093813b003616c4110823705622e2c071882c808f00ec1a883030002022c29a866302b2368401c81a129ea2e5c0fd821f05421794977827d13f500ee0008351060605645cb808b0a6a011c01d839100be47cca54810f178213840c99369024e56d49998be880bf0e44181835101e100ee045853506060d44974803b00ee00aa01dc3030075011e04580010a6a198c023839100be154c2ac85870262064c5318be300c70ad4721405f82b20c0c1a8821f172e07ec0458535003636840e9813503021dbc121867d0d36290c5c581c317fd011e29a8663060604dc06e814480770d4410e913928961ddc18c8262807314d40954001a53e00041a9872f001a40ac45090a30dae56845a2402da65a1ddc25486ab09ed00063978001005a00d4591402d80022c8c0168301000200e41a888af114236140b88127294644e4169872f224a00ea016c00100722f4c01691f30cc63b3c84485472186138c29a85330096161c5918c0b0b3a079455d8a448073011c591402d807200045e9859d005a0c0c0f2830306a202b47638eb31a020b741728241047e46147828d95031e0fb2016c00116460d442ce839503ca05645cb85350e5e00ec01693ba8077302c0c88a44807300045e98b23098600e40568303071a0e3c6878ebf217a07fc120809905c60b947928533242500e60008bd306a2167401c88af03ca536c52288a107363af47588edf1b0a1ac411f81711dee364c09384a30132196c605403986a207ec0008bd309861cbc2ce81590a6a32ec5cb80390722090c0c081d32776154c2ab855b01ba04fc01d94fb07761b8c2ff85c321da1ad4031815d054a1a6c05b95e9097900ee27083a9148a2f7460540398a6a05640ca802d824e05c46c288a11d05000694f85710e5e000401a8341005a47cc01c8301007606fc1ad839503b6027459a85290b46228485194ad02a2199402e828516764204076405d83160372024c12129a2138201cc02d00021cbc1a09089183e07540258284805b0004397803506824a7c2b8802d060200ec0df835b072a027429485a31142428c0a8866512c500b63978001068200e427b83d901ba00b405580a90b0e513413f8a4907825354271403980921cbc0008035253e28741818b3500ba)) (q (ReplayFast.packedGroup 6 0xa6c01e85d1038e4a2432185150a26097c178403789661a6c04d829b01ea02bc001827d00ee020401b867b0f0e306439185852a721d5c280906f155100de259869b0136000c0fc80370aae156c3498056806f00bc34d84b30d6e349435c878d0f0e03d403b827d01360a6c00181f9014a30d4a6880850006013c02993c9006e001c52f40a581ee03d434d84b30d26520424380790c86140428a805f04be16d4027819703c5026e30480a6810b42ec9b480a6810307e437485830a9210a428383e10c12119400b8053013501de0fc804b1b66017c2c18077010242640424093891a122c280933a80cb34d4066406180c20864049406180c2019204ac10501fe35da044c10301510156736810d014900ae09c8028803b00ac001801d00aa00ac0018783022101560158003005e01545a0933f02bd00ae0158001011200040158b370056000452b8573033e22bc4508d850376030c0174089815a00b600d8b3680570ddc1a1802b00a20ddc0018089012a033c83680ab005e0dac50e83d7056e038c07b8383005a2cf204ad1f7011300ac02880ad2aba46645a2402b81660be417a8051162605840158173168900ae0598051143a058417c8b1305f62a240df82f506ee008405b80ab05060d9c8d1814301c600bc1a182b70e4657b4015806b043a44e431e82d104d6022404a40b7837e01441a487d72b5215bc24e802b07fa2cf2059c2f905f601440568a89162602cc05b8a1c81670d2c05940b780a20ddc00181e923a62ce49fa88a910a20dfc05ac2b7005d02ce17c82fb00a22a2458987d1168902b6056800300022eb2056c11b174502ae0e88b34815334d473680fb1c7d029e30186b6814706f4017409d82c2487a01ed4b9055500de745803d05223a6480084cd2011005e00b803680d7005c035409b802e275a04ac0171799024600b8198811f005c96b408b802e16c2042c0172b11020600b83b680fb005c8a94079802e549a03bc01707b5017e00b879480af005c8a84049802e1792014c017005100ae59d801b174d009e5dc8051160d00960fc81f526ee00ba011c3d9005d008601580170bba00940118027071e005401085cf0bc20e241124027804e005401080d6804f07d401781f904b9008e01781f903ea005401080d726ed007662c80511681005e00e8081010a54e4024805f002e021400e85890746137429a8057074e02042cb8741065e1d1c047802f0046052419c4023a77a082a00bc05f0092007404780170046414c06c8081010a54e401385cd027a00bc85d807712d60cdc0f48bf880ef007402b8741010a16240408597067257740d9405f874e007404280810b2e012402b8741065e162418f82a70365012600b8023003a414c06c8081074e0e942e6802f257642ec02486af1ead015e042801d0b120e8c00b80270ca2038200ec095003a276c0288956803b00740288944803b007404a805f04e6149c03b805713a225244e289be803b0204a6c809500be02043c7801d1482017c04a8077002e008c02b80d903d2387403c89d1018a252203cc051017e250200ec05f012a1e3c03b80570102005c1d3801d00f207aca40809300fa1d2202fc095010a02041d383a51c2a022c259880729ee03dc0f1405780ae017c04d809504e602149e380790a5e02041d28459296e024433e80e3013a255c8f7889f21ee4a1434e8958813b014400d80d112c1026e042858701020e8c5264095812a00042ed85cd0cf64fac4d780850746000c97f805c812b005c01180d700bf021404083a3074e161c02f408f810a162404085970746005c1d384c50e9a498c30795c709c5022e0429537010102164a280511326251402b808b135d015e04084b300ad01f602894f1129501e64998051124d01de48480511235017e256846480bb13dc017405b850a00ba02bc69b0ed101260d0802e808f3fac0174041885642cc231402d893a00b201dc37f108e41cc87b81e0805f00bc5918051180e02140178b2302be2c8c028929f180d00be5918051005d00d694b83de805f0004603402d908e213c43a911d285d00ae4c880511285003629a84c302b21bec2eb85d50b8e00342c4802b005e0c0c016921f0c3a146431183e5006a137c3078139228e00a421694b30bae17542c484c30e7a15a43ca8338806b056426185350df600b428c86230c3a00ac3a3874d0d6900b62c4802f060a030401586110e5e00d43a3874d005a00ec30d8d6d1aae34846958d6f0bea191c14782290cd60c9c84a403b9ada355c6908d2b1ad617a4147822d19ae0624687402d8c4a188401640358b1200bc18280c10056137c2288185006a1d2c68740358c22088c6788cf31992343468485f9045900be111802b0006056437d85d305e20bbc18a94eb22c20e1c017859b03d100be01586fb02b20bc42e982ef062a53ac26f87470a6a162426e84c3001a487c30e8519248a188ca59402b8df6174c2e8800d02b214d426183cd0056088c17882ef005e487c30e85190b860f9401a83231b6900d62eb85d50a6a1624261937707b2029c30784dd0e7e04e48a6402f8df6056411182ef05e234440178bd30c6e170a017cce31aba1a5419190f28057088c1828303079a14d42618159195a175c2ea85d30ba21624015802f006a00ec6658d1d030a103426e403b8b1217442e985d50bae14d42618159195a) (q (ReplayFast.packedGroup 6 0x2400792ef039a072c0e7801714a6160c0018595004a001c0d093770cee19cc14b80af053e538c07982050992008c2d786ab04d24a9c1688c35013a01f2011c003004a160c25c90450d76460c31b8c3505ae0242003c009001e4bbc0e78a530972000c00392a701964114011800f09720a7c0424023a98e016a007c4b90006010400481cf001e000c008804b00464ddc48695350d3e52d2025c00914a600a2020c04b00bd008e02d934f0045003e00481cb039e01540088297053e00540e6801714a6160c25c80030b2a00a4007890d269e0134a9a86370c7a015c13f94e3053a0102007c00914a600a400a80110972000c00786bb0d7218dc31e805729c5003e25c8003001e017e0228006801f039c004802b14a605043728029001e000c27b88d70d563f84a9a808d00a20adc958800305263a2c02740178012294c2c184b90a62419400b93ad078244140d2802911ee54d200bc4c30012160c001859525de005c02f937725fe113c02d405f898616542b48003210203cc61d808a802f4bbc25c800914a6160c001856301d6119433b8673076a4a9c02f80af04fe0cac49b801680bf001c9bb405587fa0022015c1df2c450026015800900aa00bc25c80052b1610a42c1800300c2119402f937680c310a425c958b000a018499a8539114a160c00192ef121a013402584630f321aac06940618a7222942c180030d422934011805f83064262015c05f0012562c2c1802b154a108c103402b80be0024ac5952f0b0612e4073802f00c2108c0158a8f15d201fc5754061805e0024ac5952f01ce167402c806100862d5a030c05101b62db202fc00902ca01560a6878d0d36078c78640538852160c030403b8dde1c3c2c8852d021100260048019aa5e039c033400980aa2c0459b952f168a0064072834b001202d401d4019aa5e039c0338b3c8013160c0738009003208d2004c00900aa039c02c84b503c6037c029405996d6014464e40558b06006621180188013002402a801901ce08ca02ac58301ce108c1194009893654bc25c80e7000603940048051170a50b41a58b5306ca3fda004c00900a7160c21180e716c254bc10d400981ce000c25c800907d20064041817c8033000c3c6958100510026072849b07d201cc0048019282239c2027cb7909362da201cc71505f6016410a88f5021a473201bc43b023500a6001802f00522a2458982fd006e0c2459b82b31f6d00de073802916862a242c184b90f1a0b9c0159065143a026436b86e5016237ca015c78d02f500a601785830972039c00180290f1a588c173906503be0504372806f013200ac01b812f14122ac456586d700ea378201bc6d71d3500ae5d78be315aa0284531402981ce1674014853112ee010a014c6e5028201440378fe1061224d47498087166d009eb2e853d11090016259869b006e122c3308431000a1a4413f400580720144580869b006e4cd434b840b09660014246848b0aae10c40498787004e00e4014802b00a24e44036841f079e000c59d8051009e2db45b4834b28f9013e028804f145a2e04250852b07564144473404f807e014c52f402b806e102c34d9335004e1a5c25980050916155c0498787007200a4938805100062dd45b592b5145612847fe4029820200ac0144039804e12cc34d803701261e343c380050916107c2ab848d07c60f3c280933508161a5c01c8b5916c62d5c5b086ef009e2c0c02984390202025c54691ad2a9a2d1a029c52b0dde1c3c2c8857b097e239c44190f71126223c0e0924e809f12cc494403d8aca488201cc697043500ae02882f9023600ac5478a9b153214ac318870f035100ae028918d16da27b4425812d005d00a608d805115120144a7e949716aa5534590402789661a6c01b80930f1a1e1c002848b086215942ab848d07c64cd4205869703f200a401382f50072014c0278a3d17da2fbc01e852b001201cc55981dd259a00ac5c4812728a62fc40cf93e080a70144589403985f20bd40fc804f00d248840f18055259a00ac093901f009229dc53a8a5f0dde18c405d4027805212cc34d803701261e343c3848b0aca4cd42058697004e4884027805500722fd45f98bef00a62e2202ac2071932327c0298c9c8073314c01c8a3314ee29d4029c19f0e1e503c017404f94422d645ab8b15007301d44ea402780a212cc34d803701261e343c393350d2e03740278345197e00bc013823306962e12013c0512abe09c410480270e1e042a015c515259a00e4015404f805212cc34d803701261e343c3840b0d2e01240b48a19145a28ac29586310e1e2362014c4b30d3600dc2458431091a0f8c289850103f2014c10e83052a8a02f4a25804f005101260248009012a01946c0405389661a6c01b80930f1a001424585652442078a024c08900a900f65f684a117dd00de01b802f0092195c34d80f7052e0a6c07a80af000600f433a86770c0a181c2fe80dd11ae51b49a092170f1a3f8415b8ee10b56078c02884b30a7244c42da892316262cec59c84a109d9012600184f70342037402691f4807b000c13f803d0f0e1e3402480dd0cf613da024c27f096607e437485831e1a10a428983e103c601e400b80490652017c36682770dc900f6259800320ca12bc04f86b90d7619ec391858504de4fdc996883a806f12cc34d80af006e538c35b809b052e) (ReplayFast.packedGroup 6 0x300021e3400e929f2b0200240038003005e03743c6821b16762c4c06380628003000c000929f0251000e0178003000a314c0038c59166e22bc4508d850012006c5d1819f046100160018005001631643c081628017000c005802d1745002e0018b3710f20022002c003166e001462c801b03d20074785400580062cdc004800718a6031400284b30d3641942578c5718a2120c2508244800b000c62a80050006001c6298009092e2cdc00e91650976160462b8c291746002c0a080871d2d00160018c55000e314c59b801d18a2003429c800f174613540ee858118ae00142418f00801f0f440048003145e1a94342806d00ea049c0a3954317ad00360018c5118aa2cdc004800718a603145648073026603bc62b40098006295c50e929f0002010a001c48500a22d140048b0100420ddc00180ab034e00345a089c3119e43ec2b7856d16862cec59f8425285a2a240718299167212649688b3c801b01440048b0106ee001c07c8011001a2cec59c826f0b762cf2001c05100122c045a2834b06ee000c5a0800701f22cec006826f022e041c59e400d81f201440088b39000e2cec25080091602003c1a5801d168605fc59e84b32009000e0288b45001201440018a8916020d2c010801d0026227c8158b3f002e0054071800d23de139c274926c802f40ac59f801722b22d0a00bc021003a1c8c3ad89390dc100560288013113e40ac59f80031512008400e8015001b2d0c391875b27b615bc49c800d00d62cea00ac05100122c048f78525167246f459e95971439004e0288009160256e43b280e30cfa55340178b130566096a001c05100122c041a5801d06ee059400181e72a45000e0048377001e21ac001400f80a2003cab2400980a200242428b4480130dbc00e805100122d040088007001e03e459c81191512000c0d18996801301440048b3d002a28742ce8377093a07ac8778012802b16743af805100122cf41bb8015143a127400c878f2346038c00e81ad06de01440048b3d093a05840108723271e00bc00b82d1056e2ceca15808f237619e445482770f9e41bc08a80b900b900661bb8012802b014400a8a1c802f468c4ba802e802b00740514013ab5202aa004c36f00a206dc5a2800900262d02004c00f02320022009c05120922ce450e93f5113e43dc1bb940128f202aa008c00f10aa005a004c00f096641940014005878a433c970805c8007005c07c800f00a2001c0018011096600140048a9515222a3c1d584a1048a405c05c83c50049002600884b3001e01441bb8007002600540048b74802b03e400284b3002e003c0288377000e000c00a8b6b001300241b1401580e612846f896510f9200ba009c011001e00dc004c4b301ee0022008c01701f2014400380190022004c00a8b65007631aa00ac0511672014437782fb23522cfa009ca9515222a3c1d5851f002a239a008c01901f201441bb80070022078c00980831522007c5414013802e03e4028800700262d942a28b068027005c07c800f00a20ddc003801316d6081c00fc1170696041a009c4971e3e0144a7892a50dce0bcc78d40118032005c0078051000e000c009801f00222a445478ad11531004607c801700a20ddc00382fb004601645ba8b5300e600441bd402385f6005c0078051000e000c6d181af01f20bec0078051030e0eac03980111fb1007e0288a952c322d3a009c051035a004c5bf8a950a5e0bec00f4013802e03e40078051000e000c0118a91151e2a646d183ab0025008e29181ad00a20bec5a1801f8dde03e400780070006161408b872301ba0adc3ab86cf0f4e0d14198906f1ead00660288b3c802f014400c801f0046005c5bc88eb1525009686780468047003c9c181dd003e00648b2856b0aae52040288b791a2e2c2200fc00f097603e40038003200a125c11e4019801e12ec8ec80f900a2001c0018b75002e2dec24b9004802f003c37f401591123c744448871110621d41d585752a5203ec57a4013805e0adc7ec401190c603f4099400f8022003c02880e90af6004c00a82170dae2cd400b8deb1601005e29c81dd02aa204c1a28026802b004429c80070b0200542da86af0976005c09d802f000633d40d0401780064404498909b00b9005607c80e900220774017805101b62c02009c00f01d21c3ca3c88fb2146550401740118f0e01445a1800f01aa0bec3878051143a042c017400f80a2001c59d40098d36024a003c00700322872003d52f001200ac529800f000e01c45464007801e001c25a84b9100e039ca9780090056294c03d801100b22d5c9438c9e8023201c03d84b5000601cc7818d950936014c5ad8235250e32aa007c051000e4bf428284b50972201c073952f001200ac5298003225e00440098a9b15160d24007401380a23c0c1fe804f00a223ac01c8b548023014412c8a992c322d4a007c0510061001e00780070012294c25c8003007e066c019400f800e00242c184b9000614dc822802f002e007c008801500260ee4275800f07be104c2b28453008a1454b0a8286803f001c00484b90006007c06b803e803f06ac910400f8022003a00bc02f208a001c00485830972000c32086ab002e50640d0803d09d5005e00f8048801f00540098034800f00bc0048a530052)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33505 : (runProg 6 (evenMask 217) (s33505,get4 s33505 0) p33505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4437 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [33, 51] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h26 h30 h60 h64 h72 h78 h86 h87 h88 h90 h91 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3493,(R Z7778 u30 30),(R u1 Z3 1)⟩,⟨(R Z904 u26 26),(R (R Z4733 u72 72) u78 78),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1866,Z5403,Z1866,Z1866⟩,⟨(R u113 Z2551 113),(R Z6901 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z167,Z3696,Z167,Z167⟩,⟨Z1096,(R Z4903 u72 72),Z1096,Z1096⟩,⟨Z2029,(R (R Z5645 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2804,(R Z7184 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,⟨(R u91 Z1444 91),(R (R (R Z5060 u26 26) u78 78) u90 90),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2228 107),(R (R Z6260 u16 16) u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 Z3067 60),(R (R Z7363 u16 16) u30 30),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z602,(R (R (R Z4320 u26 26) u86 86) u90 90),Z602,Z602⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5182 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),(R Z6736 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u120 Z3298 120),(R Z7507 u88 88),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3547,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4758 u72 72) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨(R u45 Z1892 45),(R Z5462 u86 86),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R Z6934 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3759,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1191 87),(R (R Z4924 u26 26) u90 90),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2062,Z5761,Z2062,Z2062⟩,⟨(R u120 Z2868 120),Z7272,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4032 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1501,(R Z5087 u78 78),Z1501,Z1501⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6348 u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3139 109),(R Z7388 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4445 u26 26) u90 90),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5236 u26 26) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2457 u16 16),Z6779,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,(R Z7596 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1002,(R Z4793 u72 72),Z1002,Z1002⟩,⟨Z1962,(R (R Z5598 u26 26) u90 90),Z1962,Z1962⟩,⟨(R u120 Z2673 120),(R Z6978 u88 88),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z258,Z3811,Z258,Z258⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4961 u86 86),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5855,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u49 Z2908 49),(R Z7307 u16 16),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4124 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z5122 u26 26) u78 78) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90),(R (R (R Z1570 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2300 45),Z6434,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3191,Z7415,Z3191,Z3191⟩⟩,⟨⟨Z736,Z4520,Z736,Z736⟩,⟨Z1775,Z5279,Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z6818 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3388,(R (R Z7651 u64 64) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3649,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R (R (R Z4833 u26 26) u72 72) u90 90),Z1031,Z1031⟩,⟨Z1989,(R (R Z5619 u26 26) u90 90),Z1989,Z1989⟩,⟨(R u113 Z2726 113),(R Z7033 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),Z3862,(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R u91 Z1391 91),Z5011,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2205,(R Z6065 u30 30),Z2205,Z2205⟩,⟨(R Z2993 u124 124),(R (R (R Z7334 u16 16) u30 30) u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4216,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1607 87),(R Z5155 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2324 109),(R (R Z6598 u30 30) u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3232 u64 64),Z7448,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z822,Z4592,Z822,Z822⟩,⟨(R u107 Z1827 107),(R (R Z5347 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R Z6854 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3439,(R Z7680 u88 88),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R Z7792 u30 30),(R u1 Z9 1)⟩,⟨(R Z908 u26 26),(R (R (R Z4738 u26 26) u72 72) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1876,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1876,Z1876⟩,⟨(R u113 Z2555 113),(R Z6918 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z181,Z3712,Z181,Z181⟩,⟨Z1102,(R (R (R Z4908 u26 26) u78 78) u90 90),Z1102,Z1102⟩,⟨Z2044,Z5710,Z2044,Z2044⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z7228 u88 88),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z366,(R (R Z3980 u72 72) u78 78),Z366,Z366⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5066 u78 78),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2233 107),(R Z6280 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7368 u16 16) u30 30),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z608,(R (R Z4425 u26 26) u90 90),Z608,Z608⟩,⟨Z1655,Z5198,Z1655,Z1655⟩,⟨(R u109 Z2361 109),Z6758,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u120 Z3305 120),(R (R Z7538 u30 30) u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z990,(R (R Z4763 u72 72) u78 78),Z990,Z990⟩,⟨(R u109 Z1918 109),(R Z5476 u86 86),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2617 113),Z6942,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4931,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2076,Z5772,Z2076,Z2076⟩,⟨(R u120 Z2874 120),(R Z7292 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z460,Z4056,Z460,Z460⟩,⟨Z1509,(R (R Z5094 u78 78) u86 86),Z1509,Z1509⟩,⟨(R u43 Z2249 43),Z6384,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3147 109),(R Z7393 u16 16),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4449 u26 26) u90 90),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1731,(R (R Z5240 u26 26) u90 90),Z1731,Z1731⟩,⟨Z2476,Z6785,Z2476,Z2476⟩,⟨Z3339,Z7608,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3615,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,(R (R Z4803 u72 72) u86 86),Z1006,Z1006⟩,⟨Z1968,(R (R Z5602 u26 26) u90 90),Z1968,Z1968⟩,⟨(R u49 Z2687 49),(R Z7000 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z4981 u26 26) u90 90),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5968 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7316 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4152 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1576,(R Z5139 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2308 45),(R Z6448 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3198,(R Z7424 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R Z749 u16 16),Z4548,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1780,Z5297,Z1780,Z1780⟩,⟨(R u113 Z2507 113),(R Z6822 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,(R (R Z7656 u30 30) u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1038 u88 88),(R Z4851 u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1993,(R (R Z5625 u26 26) u90 90),Z1993,Z1993⟩,⟨Z2754,(R Z7066 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R Z323 u23 23),Z3873,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u91 Z1407 91),Z5027,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2214 43),Z6118,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R Z7339 u16 16) u88 88),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z568,Z4236,Z568,Z568⟩,⟨(R u91 Z1611 91),(R Z5159 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2328 109),Z6633,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,(R Z7456 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4620,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1837,Z5371,Z1837,Z1837⟩,⟨(R u49 Z2523 49),Z6869,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R (R Z7704 u30 30) u64 64),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R Z7807 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4746 u72 72),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1883,(R (R (R Z5438 u26 26) u86 86) u90 90),Z1883,Z1883⟩,⟨Z2575,(R Z6924 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R Z188 u72 72),Z3719,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1111,(R Z4913 u78 78),Z1111,Z1111⟩,⟨Z2049,Z5738,Z2049,Z2049⟩,⟨(R u120 Z2818 120),Z7253,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z3998 u26 26) u72 72) u90 90),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5072 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2237 107),Z6296,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3111 45),(R Z7373 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z612,(R (R Z4430 u26 26) u90 90),Z612,Z612⟩,⟨Z1667,(R Z5212 u86 86),Z1667,Z1667⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6767 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3317,(R (R Z7569 u30 30) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3561,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z994,(R (R (R Z4771 u26 26) u72 72) u90 90),Z994,Z994⟩,⟨(R u109 Z1931 109),(R Z5486 u86 86),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2648 60),(R Z6962 u30 30),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4939 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2081 120),Z5778,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2883 120),(R Z7297 u16 16),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z477,Z4080,Z477,Z477⟩,⟨Z1515,(R (R Z5100 u78 78) u86 86),Z1515,Z1515⟩,⟨(R u107 Z2269 107),Z6410,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3179 u64 64),Z7401,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4461 u26 26) u90 90),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1755,(R (R Z5246 u26 26) u90 90),Z1755,Z1755⟩,⟨Z2481,(R Z6792 u64 64),Z2481,Z2481⟩,⟨Z3357,Z7628,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1017,(R (R Z4811 u72 72) u86 86),Z1017,Z1017⟩,⟨Z1976,(R (R Z5608 u26 26) u90 90),Z1976,Z1976⟩,⟨(R u113 Z2708 113),(R Z7005 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z271,Z3830,Z271,Z271⟩,⟨(R u91 Z1292 91),(R (R Z4985 u26 26) u90 90),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2177,(R Z5984 u88 88),Z2177,Z2177⟩,⟨(R u60 Z2947 60),(R Z7322 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4168 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1599 91),(R Z5143 u78 78),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2312 45),(R Z6464 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3204,(R Z7429 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z772,Z4560,Z772,Z772⟩,⟨(R u43 Z1789 43),Z5305,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2511 113),Z6833,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3412,(R Z7663 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z158,Z3675,Z158,Z158⟩,⟨(R Z1063 u23 23),(R Z4860 u72 72),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2002,(R (R Z5631 u26 26) u90 90),Z2002,Z2002⟩,⟨(R u120 Z2762 120),(R Z7139 u30 30),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u87 Z342 87),Z3877,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u91 Z1411 91),Z5040,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2219 43),(R Z6236 u16 16),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7343 u16 16),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4264 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5166 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2332 45),Z6713,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3258,Z7463,Z3258,Z3258⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4644,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1850,Z5376,Z1850,Z1850⟩,⟨(R u49 Z2527 49),(R Z6873 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R (R Z7740 u30 30) u64 64),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R Z7832 u64 64),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R (R Z4752 u72 72) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1887,(R Z5456 u86 86),Z1887,Z1887⟩,⟨Z2600,(R Z6928 u16 16),Z2600,Z2600⟩⟩,⟨⟨(R Z192 u72 72),Z3735,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1187 87),(R Z4919 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2054,Z5753,Z2054,Z2054⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7261 u30 30),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4010 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1497,(R Z5080 u78 78),Z1497,Z1497⟩,⟨(R u107 Z2241 107),Z6318,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3119 45),(R Z7381 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z616,(R (R Z4437 u26 26) u90 90),Z616,Z616⟩,⟨(R Z1675 u88 88),(R Z5216 u86 86),(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6773 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3322,(R Z7576 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z998,(R (R (R Z4786 u26 26) u72 72) u90 90),Z998,Z998⟩,⟨Z1953,(R Z5497 u86 86),Z1953,Z1953⟩,⟨Z2664,(R Z6972 u88 88),Z2664,Z2664⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1218,(R Z4955 u86 86),Z1218,Z1218⟩,⟨(R u120 Z2089 120),Z5806,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z7302 u16 16),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z489,Z4100,Z489,Z489⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z5118 u26 26) u78 78) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u107 Z2275 107),Z6420,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7410 u64 64),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4465 u26 26) u90 90),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1770,Z5269,Z1770,Z1770⟩,⟨Z2485,Z6801,Z2485,Z2485⟩,⟨Z3375,(R Z7645 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1024,(R (R (R Z4829 u26 26) u72 72) u90 90),Z1024,Z1024⟩,⟨Z1985,(R (R Z5612 u26 26) u90 90),Z1985,Z1985⟩,⟨(R u113 Z2718 113),(R Z7015 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3858,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1305 u90 90),Z5004,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2201,(R Z6037 u16 16),Z2201,Z2201⟩,⟨(R u60 Z2960 60),(R Z7328 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R Z4188 u78 78),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z5149 u78 78),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2316 109),(R Z6566 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3208,(R Z7443 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z776,Z4572,Z776,Z776⟩,⟨Z1807,(R (R Z5343 u26 26) u90 90),Z1807,Z1807⟩,⟨(R u113 Z2515 113),(R Z6847 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3433,(R (R Z7672 u64 64) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z163,Z3683,Z163,Z163⟩,⟨(R Z1068 u23 23),(R Z4870 u72 72),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2018,(R (R Z5637 u26 26) u90 90),Z2018,Z2018⟩,⟨(R u120 Z2774 120),(R Z7173 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z348 u72 72),Z3881,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u60 Z1431 60),Z5049,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2224 43),(R (R Z6246 u16 16) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7357 u16 16),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4312,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,(R Z5172 u78 78),Z1630,Z1630⟩,⟨(R u45 Z2336 45),(R Z6722 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3263,(R Z7485 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,Z5390,Z1859,Z1859⟩,⟨(R u49 Z2531 49),(R Z6892 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,(R Z7774 u30 30),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,(R (R Z7781 u30 30) u64 64),(R u1 Z4 1)⟩,⟨(R Z905 u26 26),(R Z4734 u72 72),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1867,Z5410,Z1867,Z1867⟩,⟨(R u113 Z2552 113),(R Z6908 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z175,Z3707,Z175,Z175⟩,⟨Z1098,(R Z4904 u78 78),Z1098,Z1098⟩,⟨Z2032,(R (R Z5646 u26 26) u90 90),Z2032,Z2032⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7186 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,⟨(R u91 Z1445 91),(R Z5063 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2229 107),(R Z6261 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7364 u16 16) u30 30),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z603,(R Z4328 u86 86),Z603,Z603⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5186 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6739 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u120 Z3299 120),(R (R Z7511 u64 64) u88 88),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3550,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z4759 u72 72) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u45 Z1898 45),(R Z5463 u86 86),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2613 113),Z6936,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1192 87),Z4926,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2064,Z5766,Z2064,Z2064⟩,⟨(R u120 Z2869 120),Z7276,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4044 u72 72),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1503,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),Z1503,Z1503⟩,⟨(R u43 Z2246 43),Z6350,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3141 109),(R Z7389 u16 16),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4446 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5237 u26 26) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6781 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3328,(R Z7599 u30 30),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3612,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1003,(R Z4797 u72 72),Z1003,Z1003⟩,⟨Z1964,(R (R Z5599 u26 26) u90 90),Z1964,Z1964⟩,⟨(R Z2678 u124 124),(R (R Z6981 u64 64) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z261,Z3813,Z261,Z261⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4964 u86 86),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5856,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R (R Z4138 u26 26) u78 78) u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z5125 u26 26) u78 78) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90),(R (R (R Z1571 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2301 45),Z6438,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3193,Z7419,Z3193,Z3193⟩⟩,⟨⟨(R Z746 u16 16),Z4524,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1777,Z5284,Z1777,Z1777⟩,⟨(R u49 Z2499 49),(R Z6819 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3390,(R (R Z7653 u30 30) u88 88),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1035,(R (R (R Z4836 u26 26) u72 72) u90 90),Z1035,Z1035⟩,⟨Z1990,(R (R Z5620 u26 26) u90 90),Z1990,Z1990⟩,⟨Z2731,(R Z7036 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z300,Z3863,Z300,Z300⟩,⟨(R u91 Z1394 91),Z5015,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2206,(R Z6068 u30 30),Z2206,Z2206⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7335 u16 16) u88 88),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4220,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1608,(R Z5156 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2325 109),(R (R Z6599 u30 30) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z7449,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4596,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5350 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2520 113),(R (R Z6855 u30 30) u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,(R Z7683 u88 88),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R (R Z7793 u30 30) u64 64),(R u1 Z12 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4740 u72 72),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1877,(R (R (R Z5435 u26 26) u86 86) u90 90),Z1877,Z1877⟩,⟨(R u113 Z2556 113),(R Z6919 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨Z1105,(R Z4910 u78 78),Z1105,Z1105⟩,⟨Z2046,Z5711,Z2046,Z2046⟩,⟨(R u120 Z2815 120),(R (R Z7229 u30 30) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z369,(R Z3984 u72 72),Z369,Z369⟩,⟨Z1466,(R Z5067 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2234 107),(R Z6286 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7369 u16 16) u30 30) u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4426 u26 26) u90 90),Z609,Z609⟩,⟨Z1661,Z5206,Z1661,Z1661⟩,⟨(R u109 Z2363 109),(R Z6763 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3306,Z7552,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z35,Z3557,Z35,Z35⟩,⟨Z991,(R (R Z4766 u72 72) u78 78),Z991,Z991⟩,⟨(R u109 Z1924 109),(R Z5480 u86 86),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2626,(R Z6945 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4932,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2077,Z5773,Z2077,Z2077⟩,⟨(R u120 Z2877 120),(R Z7293 u16 16),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z466,(R (R Z4069 u26 26) u90 90),Z466,Z466⟩,⟨Z1510,(R (R Z5095 u78 78) u86 86),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6400 u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u109 Z3150 109),(R (R Z7394 u16 16) u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4450 u26 26) u90 90),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1742,(R (R Z5241 u26 26) u90 90),Z1742,Z1742⟩,⟨Z2477,Z6787,Z2477,Z2477⟩,⟨Z3351,(R Z7611 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1007,(R (R Z4804 u72 72) u86 86),Z1007,Z1007⟩,⟨Z1969,(R (R Z5603 u26 26) u90 90),Z1969,Z1969⟩,⟨(R u49 Z2688 49),(R Z7002 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z268,Z3820,Z268,Z268⟩,⟨(R (R Z1276 u26 26) u27 27),(R (R Z4982 u26 26) u90 90),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2155,Z5972,Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R Z7319 u16 16) u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4156 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R Z5140 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2309 45),(R Z6456 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3199,(R (R Z7425 u30 30) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z752,Z4552,Z752,Z752⟩,⟨Z1781,Z5298,Z1781,Z1781⟩,⟨(R u113 Z2508 113),(R Z6823 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R (R Z7658 u30 30) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),(R Z4854 u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1994,(R (R Z5626 u26 26) u90 90),Z1994,Z1994⟩,⟨(R Z2756 u56 56),(R (R Z7109 u30 30) u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z324 u23 23),Z3874,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u91 Z1408 91),Z5028,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2216 43),Z6182,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R (R Z7340 u16 16) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z573,Z4246,Z573,Z573⟩,⟨(R u87 Z1612 87),(R Z5163 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨Z2329,(R Z6688 u64 64),Z2329,Z2329⟩,⟨Z3238,(R Z7457 u30 30),Z3238,Z3238⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4624,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1840,Z5372,Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6870,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z7729 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z7814 u64 64),(R u65 Z21 65)⟩,⟨Z936,(R Z4749 u72 72),Z936,Z936⟩,⟨Z1884,(R (R (R Z5441 u26 26) u86 86) u90 90),Z1884,Z1884⟩,⟨(R u49 Z2576 49),(R Z6925 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z189 u72 72),Z3721,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,(R Z4914 u78 78),Z1114,Z1114⟩,⟨Z2050,Z5741,Z2050,Z2050⟩,⟨(R u120 Z2819 120),Z7255,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z376,(R (R (R Z3999 u26 26) u72 72) u90 90),Z376,Z376⟩,⟨(R Z1491 u30 30),(R (R (R Z5075 u26 26) u78 78) u90 90),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2238 107),(R Z6304 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3113 45),(R Z7374 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z613,(R (R Z4432 u26 26) u90 90),Z613,Z613⟩,⟨Z1670,(R Z5213 u86 86),Z1670,Z1670⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6769 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3318,(R Z7570 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3582,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z995,(R Z4774 u72 72),Z995,Z995⟩,⟨Z1939,(R Z5487 u86 86),Z1939,Z1939⟩,⟨(R Z2651 u56 56),Z6963,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z237 65),Z3791,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1212,Z4942,Z1212,Z1212⟩,⟨(R u120 Z2083 120),Z5788,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2887 120),(R (R Z7298 u16 16) u30 30),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,⟨Z1516,(R (R Z5101 u78 78) u86 86),Z1516,Z1516⟩,⟨(R u107 Z2270 107),Z6412,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7403,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4462 u26 26) u90 90),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1756,Z5262,Z1756,Z1756⟩,⟨Z2482,(R Z6794 u88 88),Z2482,Z2482⟩,⟨Z3359,(R Z7639 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1018,(R (R Z4812 u72 72) u86 86),Z1018,Z1018⟩,⟨Z1979,(R (R Z5609 u26 26) u90 90),Z1979,Z1979⟩,⟨(R u113 Z2712 113),(R Z7007 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z272,Z3847,Z272,Z272⟩,⟨(R u91 Z1293 91),(R (R Z4986 u26 26) u90 90),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2178,Z6006,Z2178,Z2178⟩,⟨(R u60 Z2949 60),(R (R Z7323 u16 16) u30 30),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4170 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1600 87),(R Z5146 u78 78),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2313 109),(R Z6476 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3205,(R Z7430 u88 88),Z3205,Z3205⟩⟩,⟨⟨Z773,Z4565,Z773,Z773⟩,⟨(R u43 Z1792 43),(R (R (R Z5314 u26 26) u86 86) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2512 113),(R Z6839 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3415,(R Z7665 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z159,Z159⟩,⟨(R Z1064 u23 23),(R Z4861 u72 72),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2006,(R (R Z5632 u26 26) u90 90),Z2006,Z2006⟩,⟨(R u120 Z2763 120),(R (R Z7144 u30 30) u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u87 Z343 87),Z3878,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1412 91),Z5042,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2221 43),(R Z6240 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3037 107),(R (R Z7353 u16 16) u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4272,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5167 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2333 45),(R Z6715 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3260,Z7464,Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4648,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z5380,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z6883 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,(R Z7747 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R Z7842 u64 64),(R u65 Z25 65)⟩,⟨(R Z960 u27 27),(R (R (R Z4753 u72 72) u78 78) u86 86),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1888,(R Z5457 u86 86),Z1888,Z1888⟩,⟨(R u113 Z2602 113),(R Z6930 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3739,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1188 87),(R Z4920 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2056,Z5754,Z2056,Z2056⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7263 u30 30),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4012 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1498,(R Z5081 u78 78),Z1498,Z1498⟩,⟨Z2242,Z6320,Z2242,Z2242⟩,⟨(R u45 Z3121 45),(R (R Z7382 u16 16) u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z617,(R (R Z4438 u26 26) u90 90),Z617,Z617⟩,⟨(R Z1676 u88 88),(R Z5217 u86 86),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6774 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3324,(R (R Z7577 u64 64) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3595,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,(R Z4788 u72 72),Z999,Z999⟩,⟨Z1955,(R Z5498 u86 86),Z1955,Z1955⟩,⟨(R u120 Z2666 120),(R (R Z6973 u30 30) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z249,Z3799,Z249,Z249⟩,⟨(R Z1222 u23 23),(R Z4957 u86 86),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2092 120),Z5838,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 (R Z2891 u88 88) 120),(R Z7303 u16 16),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z500,Z4104,Z500,Z500⟩,⟨(R (R Z1567 u86 86) u90 90),(R (R (R Z5119 u26 26) u78 78) u90 90),(R (R Z1567 u86 86) u90 90),(R (R Z1567 u86 86) u90 90)⟩,⟨(R u107 Z2277 107),Z6422,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3185,Z7412,Z3185,Z3185⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4466 u26 26) u90 90),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1771,Z5271,Z1771,Z1771⟩,⟨Z2486,(R Z6806 u88 88),Z2486,Z2486⟩,⟨Z3378,(R Z7646 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R (R (R Z4830 u26 26) u72 72) u90 90),Z1025,Z1025⟩,⟨Z1986,(R (R Z5615 u26 26) u90 90),Z1986,Z1986⟩,⟨(R u113 Z2719 113),Z7017,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3859,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨(R u91 Z1387 91),Z5006,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2202,Z6050,Z2202,Z2202⟩,⟨(R Z2971 u26 26),(R Z7330 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u107 Z551 107),Z4192,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1604 91),(R Z5150 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2317 109),(R Z6568 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,(R Z7444 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z809,Z4584,Z809,Z809⟩,⟨(R u107 Z1815 107),(R (R Z5344 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R Z6849 u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3434,(R Z7673 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z164,Z3684,Z164,Z164⟩,⟨(R u87 Z1082 87),(R Z4881 u72 72),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2020,(R (R Z5638 u26 26) u90 90),Z2020,Z2020⟩,⟨(R Z2785 u86 86),(R Z7175 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z354,Z3882,Z354,Z354⟩,⟨(R u60 Z1432 60),Z5050,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2225 43),(R (R Z6248 u16 16) u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R Z7358 u16 16),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨Z592,(R (R (R Z4317 u26 26) u86 86) u90 90),Z592,Z592⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5176 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6725,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u120 Z3292 120),(R Z7502 u88 88),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1861,Z5392,Z1861,Z1861⟩,⟨(R u49 Z2532 49),Z6895,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R (R Z7775 u30 30) u64 64),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R (R Z7786 u30 30) u64 64),(R u1 Z5 1)⟩,⟨Z906,(R Z4735 u72 72),Z906,Z906⟩,⟨Z1873,(R (R (R Z5432 u26 26) u86 86) u90 90),Z1873,Z1873⟩,⟨(R u113 Z2553 113),(R Z6916 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z176,Z3708,Z176,Z176⟩,⟨Z1099,(R Z4905 u78 78),Z1099,Z1099⟩,⟨Z2038,(R (R Z5652 u26 26) u90 90),Z2038,Z2038⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z7187 u16 16) u64 64),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z363,Z3970,Z363,Z363⟩,⟨(R u91 Z1447 91),(R Z5064 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2230 107),(R Z6272 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7365 u16 16) u30 30),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z605,(R Z4336 u86 86),Z605,Z605⟩,⟨Z1652,(R Z5192 u78 78),Z1652,Z1652⟩,⟨(R u109 Z2358 109),Z6742,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3300,Z7525,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z982 91),(R (R Z4760 u72 72) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u45 Z1899 45),(R Z5473 u86 86),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2614 113),(R Z6937 u30 30),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1193 87),Z4928,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2067,Z5767,Z2067,Z2067⟩,⟨(R u120 Z2871 120),Z7281,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z455,(R Z4048 u72 72),Z455,Z455⟩,⟨Z1506,(R (R Z5091 u78 78) u86 86),Z1506,Z1506⟩,⟨(R u43 Z2247 43),(R Z6356 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3143 109),(R (R Z7391 u16 16) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4447 u26 26) u90 90),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5238 u26 26) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6783,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3335,(R Z7601 u30 30),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1004,(R (R (R (R Z4800 u26 26) u72 72) u86 86) u90 90),Z1004,Z1004⟩,⟨Z1965,(R (R Z5600 u26 26) u90 90),Z1965,Z1965⟩,⟨Z2681,(R Z6992 u30 30),Z2681,Z2681⟩⟩,⟨⟨Z262,Z3816,Z262,Z262⟩,⟨(R Z1227 u56 56),(R Z4965 u86 86),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5862,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),(R Z7310 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (R Z4140 u26 26) u78 78) u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1572,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1572,Z1572⟩,⟨(R u45 Z2306 45),Z6442,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3195,(R Z7422 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z747 u16 16),Z4532,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1778,Z5291,Z1778,Z1778⟩,⟨(R u49 Z2505 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3392,(R (R Z7654 u30 30) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R (R (R Z4837 u26 26) u72 72) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1991,(R (R Z5623 u26 26) u90 90),Z1991,Z1991⟩,⟨Z2734,(R Z7055 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z309,Z3866,Z309,Z309⟩,⟨(R u91 Z1395 91),Z5019,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u43 Z2212 43),(R Z6097 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R Z7336 u16 16) u88 88),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z565,Z4224,Z565,Z565⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5157 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2326 109),(R (R Z6600 u30 30) u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),(R Z7452 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4600,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z5351 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2521 113),Z6857,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R (R Z7684 u64 64) u88 88),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3503,(R (R Z7795 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4743 u72 72),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1879,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1879,Z1879⟩,⟨(R u113 Z2557 113),(R (R Z6920 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z183,Z3715,Z183,Z183⟩,⟨Z1107,(R Z4911 u78 78),Z1107,Z1107⟩,⟨Z2047,Z5719,Z2047,Z2047⟩,⟨(R u120 Z2816 120),(R Z7230 u88 88),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z372,(R Z3988 u72 72),Z372,Z372⟩,⟨Z1477,(R Z5068 u78 78),Z1477,Z1477⟩,⟨(R u107 Z2235 107),(R Z6288 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3105,(R Z7370 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z610,(R (R Z4427 u26 26) u90 90),Z610,Z610⟩,⟨Z1663,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1663,Z1663⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u120 Z3310 120),(R Z7567 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4767 u72 72) u78 78),Z992,Z992⟩,⟨(R u109 Z1925 109),(R Z5481 u86 86),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2628,(R Z6959 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z231 65),Z3771,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4935,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2078 120),Z5774,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2878 120),(R Z7294 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z470,(R (R Z4071 u26 26) u90 90),Z470,Z470⟩,⟨Z1513,(R (R Z5096 u78 78) u86 86),Z1513,Z1513⟩,⟨(R u43 Z2251 43),(R Z6402 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3151 109),(R (R Z7397 u16 16) u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4451 u26 26) u90 90),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1748,(R (R Z5242 u26 26) u90 90),Z1748,Z1748⟩,⟨Z2479,Z6788,Z2479,Z2479⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1008,(R (R Z4805 u72 72) u86 86),Z1008,Z1008⟩,⟨Z1973,(R (R Z5606 u26 26) u90 90),Z1973,Z1973⟩,⟨(R u49 Z2694 49),(R Z7003 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z4983 u26 26) u90 90),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2175,Z5976,Z2175,Z2175⟩,⟨Z2942,(R (R Z7320 u16 16) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u43 Z521 43),(R Z4160 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1588,(R Z5141 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2310 45),(R (R Z6460 u30 30) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3202,(R Z7426 u88 88),Z3202,Z3202⟩⟩,⟨⟨Z755,Z4556,Z755,Z755⟩,⟨Z1782,Z5301,Z1782,Z1782⟩,⟨(R u113 Z2509 113),(R Z6824 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3397,(R (R (R Z7659 u30 30) u64 64) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨(R Z1041 u88 88),(R Z4857 u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1995,(R (R Z5627 u26 26) u90 90),Z1995,Z1995⟩,⟨(R Z2757 u56 56),(R Z7112 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u91 Z1409 91),Z5034,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2217 43),(R Z6230 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),(R (R Z7341 u16 16) u88 88),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z579,Z4248,Z579,Z579⟩,⟨Z1614,(R Z5164 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2330 45),(R Z6700 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3239,(R Z7459 u30 30),Z3239,Z3239⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4628,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1847,Z5373,Z1847,Z1847⟩,⟨(R u49 Z2525 49),Z6871,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z7735 u30 30),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7821,(R u65 Z22 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z4750 u72 72),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1885,(R (R (R Z5442 u26 26) u86 86) u90 90),Z1885,Z1885⟩,⟨(R u49 Z2579 49),(R Z6926 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3722,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1185 87),(R Z4915 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2051,Z5742,Z2051,Z2051⟩,⟨(R u120 (R u87 Z2820 87) 120),(R Z7256 u64 64),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4000 u26 26) u72 72) u90 90),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1493,(R Z5078 u78 78),Z1493,Z1493⟩,⟨(R u107 Z2239 107),Z6312,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3115 45),(R Z7375 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z614,(R (R Z4433 u26 26) u90 90),Z614,Z614⟩,⟨(R Z1672 u88 88),(R Z5214 u86 86),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6770 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3320,(R Z7571 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3585,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z996,(R Z4776 u72 72),Z996,Z996⟩,⟨Z1943,(R Z5489 u86 86),Z1943,Z1943⟩,⟨(R u120 Z2660 120),Z6967,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3793,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1213,Z4946,Z1213,Z1213⟩,⟨Z2086,Z5801,Z2086,Z2086⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7299 u16 16),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z483 u26 26),Z4088,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1518,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z6414 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3181 u30 30) u64 64),Z7405,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4463 u26 26) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1768,Z5267,Z1768,Z1768⟩,⟨Z2483,Z6796,Z2483,Z2483⟩,⟨Z3372,(R (R Z7642 u64 64) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨Z1019,(R (R (R Z4827 u26 26) u72 72) u90 90),Z1019,Z1019⟩,⟨Z1981,(R (R Z5610 u26 26) u90 90),Z1981,Z1981⟩,⟨(R u113 Z2713 113),(R (R Z7008 u30 30) u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z273,Z3848,Z273,Z273⟩,⟨(R u91 Z1296 91),(R (R Z4989 u26 26) u90 90),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2196,Z6008,Z2196,Z2196⟩,⟨(R u60 Z2957 60),(R Z7325 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4172 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,(R Z5147 u78 78),Z1601,Z1601⟩,⟨(R u109 Z2314 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3206,(R (R Z7433 u64 64) u88 88),Z3206,Z3206⟩⟩,⟨⟨Z774,Z4567,Z774,Z774⟩,⟨(R u43 Z1793 43),(R (R Z5341 u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2513 113),Z6842,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3418,(R (R Z7666 u64 64) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z160,Z3680,Z160,Z160⟩,⟨(R Z1065 u23 23),(R Z4866 u72 72),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2008,(R (R Z5633 u26 26) u90 90),Z2008,Z2008⟩,⟨(R u120 Z2771 120),Z7161,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u87 Z345 87),Z3879,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1413,Z5045,Z1413,Z1413⟩,⟨(R u43 Z2222 43),(R Z6242 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7354 u16 16),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨Z589,Z4284,Z589,Z589⟩,⟨(R u87 Z1618 87),(R Z5170 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z6716,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3261,(R Z7467 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4676,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1856,Z5381,Z1856,Z1856⟩,⟨(R u49 Z2529 49),(R Z6885 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,(R Z7765 u64 64),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7844,(R u65 Z27 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R (R (R Z4755 u26 26) u72 72) u78 78) u90 90),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1889,(R Z5458 u86 86),Z1889,Z1889⟩,⟨(R u113 Z2603 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3756,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1189 87),Z4921,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2058,Z5759,Z2058,Z2058⟩,⟨(R u87 Z2833 87),(R (R Z7264 u30 30) u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4016 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R Z5083 u78 78),Z1499,Z1499⟩,⟨(R u43 Z2243 43),Z6332,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3134 109),(R Z7386 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z618,(R (R Z4440 u26 26) u90 90),Z618,Z618⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5220 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R Z6775 u16 16),Z2435,Z2435⟩,⟨Z3325,Z7584,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3606,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1000,(R Z4789 u72 72),Z1000,Z1000⟩,⟨Z1956,(R Z5502 u86 86),Z1956,Z1956⟩,⟨(R u120 Z2667 120),(R Z6974 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z251,Z3800,Z251,Z251⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4958 u86 86),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R Z2097 u72 72),Z5841,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z7305 u16 16),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4116,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1568 u78 78) u90 90),(R (R (R Z5120 u26 26) u78 78) u90 90),(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R Z2294 u124 124),Z6426,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3188,Z7413,Z3188,Z3188⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4468 u26 26) u90 90),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1772,Z5275,Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6808,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3380,(R Z7647 u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R (R (R Z4831 u26 26) u72 72) u90 90),Z1029,Z1029⟩,⟨Z1987,(R (R Z5616 u26 26) u90 90),Z1987,Z1987⟩,⟨(R u113 Z2720 113),(R Z7021 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3860,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨(R u91 Z1388 91),Z5007,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2203,Z6062,Z2203,Z2203⟩,⟨Z2978,(R (R Z7331 u16 16) u64 64),Z2978,Z2978⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z4202 u26 26) u90 90),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1605 91),(R Z5151 u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2320 109),(R Z6588 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3210,Z7445,Z3210,Z3210⟩⟩,⟨⟨Z810,Z4586,Z810,Z810⟩,⟨(R u107 Z1818 107),(R (R Z5345 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R Z6850 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3436,(R Z7676 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z165,Z3688,Z165,Z165⟩,⟨(R u87 Z1083 87),(R Z4882 u72 72),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2021,(R (R Z5641 u26 26) u90 90),Z2021,Z2021⟩,⟨Z2787,(R (R Z7176 u16 16) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z356,Z3883,Z356,Z356⟩,⟨(R u60 Z1433 60),Z5056,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2226 107),(R (R Z6257 u16 16) u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 Z3056 60),(R (R Z7361 u16 16) u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z594,(R (R (R Z4318 u26 26) u86 86) u90 90),Z594,Z594⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5177 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z6727,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3293,(R Z7504 u88 88),Z3293,Z3293⟩⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨Z1862,Z5395,Z1862,Z1862⟩,⟨(R u113 Z2549 113),Z6899,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z7776 u30 30),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R (R Z7790 u30 30) u64 64),(R u1 Z8 1)⟩,⟨(R Z907 u26 26),(R (R Z4736 u72 72) u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1875,(R (R (R Z5433 u26 26) u86 86) u90 90),Z1875,Z1875⟩,⟨(R u113 Z2554 113),(R Z6917 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z177,Z3710,Z177,Z177⟩,⟨Z1101,(R (R Z4906 u78 78) u86 86),Z1101,Z1101⟩,⟨Z2043,Z5708,Z2043,Z2043⟩,⟨(R (R Z2811 u23 23) u56 56),Z7217,(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z365,(R Z3976 u72 72),Z365,Z365⟩,⟨Z1456,(R Z5065 u78 78),Z1456,Z1456⟩,⟨(R u107 Z2232 107),(R Z6278 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7366 u16 16) u30 30),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z607,(R Z4338 u86 86),Z607,Z607⟩,⟨Z1654,(R (R Z5195 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u109 Z2360 109),(R Z6752 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u120 Z3304 120),Z7526,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R (R Z4761 u72 72) u78 78),Z989,Z989⟩,⟨(R u45 Z1905 45),(R Z5474 u86 86),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2616 113),Z6938,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3763,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1194 87),Z4929,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2072 u56 56),Z5768,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2872 120),(R Z7286 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z459,(R Z4052 u78 78),Z459,Z459⟩,⟨Z1507,(R (R Z5093 u78 78) u86 86),Z1507,Z1507⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6364,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3145 109),(R Z7392 u16 16),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4448 u26 26) u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5239 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6784 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3337,(R (R Z7604 u30 30) u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R (R Z4802 u72 72) u86 86),Z1005,Z1005⟩,⟨Z1967,(R (R Z5601 u26 26) u90 90),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6997,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z263,Z3817,Z263,Z263⟩,⟨Z1254,(R (R Z4980 u26 26) u90 90),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5868,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z512,(R Z4148 u78 78),Z512,Z512⟩,⟨Z1575,(R Z5138 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2307 45),(R Z6446 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3197,(R Z7423 u88 88),Z3197,Z3197⟩⟩,⟨⟨(R Z748 u16 16),Z4536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1779,Z5292,Z1779,Z1779⟩,⟨(R u113 Z2506 113),(R Z6821 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3393,(R (R Z7655 u30 30) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1037 u88 88),(R Z4849 u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1992,(R (R Z5624 u26 26) u90 90),Z1992,Z1992⟩,⟨Z2743,(R (R Z7059 u16 16) u30 30),Z2743,Z2743⟩⟩,⟨⟨Z318,Z3868,Z318,Z318⟩,⟨(R u91 Z1401 91),Z5023,(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨(R u43 Z2213 43),(R Z6100 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7338 u16 16) u88 88),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z567,Z4232,Z567,Z567⟩,⟨(R u91 Z1610 91),(R Z5158 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2327 109),Z6616,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3236 u64 64),(R Z7455 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z826 u78 78),Z4616,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1833,Z5365,Z1833,Z1833⟩,⟨Z2522,Z6863,Z2522,Z2522⟩,⟨Z3454,(R (R Z7687 u64 64) u88 88),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,(R (R Z7796 u30 30) u64 64),(R u65 Z19 65)⟩,⟨(R Z932 u86 86),(R Z4745 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1882,(R (R (R Z5437 u26 26) u86 86) u90 90),Z1882,Z1882⟩,⟨(R u113 Z2558 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z1108,(R Z4912 u78 78),Z1108,Z1108⟩,⟨Z2048,Z5732,Z2048,Z2048⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R Z7237 u64 64) u88 88),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R Z3997 u26 26) u72 72) u90 90),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5071 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2236 107),(R (R Z6292 u16 16) u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3108 45),(R Z7372 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z611,(R (R Z4428 u26 26) u90 90),Z611,Z611⟩,⟨Z1664,(R Z5211 u86 86),Z1664,Z1664⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3313 u124 124),(R Z7568 u88 88),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R (R Z4769 u72 72) u86 86),Z993,Z993⟩,⟨(R u109 Z1930 109),(R Z5483 u86 86),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u60 Z2637 60),Z6961,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4936,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2080,Z5777,Z2080,Z2080⟩,⟨(R u120 Z2880 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z472,(R (R Z4072 u26 26) u90 90),Z472,Z472⟩,⟨Z1514,(R (R Z5097 u78 78) u86 86),Z1514,Z1514⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6406,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3158,(R Z7399 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4452 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1754,(R (R Z5245 u26 26) u90 90),Z1754,Z1754⟩,⟨Z2480,Z6789,Z2480,Z2480⟩,⟨Z3353,Z7625,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1009,(R (R Z4806 u72 72) u86 86),Z1009,Z1009⟩,⟨Z1975,(R (R Z5607 u26 26) u90 90),Z1975,Z1975⟩,⟨(R u49 Z2700 49),(R Z7004 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z270,Z3825,Z270,Z270⟩,⟨(R Z1279 u26 26),(R (R Z4984 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2176,Z5978,Z2176,Z2176⟩,⟨Z2946,(R Z7321 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u43 Z525 43),(R Z4166 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z5142 u78 78),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2311 45),(R Z6462 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3203,(R Z7428 u88 88),Z3203,Z3203⟩⟩,⟨⟨Z758,Z4558,Z758,Z758⟩,⟨Z1784,Z5302,Z1784,Z1784⟩,⟨(R u113 Z2510 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z7660 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z146,Z3672,Z146,Z146⟩,⟨Z1042,(R Z4859 u72 72),Z1042,Z1042⟩,⟨Z1996,(R (R Z5630 u26 26) u90 90),Z1996,Z1996⟩,⟨(R Z2760 u56 56),(R (R Z7117 u64 64) u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨(R u91 Z1410 91),Z5036,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2218 43),(R Z6234 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5165 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2331 45),(R Z6708 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3252,(R (R Z7460 u30 30) u64 64),Z3252,Z3252⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4632,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1849,Z5374,Z1849,Z1849⟩,⟨(R u49 Z2526 49),Z6872,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z7736 u30 30),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R Z7822 u64 64),(R u65 Z23 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z4751 u72 72) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1886,(R Z5455 u86 86),Z1886,Z1886⟩,⟨(R u49 Z2588 49),(R Z6927 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z191,Z3733,Z191,Z191⟩,⟨(R u87 Z1186 87),(R Z4916 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2053,Z5745,Z2053,Z2053⟩,⟨(R u120 Z2821 120),(R Z7259 u30 30),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4008 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1494,(R Z5079 u78 78),Z1494,Z1494⟩,⟨(R u107 Z2240 107),(R Z6316 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3117 45),(R (R Z7376 u16 16) u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z615,(R (R Z4436 u26 26) u90 90),Z615,Z615⟩,⟨(R Z1673 u88 88),(R Z5215 u86 86),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6772 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3321,(R Z7574 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3589,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z997,(R Z4782 u72 72),Z997,Z997⟩,⟨Z1946,(R Z5493 u86 86),Z1946,Z1946⟩,⟨(R u120 Z2661 120),(R Z6970 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z244,Z3794,Z244,Z244⟩,⟨Z1215,(R (R (R Z4953 u26 26) u86 86) u90 90),Z1215,Z1215⟩,⟨(R u120 Z2087 120),Z5802,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7300 u16 16),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z484 u26 26),Z4092,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1549,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1549,Z1549⟩,⟨(R u107 Z2273 107),(R Z6416 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7406,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4464 u26 26) u90 90),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1769,Z5268,Z1769,Z1769⟩,⟨Z2484,Z6800,Z2484,Z2484⟩,⟨Z3373,(R (R Z7643 u30 30) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1023,(R (R (R Z4828 u26 26) u72 72) u90 90),Z1023,Z1023⟩,⟨Z1982,(R (R Z5611 u26 26) u90 90),Z1982,Z1982⟩,⟨(R u113 Z2714 113),Z7012,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3854,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1299,(R (R Z4990 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2199,(R Z6028 u64 64),Z2199,Z2199⟩,⟨(R u60 Z2958 60),(R Z7327 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4184 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1602,(R Z5148 u78 78),Z1602,Z1602⟩,⟨(R u109 Z2315 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3207,Z7440,Z3207,Z3207⟩⟩,⟨⟨Z775,Z4568,Z775,Z775⟩,⟨(R u43 Z1801 43),(R (R Z5342 u26 26) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2514 113),Z6843,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,(R Z7669 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z161,Z3682,Z161,Z161⟩,⟨Z1067,(R Z4867 u72 72),Z1067,Z1067⟩,⟨Z2017,(R (R Z5636 u26 26) u90 90),Z2017,Z2017⟩,⟨(R u120 Z2772 120),(R Z7172 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u87 Z346 87),Z3880,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1430,Z5046,Z1430,Z1430⟩,⟨(R u43 Z2223 43),(R Z6244 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R Z7356 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4296,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,(R Z5171 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6719 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3262,Z7474,Z3262,Z3262⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4688,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,Z5384,Z1858,Z1858⟩,⟨(R u49 Z2530 49),(R Z6889 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,(R Z7770 u30 30),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R (R Z4757 u72 72) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1890,(R Z5459 u86 86),Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z6933,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1190 87),(R Z4922 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2060,Z5760,Z2060,Z2060⟩,⟨(R u120 Z2867 120),(R Z7271 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4020 u72 72),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1500,(R Z5086 u78 78),Z1500,Z1500⟩,⟨(R u43 Z2244 43),(R Z6346 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),(R (R Z7387 u16 16) u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4444 u26 26) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5221 u86 86),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2456 u64 64),(R (R Z6778 u16 16) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3326,Z7593,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3608,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1001,(R Z4791 u72 72),Z1001,Z1001⟩,⟨Z1959,(R Z5508 u86 86),Z1959,Z1959⟩,⟨Z2670,(R Z6976 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z256,Z3810,Z256,Z256⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4960 u86 86),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5842,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R (R Z7306 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z507 u78 78),Z4120,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1569 u78 78) u86 86),(R (R (R Z5121 u26 26) u78 78) u90 90),(R (R Z1569 u78 78) u86 86),(R (R Z1569 u78 78) u86 86)⟩,⟨(R u45 Z2299 45),Z6430,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3189,(R Z7414 u30 30),Z3189,Z3189⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨Z1774,Z5276,Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z6812,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3382,(R Z7648 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3641,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1030,(R (R (R Z4832 u26 26) u72 72) u90 90),Z1030,Z1030⟩,⟨Z1988,(R (R Z5618 u26 26) u90 90),Z1988,Z1988⟩,⟨(R u113 Z2725 113),(R Z7026 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3861,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u91 Z1390 91),Z5010,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2204,Z6064,Z2204,Z2204⟩,⟨Z2989,(R (R Z7333 u16 16) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4204 u26 26) u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R Z5152 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),(R (R Z6597 u30 30) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7447,Z3211,Z3211⟩⟩,⟨⟨Z813,Z4588,Z813,Z813⟩,⟨(R u107 Z1819 107),(R (R Z5346 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R Z6851 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3437,(R (R Z7677 u64 64) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z166,Z3694,Z166,Z166⟩,⟨(R Z1093 u86 86),(R Z4896 u72 72),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2026,(R (R Z5642 u26 26) u90 90),Z2026,Z2026⟩,⟨Z2801,(R Z7181 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z357,Z3884,Z357,Z357⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z5058 u78 78) u86 86),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u107 Z2227 107),(R (R Z6259 u16 16) u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 Z3061 60),(R (R Z7362 u16 16) u30 30),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z596,(R (R (R Z4319 u26 26) u86 86) u90 90),Z596,Z596⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5181 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R Z6730 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3294,(R Z7506 u88 88),Z3294,Z3294⟩⟩,⟨⟨Z895,Z4732,Z895,Z895⟩,⟨Z1863,Z5401,Z1863,Z1863⟩,⟨(R u113 Z2550 113),(R Z6900 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R Z7777 u30 30),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33505 ok33505)
