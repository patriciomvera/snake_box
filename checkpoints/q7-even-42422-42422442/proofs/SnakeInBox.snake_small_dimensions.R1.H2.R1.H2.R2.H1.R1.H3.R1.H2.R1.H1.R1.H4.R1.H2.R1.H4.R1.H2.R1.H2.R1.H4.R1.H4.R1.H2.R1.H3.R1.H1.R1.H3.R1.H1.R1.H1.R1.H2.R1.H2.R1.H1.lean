import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s14807 : Store4 := (node (node (node (node (node (lf 57349) (lf 103915996995749) (lf 136904835915977) (lf 3178857)) (node (lf 3288457225) (lf 1613893) (lf 62129722695729) (lf 123156577386536)) (node (lf 8191210140077751713934) (lf 102762974726248130400632852) (lf 1121531563521933528) (lf 9298113878533520130106)) (node (lf 12685025445) (lf 1024093) (lf 3522847) (lf 96768029491236))) (node (node (lf 9463472261) (lf 1531963) (lf 7449976939) (lf 3424633)) (node (lf 10182981059645083369476) (lf 99135754527527676485877768) (lf 2007157) (lf 139650057355316)) (node (lf 161630893957126) (lf 2023641) (lf 16980598971) (lf 139654889193596)) (node (lf 11879637135) (lf 1585320401457315920) (lf 3244337) (lf 12617859114))) (node (node (lf 11208351879) (lf 1564735) (lf 139104396091627) (lf 3539327)) (node (lf 10805747849) (lf 100949364644900102929432590) (lf 139104933028069) (lf 138550948364346)) (node (lf 57728185999399) (lf 1777877) (lf 2089087) (lf 10738581518)) (node (lf 4362477609) (lf 7047258181) (lf 3506497) (lf 12752224318))) (node (node (lf 10403045515) (lf 35738356228145) (lf 140203907735787) (lf 138549069316126)) (node (lf 12550627475) (lf 7583965257) (lf 8523817079) (lf 2080894)) (node (lf 792726454291169416) (lf 1810635) (lf 3318163) (lf 12617777208)) (node (lf 133603213615283) (lf 7047274535) (lf 3539285) (lf 133603213615283)))) (node (node (node (lf 1138821) (lf 846776247694688404) (lf 136904835899561) (lf 3178861)) (node (lf 5436219401) (lf 117111478853765) (lf 132507192107217) (lf 8855301938875533361192)) (node (lf 15101075617) (lf 9003002018649834406036) (lf 136905708339416) (lf 9298113881832055013440)) (node (lf 15906349233) (lf 794719) (lf 3326245) (lf 12617809956))) (node (node (lf 10000375941) (lf 7010609527555859234970) (lf 7449960491) (lf 3219847)) (node (lf 14295408773) (lf 128107132035209) (lf 64329148440629) (lf 9298023803242437673012)) (node (lf 11342766215) (lf 1630359) (lf 2072701) (lf 78074452492296)) (node (lf 11476983951) (lf 1013431976714764448) (lf 3375413) (lf 11811618864))) (node (node (lf 1122313) (lf 69823216705567) (lf 16175177957) (lf 7379508364282998194206)) (node (lf 118757994446996) (lf 131405532717199) (lf 136905641205941) (lf 123158187999296)) (node (lf 31338833158153) (lf 16711885001) (lf 115457101795695841518534718) (lf 12617678868)) (node (lf 1369155863667154984) (lf 7315693605) (lf 3293509) (lf 15839232108))) (node (node (lf 106501) (lf 1441187619047669808) (lf 140203907735759) (lf 9297996769550045495326)) (node (lf 156136825372692) (lf 132506252353737) (lf 17114800375) (lf 123159530176596)) (node (lf 1400875) (lf 1826971) (lf 3490065) (lf 134153036365940)) (node (lf 1482805) (lf 15638257863) (lf 3375457) (lf 1482805)))) (node (node (node (lf 80273610948740) (lf 1098981675319459988) (lf 136904835670185) (lf 3342703)) (node (lf 3422724115) (lf 5302198343) (lf 8892402629997261095088) (lf 102266661453876)) (node (lf 1315106070263562277) (lf 729111) (lf 8389615723) (lf 123158724870216)) (node (lf 1062952877965000868) (lf 1843423) (lf 3309863) (lf 8560081975002093977638))) (node (node (lf 13221666949) (lf 12953559227) (lf 16846282987) (lf 3441021)) (node (lf 2080563219) (lf 7181295691) (lf 68727329300565) (lf 9372080995515052818484)) (node (lf 26940786663461) (lf 5973385289) (lf 1711436585663037532) (lf 103363220275208)) (node (lf 12819161231) (lf 942183) (lf 3227961) (lf 114361021104176))) (node (node (lf 13490004101) (lf 17114341567) (lf 1957999) (lf 9150395795362336374814)) (node (lf 1269787) (lf 1712209) (lf 139104664330421) (lf 1638472)) (node (lf 57728186064937) (lf 1007709) (lf 1148555360443547838) (lf 11007164452)) (node (lf 16174686377) (lf 15638241477) (lf 3293515) (lf 127557308317776))) (node (node (lf 2080497671) (lf 106115691323553) (lf 16040943823) (lf 9150539910550412492830)) (node (lf 10551960965571011592206) (lf 131956429430984) (lf 2039929) (lf 136354475212896)) (node (lf 1925291) (lf 1663131) (lf 3391773) (lf 15570567272)) (node (lf 29140480991253) (lf 15503777959) (lf 3490145) (lf 29140480991253)))) (node (node (node (lf 1409392645) (lf 66524816023593) (lf 9150634525732254580904) (lf 3482023)) (node (lf 1220629) (lf 1646665) (lf 16443662515) (lf 116560312827956)) (node (lf 15369314469) (lf 974919) (lf 8523833403) (lf 131955220676686)) (node (lf 1062952877964951692) (lf 1843297) (lf 3244331) (lf 11140530214))) (node (node (lf 2617368583) (lf 12953559221) (lf 68727060930667) (lf 3383707)) (node (lf 10671546515) (lf 1695823) (lf 136905641320661) (lf 113262180548666)) (node (lf 31339370061863) (lf 8120901705) (lf 1139548161054572732) (lf 114358336749576)) (node (lf 1071953479747289230) (lf 1990885) (lf 3350935) (lf 107764756545592))) (node (node (lf 2885804043) (lf 140200551866527) (lf 69826572574799) (lf 1294366)) (node (lf 3959676955) (lf 6510223439) (lf 9298276040563618382004) (lf 1835104)) (node (lf 97318121824393) (lf 1007643) (lf 3187075) (lf 103365905481776)) (node (lf 16174817457) (lf 16443547845) (lf 3539279) (lf 16174817457))) (node (node (lf 13892837519) (lf 106115624304800) (lf 62129856946281) (lf 102265856147496)) (node (lf 8191075032088930599054) (lf 1728659) (lf 113643491687329514818043960) (lf 139654889193596)) (node (lf 11879669925) (lf 8389402717) (lf 3359007) (lf 8560036937906308562980)) (node (lf 64325255864341) (lf 66527500509225) (lf 3195235) (lf 64325255864341))))) (node (node (node (node (lf 90119) (lf 134702322573477) (lf 136904835915945) (lf 3211625)) (node (lf 5436219407) (lf 1459221259681832964) (lf 62129722499121) (lf 138549740404776)) (node (lf 12953329823) (lf 134704470204565) (lf 136905708437736) (lf 9150593969139103825978)) (node (lf 11879620749) (lf 15101305045) (lf 3178789) (lf 103365099323428))) (node (node (lf 10000343173) (lf 11585104751532957909018) (lf 7315742795) (lf 3449251)) (node (lf 12147925139) (lf 128107132035269) (lf 68727597867123) (lf 9371783757939645825076)) (node (lf 161635054714919) (lf 1777815) (lf 17114816755) (lf 9372081032898448162936)) (node (lf 16040468647) (lf 123709622460577) (lf 3162419) (lf 104465013653546))) (node (node (lf 13355835527) (lf 35738356244511) (lf 16175177963) (lf 92369580261406)) (node (lf 14563942537) (lf 100949364644899552838074382) (lf 139104933028053) (lf 139650460008506)) (node (lf 31339370061861) (lf 15101272265) (lf 14093884496544902529118) (lf 12617629710)) (node (lf 62126769446953) (lf 7047258149) (lf 3522881) (lf 13154877508))) (node (node (lf 13624270987) (lf 1441187619047669808) (lf 16175194347) (lf 139648580960286)) (node (lf 12550627467) (lf 7584096337) (lf 8523800691) (lf 123159127523406)) (node (lf 1044931881915957412) (lf 2056413) (lf 3350935) (lf 104464342564920)) (node (lf 133053390684339) (lf 7449927719) (lf 3359067) (lf 133053390684339)))) (node (node (node (lf 1204357) (lf 1098981675319574692) (lf 128108474212521) (lf 3195245)) (node (lf 1225023082331226124) (lf 125358554284229) (lf 132507192074449) (lf 109962437656616)) (node (lf 123158188531870) (lf 9002984002601856041108) (lf 136905574121688) (lf 8855446067257749012544)) (node (lf 15906250893) (lf 778319) (lf 3162407) (lf 104464611000356))) (node (node (lf 11074117765) (lf 9224227824150620029098) (lf 7181262891) (lf 3375485)) (node (lf 14295670933) (lf 8560262142083443769540) (lf 68727597867093) (lf 9298059832039456702516)) (node (lf 15503532199) (lf 2023575) (lf 1711436586065756268) (lf 10738532360)) (node (lf 16040419495) (lf 1013431976714698912) (lf 3391797) (lf 936852088397889584))) (node (node (lf 9740205152082650513412) (lf 12953575611) (lf 16980517101) (lf 98966650126366)) (node (lf 118757323341960) (lf 131405532684431) (lf 136905641074869) (lf 131954281152576)) (node (lf 57728185999397) (lf 1777865) (lf 140204578889919) (lf 114359142055956)) (node (lf 1450153) (lf 6778560549) (lf 3342661) (lf 15973449838))) (node (node (lf 9463480452) (lf 175926222979120) (lf 17114734831) (lf 9371783745845017919518)) (node (lf 156136825372684) (lf 1080987069898670280) (lf 16712130791) (lf 136353669906516)) (node (lf 163834346553387) (lf 2056403) (lf 3522833) (lf 1540256)) (node (lf 31339638579237) (lf 15638257831) (lf 3408225) (lf 31339638579237)))) (node (node (node (lf 1089541) (lf 35737953542185) (lf 9150666052579048063176) (lf 3375473)) (node (lf 10403094675) (lf 15503794375) (lf 1085498367919390896) (lf 105565196386356)) (node (lf 1315106069458231300) (lf 974931) (lf 8389615675) (lf 131954818023496)) (node (lf 1062946280492531852) (lf 1827023) (lf 3326247) (lf 96768163708966))) (node (node (lf 13221798021) (lf 12685107381) (lf 16040943819) (lf 3506557)) (node (lf 1237139) (lf 1486246156383641610) (lf 68727329169461) (lf 105565599039546)) (node (lf 31338833174565) (lf 8120901717) (lf 139104664527069) (lf 9127264264)) (node (lf 16040583335) (lf 1594336947366314084) (lf 3359035) (lf 103366038847538))) (node (node (lf 13490266249) (lf 140200686117023) (lf 69826572574827) (lf 9297969747952281223198)) (node (lf 253979) (lf 53331750412361) (lf 134705544077493) (lf 138551887888456)) (node (lf 97318121824421) (lf 761883) (lf 1148555359906676926) (lf 11141382182)) (node (lf 16174817457) (lf 15638241445) (lf 3342667) (lf 129756331606096))) (node (node (lf 5301854223) (lf 106115557105825) (lf 17114718439) (lf 9298113863140357341214)) (node (lf 10551960982613777399830) (lf 696403) (lf 13872496543863466164312) (lf 138553498501216)) (node (lf 15772115115) (lf 2056347) (lf 3440925) (lf 16375873652)) (node (lf 64324987412517) (lf 1908841) (lf 3514795) (lf 64324987412517)))) (node (node (node (lf 4630618117) (lf 1405158271937314856) (lf 9150666052579047833768) (lf 3506545)) (node (lf 5704425491) (lf 57729259970569) (lf 16577880243) (lf 123157382692916)) (node (lf 12148056197) (lf 581655) (lf 17114833147) (lf 136353669906516)) (node (lf 11879669927) (lf 12986944728738600517712) (lf 3309867) (lf 12617826342))) (node (node (lf 9597689991) (lf 16980123837) (lf 68727060930661) (lf 3408255)) (node (lf 10671546503) (lf 100949364644900102929465414) (lf 136905641320629) (lf 116560715481146)) (node (lf 26940786663433) (lf 15101272277) (lf 1139548160517701820) (lf 10738565132)) (node (lf 1071961176731369614) (lf 1925351) (lf 3375425) (lf 127555966140472))) (node (node (lf 5033517067) (lf 17114325151) (lf 69826438324303) (lf 116558836432926)) (node (lf 10671579283) (lf 7583965263) (lf 9298262528114529304756) (lf 1966192)) (node (lf 128104447402121) (lf 104576584825608356753915930) (lf 3227907) (lf 11812470832)) (node (lf 1466419) (lf 16443547813) (lf 3391829) (lf 1466419))) (node (node (lf 927828394254614662) (lf 869299194305052832) (lf 62129856946257) (lf 105564391079976)) (node (lf 8191210140627843104918) (lf 1744981) (lf 13872496543862660726840) (lf 123157785346106)) (node (lf 12685025451) (lf 794717) (lf 3408159) (lf 91270471270436)) (node (lf 64324987297813) (lf 108807751488355205487820840) (lf 3228003) (lf 64324987297813))))) (node (node (node (node (lf 1161938600137375748) (lf 134702859460757) (lf 128108608430249) (lf 3228009)) (node (lf 3288440841) (lf 11953940565910847266820) (lf 13577312605488242360368) (lf 139649252048936)) (node (lf 15100813471) (lf 9003002018649834406084) (lf 136905708437720) (lf 9372062984415078187066)) (node (lf 15906250917) (lf 16980386013) (lf 3195173) (lf 1044925280483213348))) (node (node (lf 11074084997) (lf 11585104751532957843482) (lf 7315742763) (lf 3506553)) (node (lf 14295408787) (lf 114912455598217) (lf 68727329415253) (lf 7822284277342989189172)) (node (lf 1324114368224616454) (lf 2023635) (lf 17114816747) (lf 1827004)) (node (lf 16040583345) (lf 1013431976714764496) (lf 3227955) (lf 114360618450986))) (node (node (lf 13356032135) (lf 69823350956091) (lf 16980484331) (lf 98966650126366)) (node (lf 87970997764232) (lf 131405666967751) (lf 139104933028021) (lf 1572928)) (node (lf 26940786647049) (lf 16711950553) (lf 14093884496544902398014) (lf 114358739402766)) (node (lf 7583703081) (lf 7852630117) (lf 3547567) (lf 13960183888))) (node (node (lf 1155085) (lf 175926223028280) (lf 140203907735783) (lf 102265185058846)) (node (lf 156132396138508) (lf 123709085573321) (lf 8523800679) (lf 131955220676686)) (node (lf 1044931881915957384) (lf 1810587) (lf 3293449) (lf 1310776)) (node (lf 133052988022930) (lf 16040927463) (lf 3391835) (lf 133052988022930)))) (node (node (node (lf 1138823) (lf 1098981675319574676) (lf 136905372803273) (lf 3342701)) (node (lf 1225023082331226120) (lf 125357748953220) (lf 132507191877809) (lf 131952670539816)) (node (lf 1351717) (lf 729159) (lf 2056315) (lf 9298276011418640646208)) (node (lf 12684927117) (lf 1040479) (lf 3211559) (lf 114360215797796))) (node (node (lf 13221601413) (lf 9224227824150619963546) (lf 16846266603) (lf 3391869)) (node (lf 954862087049461892) (lf 8560262142083443769480) (lf 68727597867061) (lf 123157382692916)) (node (lf 126455112851590) (lf 9076798002143725928598) (lf 1711436586065756252) (lf 90169080578056)) (node (lf 12819193999) (lf 1013431976446263456) (lf 3178809) (lf 12617908272))) (node (node (lf 11342520455) (lf 140200686117051) (lf 16980484325) (lf 7822230222052832739358)) (node (lf 118757994446984) (lf 8781650092566125297862) (lf 139104664461525) (lf 138551351017536)) (node (lf 57727112224777) (lf 2040025) (lf 140204578824383) (lf 801730904363253796)) (node (lf 1581233) (lf 15906709733) (lf 3424585) (lf 16376103028))) (node (node (lf 1171471) (lf 106115691421873) (lf 16175194319) (lf 131951999451166)) (node (lf 156136825323532) (lf 123159329751240) (lf 17114783987) (lf 138552693194836)) (node (lf 163834346430474) (lf 1728667) (lf 3293461) (lf 1044939577892864062)) (node (lf 31339638579221) (lf 16040911047) (lf 3440993) (lf 31339638579221)))) (node (node (node (lf 2483101701) (lf 66524816023605) (lf 9150666052579048063144) (lf 3408241)) (node (lf 12013707411) (lf 13490512007) (lf 1085497268139327664) (lf 1474612)) (node (lf 1315106070263537668) (lf 679959) (lf 8523833459) (lf 139651399532616)) (node (lf 1062952877965000844) (lf 2089183) (lf 3162411) (lf 103365233541158))) (node (node (lf 7231862348606289805445) (lf 139100906021045) (lf 9224444023324234301610) (lf 3539325)) (node (lf 1302679) (lf 15772246155) (lf 64328208916533) (lf 109963645616186)) (node (lf 22542605918217) (lf 6510288969) (lf 1139548161054703836) (lf 12617580552)) (node (lf 16040386703) (lf 1892581) (lf 3391803) (lf 12617924658))) (node (node (lf 900812293645844612) (lf 12819325087) (lf 69826572574823) (lf 102265185058846)) (node (lf 221203) (lf 5436465225) (lf 9298276040563618513108) (lf 1687630)) (node (lf 92919941079177) (lf 1007691) (lf 1148553160883421374) (lf 11409817642)) (node (lf 12953460905) (lf 16443613413) (lf 3359055) (lf 130855843250256))) (node (node (lf 10671480971) (lf 869299194305052832) (lf 17114718415) (lf 9298275992726942973982)) (node (lf 10551960982613777399822) (lf 1745107) (lf 13872496543863466164280) (lf 139653010145376)) (node (lf 12550758539) (lf 9224371956932425629850) (lf 3490077) (lf 6494001601647080685604)) (node (lf 64324987412501) (lf 66528037642313) (lf 3539297) (lf 64324987412501)))) (node (node (node (lf 2483200005) (lf 1405189058732695604) (lf 9150666052578913616040) (lf 3252619)) (node (lf 5704425477) (lf 99135754527527676485877828) (lf 16846315699) (lf 136351522422836)) (node (lf 15369412773) (lf 974871) (lf 16980599027) (lf 131956428636256)) (node (lf 12819243179) (lf 1585320401457348696) (lf 3326251) (lf 104464745218086))) (node (node (lf 11208302727) (lf 16980091061) (lf 1639371844329750628) (lf 3473791)) (node (lf 10805764245) (lf 100948774286038799349235726) (lf 139104664576213) (lf 123157785346106)) (node (lf 57727649128487) (lf 14564368585) (lf 9335178535360133824700) (lf 12617613324)) (node (lf 1071961176731336846) (lf 133056612319460) (lf 3408193) (lf 134153036005432))) (node (node (lf 9597722763) (lf 1144019871287689374) (lf 69826438291535) (lf 123155906297886)) (node (lf 10671579275) (lf 62128917192777) (lf 9298276040562678857908) (lf 2031736)) (node (lf 128104984289445) (lf 1827037) (lf 3252619) (lf 103366039699506)) (node (lf 1378164161628233746) (lf 15369543845) (lf 3424597) (lf 1378164161628233746))) (node (node (lf 1006739465) (lf 106115624206496) (lf 62129856946225) (lf 1376296)) (node (lf 8191210140627843104910) (lf 64327135043605) (lf 13872496542763149099064) (lf 139650460008506)) (node (lf 11879669901) (lf 8389369941) (lf 3473695) (lf 792723698129174564)) (node (lf 11363716797751741530148) (lf 108807456308923179341512744) (lf 3309923) (lf 11363716797751741530148))))) (node (node (node (node (lf 1106053) (lf 134702322458773) (lf 136905372803301) (lf 3342697)) (node (lf 5436219405) (lf 125908377215173) (lf 13577312604388730732592) (lf 8265006128515753967656)) (node (lf 123708011454623) (lf 8117540287063797563540) (lf 1121531563521933528) (lf 9150539929242110165056)) (node (lf 12685025421) (lf 16980353237) (lf 3227941) (lf 11006312484))) (node (node (lf 13221568645) (lf 11585104749883086422042) (lf 7449960523) (lf 3187075)) (node (lf 12147925125) (lf 128106595131529) (lf 68727329415221) (lf 9150449850652492824628)) (node (lf 1324114368224616454) (lf 2023623) (lf 17114816699) (lf 14966833214)) (node (lf 16040468623) (lf 8302034753247350751392) (lf 3309875) (lf 1044931877552980016))) (node (node (lf 7305658333200028598407) (lf 69823350956063) (lf 139104396091621) (lf 6862999530218191224862)) (node (lf 972865490509791368) (lf 131405666967695) (lf 136905641205973) (lf 116561118134336)) (node (lf 57727649128485) (lf 1843417) (lf 14093884496544365527102) (lf 103364025581588)) (node (lf 7583834161) (lf 7315693637) (lf 3178821) (lf 15570796648))) (node (node (lf 106507) (lf 175926223028272) (lf 16175194343) (lf 8264979101420431556638)) (node (lf 1279072873453092876) (lf 132506252353743) (lf 16712130803) (lf 138552290541646)) (node (lf 1044931881915941000) (lf 2056415) (lf 3375377) (lf 104466222415934)) (node (lf 133053390676114) (lf 16577798375) (lf 3318163) (lf 133053390676114)))) (node (node (node (lf 1204363) (lf 1098977826827436180) (lf 136905372803241) (lf 3162479)) (node (lf 1225023082331209736) (lf 125358554259588) (lf 1085498367919587504) (lf 9298239969427482083368)) (node (lf 1315079681179164676) (lf 974937) (lf 8523849851) (lf 113263120072776)) (node (lf 846773498378748044) (lf 778271) (lf 3227943) (lf 792724797640802342))) (node (node (lf 11074183301) (lf 9224227823600260169882) (lf 15906726091) (lf 3416479)) (node (lf 1237015) (lf 1663051) (lf 66528305913909) (lf 138550545711156)) (node (lf 1384489) (lf 6510288981) (lf 1711436586065690716) (lf 96766150443016)) (node (lf 16040419471) (lf 876647) (lf 3211577) (lf 104465416306736))) (node (node (lf 11342520453) (lf 12953575583) (lf 1135039063399416036) (lf 8855247890182446678046)) (node (lf 118757994430600) (lf 8781650092016033906830) (lf 139104664461493) (lf 139650862661696)) (node (lf 31339370061833) (lf 761931) (lf 1148555360443678942) (lf 855774099891798052)) (node (lf 1974449) (lf 16443580645) (lf 3244363) (lf 129755123646526))) (node (node (lf 2080497675) (lf 106115691421857) (lf 17114718443) (lf 138549069316126)) (node (lf 1302559) (lf 131956429430990) (lf 17114783975) (lf 139652204838996)) (node (lf 1532075) (lf 2056395) (lf 3375389) (lf 12751994942)) (node (lf 64325255864371) (lf 16577781927) (lf 3473761) (lf 64325255864371)))) (node (node (node (lf 4630585349) (lf 66524279119913) (lf 8855486620552901755048) (lf 3457393)) (node (lf 7748434236364146507923) (lf 1035941177416278150) (lf 7852679219) (lf 113261777895476)) (node (lf 12148088997) (lf 778263) (lf 8523833451) (lf 9372081006510169096264)) (node (lf 1062952877562298508) (lf 1826975) (lf 3195179) (lf 1044926379994841126))) (node (node (lf 2617319431) (lf 16980091067) (lf 1941613) (lf 3359103)) (node (lf 1237127) (lf 128656686538890) (lf 139104933028083) (lf 1523770)) (node (lf 57727112241189) (lf 8120967257) (lf 1139548161054703804) (lf 104462731952136)) (node (lf 1071961176731369638) (lf 1925349) (lf 3506491) (lf 104466221613112))) (node (node (lf 2885787659) (lf 17114325179) (lf 62129856897103) (lf 105563719991326)) (node (lf 483355) (lf 62128917192783) (lf 9298276040563618513076) (lf 1736788)) (node (lf 128104447402149) (lf 614427) (lf 9408965512754617893054) (lf 801737501433020464)) (node (lf 16174686377) (lf 15906676933) (lf 3457359) (lf 16174686377))) (node (node (lf 10671480967) (lf 106115624304816) (lf 1974385) (lf 98967321215016)) (node (lf 10551960982613777367054) (lf 1990867) (lf 13872496543863466033208) (lf 138555109113976)) (node (lf 15772115115) (lf 6510321749) (lf 3522845) (lf 747687701855387684)) (node (lf 31339638464533) (lf 66528037642281) (lf 3162467) (lf 31339638464533)))) (node (node (node (lf 4630814725) (lf 1405189058262892584) (lf 1925227) (lf 3408249)) (node (lf 5704687637) (lf 99135164195684672269221896) (lf 9224480056519836713138) (lf 138550545711156)) (node (lf 1026919682362613892) (lf 1777863) (lf 16980599019) (lf 136355548954736)) (node (lf 11879669903) (lf 1585320401457348688) (lf 3178801) (lf 114360350015526))) (node (node (lf 13355786375) (lf 1135012671898730676) (lf 1639378441399517284) (lf 3506559)) (node (lf 10805764233) (lf 100949364644900102929465358) (lf 139104664576181) (lf 136351925076026)) (node (lf 31338833174537) (lf 16711885013) (lf 1139544861982818492) (lf 104463000387596)) (node (lf 1450033) (lf 7315726437) (lf 3440961) (lf 1540152))) (node (node (lf 10403029131) (lf 1581121) (lf 13503521126143666995278) (lf 136350046027806)) (node (lf 12550660251) (lf 6510223433) (lf 2023543) (lf 2064508)) (node (lf 128104447385737) (lf 1810643) (lf 3293443) (lf 11946688562)) (node (lf 102816485367955) (lf 7449944167) (lf 3490133) (lf 102816485367955))) (node (node (lf 3288457229) (lf 106115489988768) (lf 62129856913457) (lf 116559507521576)) (node (lf 8191210140627843072142) (lf 102762089264516544363790356) (lf 136905775554793) (lf 8265096210403906191418)) (node (lf 11476967565) (lf 761941) (lf 3490079) (lf 8560081973902582349860)) (node (lf 11363716797751741415444) (lf 136905372803303) (lf 3342691) (lf 11363716797751741415444))))))
set_option maxRecDepth 524288 in
private def p14807 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x141246ec09910d9236e04c80c88a3f147c28e83bc8b9b188c2e64263918e098a2e2c5f510d215de2e2857691b30e1444448598a362162466c51b1199235e10280c891370e3428c889a8c6f18e41c686370a89207e1c8881e919b0e5423588cc90b30e5442c45a58c3a1692312c62509f5235628d88d3872a13a442c48d186f6214628c80d704921f864288311061e1f82467c4c50a0513461a084d0919b096c2a948cb872e0d9412d80fa85ff0bcc17f48c9872e0e141a38105075122661c78898918f20842de42a185220a82430c33f10c115ce1bf8572918b14241f4832c918713a428248c1813e03a245fc09f0ae5157e00285e70abd21fe29088be89a3134443f430985ea0e1c18448bf84ae18622b8c62f0ae203aa45ec09900ca039a45dc2350ed522e63108623115d177e2f985de8ad717142b545d58c72175245bc521046a131429c480d872204144064619872a186245ac35906a203a20fac1f501d1218617a886091670bcc199809f095e0dfc180484b8712220442587da8c3311ac2a946178c32185a458c32306561412280c4eb07fe1402445c389111522be2df826a90c3130c430481d903a032a43fc2f5070e21fa2f8c5f10be61704135488b9116220240dc38f103522b617a887e915720fc2de47e1871a1f82448c89109ed21061c68840915312b441448a783a609da452c09f06fe12bc2b948a38aea17cc31948a18a26227e256852c8fc31f84079489d85e612ac180489b89c20914420489981e6206640c8268902f205c133489780fe099a44ac09901d1224e317857101d122462ed861e90530e2419b8379105116d631785b4911f11bc446c4ed09de0ef2445c84b04d10c261a0830891130e4417483430749170e2e285c2910f18f42ebc6190bad22160e3826a910712b427b4881866e0dec1ce47d9872e09643ec487f81560c2243ec33907ea13ea43dc40710f60ef213cc24f04f121ee220851f0a6920c6069850f0492203e074880f106121e619a82df073521861c383088af316ec2e086390be615e42f8886101e5201617a88048b0317142c0487789d6139c1de48758b76170431c85f30af217c407983530739206e40d80f2902f205c31b4873872e203612a880c90e30e5412980fb06e61542429c8530af121be29285230779127e17b8523093d21b617a8308860b0bd4182486b8be617c2434c0d701d1219e1ca825b08d61552432c3850a71209e203882690c715e431c85bb04cd2186188839c90bf1ed43c481eb0f7d217625c84c710b711bc23983bc899312ec26483bc90b311ac2a7457385e615ca42bc3cf09b51196289852c88c3118423283bc90ab0d340644851871a2142429c6390bd120c61c6883090a30e742f48639106315e431b883090670e0441948438722210a427c377109b0994425c5f10be61702424c349081a1422423c5e9108b18e431b417782ee0ef2419c2471065210e19f8383075121062a286370c7216ec132483f8c5e18b241ec38f04860364079483b8c62177418048398a5a1f9c1bb482d869a20b22eec6230bb91fae1bf82f3065e0c043f58376906f0e3428788150a8a20d6316862f0c7520ce1c6850f102a18b4317857b0c7620c6079831d0a8920be12b85508ae70c042ee86230ae603a2416c103016a0322415c3e50a9d20a6296839d0fcf1f9c316482789d20e541ff83bd0a4a11842a7482585ea131c21983bc904712dc26083bc8aff17cc2bf48218c5e15c240fc38507512076024808c8c4b17c42f986249037099440cc579102f18e42dd48158a1e14b2409c0e9102315e4407c6390add203605a87d8874f0e441d3480b89d2132c19f850487e3007c08943ef87e20fbc196404587e20112181c3d906061372404c3d909ad0e8e2148806863f0c7c19083a28b5f161431485ae900f01640b6480587060c22401c7fb0b0517262f385c8887f109421f4801852a00423ffc2430c89142e19e832c808b011409645038a060c8428546058c3a1812071c0e301c20042306c5990aba04922d1c6270b4514fe2d2861d0b3114de29b83630a7d171e022832c882b0f9420a4559884a15622cac5950c4e171a2acc057087a18242ac859502d9158e2b1860c8b17189c2c545ff80660f7408f458f8c1210f22aec55d0b1d10be21784250b3a113e1d985630bfd0b2e02182cb07da0a5a217c42502d510b6227842d085e0dd23fec1c90b2f162c313859e8b1b163431485968adb168c31385ac8ac300cc1ee828c814302842b0856c8ff7189c2ca45878c3a161a08ac3c9003a04522fdc55d0bf60eca3fcc5950c4e18221d3c38306760e9a092c03902491fde31c85788feb0f5c29a464f8c9e1c4c16d870e8c9f0b8416a87188c9305940b083d30825107627084fb04d2188431185be87470e441d1854f06de0b3220dc6490ca20fd432743b5883a0ed420d47f387220bd419d832c8fe30e441a283a88fdf0f840934433886610c41ba47ed8696032a3f5c5eb0bb718bc2ed47e98ae21f9e31785ea8a970e54196854b06e90c5e18e83170a891f96290816f046e08b23f1c5270aa514f6290853c8fc31514115c57f0be618fa067c0d7044503160678323018908a6115837304511f7e05c80db02011f761e784128fb70854132444d888a11341de47d981be03ea1bbc389065e0ddc1ce4095812a07923ebc02900d5) (q (ReplayFast.packedGroup 6 0x5b24d1c02300a9267e1cb899f1343091c1228654933f0e541cb86c30486198a393c727072a0e5c12e4123839216842ae81228b4b125c2d281dc933b090c33c4999806e2662401c037024d043e401810e933711fc1ef83fc807300e44ccc3e3024d1fbe01c87ee932f142428283ff099126562f3859287530d1c1d44993869a14224c8c015022525f61528560921f0a4416982bc8e3312640f2470f804225f231ec71305a61c6216ec2d705ba1c3a1cdc33f070e130c1824093866a0b4c1cd40618126018400844f386720fd427942bb85ae116431e8543061e0c641cd890f057518f631e863f0bae21ac15d830d073521361bd884d0739263e28380cb131b009c1e882a70519262e11d89869313075413b4987839a09da4c2c56b0be9260e08180fa93030fd43e3481f8212207a3fac387099a1fd4182462581ae183a076c33707ee18941ce40ad801e02b2072c0e506a603b24bfc3370739111e1c38447099a14d2016c02d12fb0174035497b85da0b1e24a82c7091d00ce0178033060d25e619d8383075125de1ea84d692eb113429d497386c60d94116497188d615542a9832109de0d8c183886d07b221ba014c029005a0c1a24ec22d093a08a24b7c88d0aa9223e2a8888f0aa503f606f80fc8173036c05c80fa92db12cc3f5496b8b960a0a317c0db0c5d25a616382ee92cf00840354891866622424b2c44b0a75240619988a490e305bc114483981c2079205dc0bb10710c8e48083a906420c8c438490186ca0d8c129890104a615424b1c24f01fd256e118895a92c3112c29b439386860ba41c9495f895a238a1f4c35107390f9e1f483e7065907ce3e687b503e61e224aec8ef10290eae17383aa92b7092c4acc16f0459255e0ea819892ab1a74255869e92a7035c1c080ea92a30b8c1cf48ed86f623b24a2c37b128a0e824a7c0d701d520d628782490c4e20d42a2494d8aea16da4a5c37f128a0dda4a4c59d02d9251e287883a928b17ac41088ec851f009c147494388d615524a0c24d127f11ac1d6493d8966119249dc3f3090924e61f2886e926f0cac08049358aa2155446185090a4a148c1f283cf0779102e27084f6880b101420583bc8bc709442a845c98bc61724141493388221422498c07301e105160a287a88b97172c2c4492f90da0c1429a80a907ae0a32496c0d301e524ae14b832c925323b43f4839c924f21ac1ce4501870e130c28049258a4e155a412c821107e2092279c5d10b9a13ca479c44711e5248e1a6891f01930cac0644501869a1402490c07301e9247e1a6891d881e142248dc40f0a052466080858f80ea01dc00843b38766163a48bc42306b5245628d891389d2153a204c409077924461a680ca921f175c2f740cd816a0332486c2c1057e0c6c1ab80f0921721142ea850f08b2150c18c82c0921309042288556920f11cc2378822920b0a042508304893b127404a490388d6155a480c32b01f50a7e2e6829e867b0cf42638287060923e628784e111f123fe12d85270aa123f6287854291f70c7427b48f988b2150a448c8b3095e22421aac3550a8523de1ac854482eb05d41164621867618822fcc421077e0ff421e85f90c0523d628784e10a85237606f8100917f1464219c4e10a890b2625088dc856f10cc16482b691030a4415e45d387f6174c301487b868a0e9243cc37b073a034c2f487f701e121d6423839c907302e4008483189c2209e287854486e30dc41674825916a14b231cc3f30a0d13761ec828c89b313741dc84d88c5f02e404b455f8abe178a314c3d10519189e1c0846489e713cc18c829c8c47008c0138306807f00fc196462187060e9230ec4b9104918461a688268c1f0dfc45f460b86f220e2303c381106117f61c488748af30e242bc45f3871221e21f8c3cb07e10e861c4888081eb0e3c07a438b87120e8215ec38b05790c061798300873f0e241cf4545871a1512078c38f01e103de1c780f68a8f0e342a34543871a150a2a4c38d0a910b0e1c582c285830e2c16042bb87160aea15fc38b057d15a62f985688aeb17cc2ba40058c3a00122d8c61d0b61174e31485d28b0b18a42c245f98c52182a2e8c6230c4116e631785d08b5718bc2d5435b8c720d6a2d9c6390b65156e2dc855a8bef16e430845e78b72181a2e5c5b90b950ace2f382b28acb179c2b243b38c4e0eca2f2c6270c1d0ece2fb83b28bc717f41d945d38bf20eca1adc5e306b517462f2835a8567174415945cf8b9e0aca2adc5d3056500162ad800481e70e3c079439b87120e6a415c0b501f51f8e1ca882a875b0e543f1409785f2025a1d5c39107550ea61c883a8874b0e441d2430785ea0c1a185c2f506150e4e1c883ac859b0e4c16642cf87260b3a2abc3950aad153e1ca854e8aa70e542a940ff872e03fa07cc39701f103ee1cb80fa81fb0e5c07e4551872a15422aac3950aa9127e276849e8fbf0e5c3ef45018a0a140c28084e710f504061cb8100905713bc41548f38882223241dc4b3107523c61c0886891cb12cc472483b85e60e0441d48ef8bbe18ca476c0d301d123ae1e9841691d313a441748e78a1e0e04296483b8a5a027c41d482789d2141428484bb104d20be1ca8527105d23961c088be8fb302d43ec439d87120e72471c51310512386270850f070212b427b861f0c5b18bc316852c85430b4c15048df898a) (ReplayFast.packedGroup 6 0x3d418d831d06ae0d6416188870a9127d6069831e93e7071c2f8895092930c3c41b46a986f60e7206cc0d9048603d218bc247062d176605783290d51156e2ad8948862f21143fb8316889f17543fb844e869f0e7c1c5834f0bb127c61bc839e8c7b0fdc31e461984a21862497c387125d16de1bc85b6913313a444c49ef88c61322494c3791251278e12386ee8bb30c442ec435386a60e7a2ecc0730bb20afa492c9e30be90c5e07a80f706b20c5a31bc257124918b631685bc8bfb18dc2dd43e9848e16ec2e085fd108a21ac1f483168803100428442f98a1e14ba17bc2f905ee07924f6c4070a05201610c880493d70de440a49298fce14ba486c8ab0dda12bc34f41e785f20bdc0f346e585c60b643724883842a220a3f6c0530fd9242602480ca889f01cc48642d38946113a14fc257111d024e169829f01251f8e04c892882eb038c0ba80108fbb08f418a466b8942102a2cbc4df121114d6420866b04c90f363f183cd0fba14d2090c597024127a62fb859293cf026443444dd860e13744364927924e170204bc0a3012d159e19b8566806b0d2c054803493cb225443645678b761704422886b0acd19ae2de882111690fde123866a84d3070c1fb826893bb034c40d49218942104a46dc13b13311d661308758918f0fdc0e184848b5b0d8c2a8421b8b5a086a096c21711c101060dd804102590f561eb83d5060917662ec858101e1225e08b816f0466064231fc267118e03aa2bfc8171381159e1f48432812f038404b450b80fe03aa064c0c90ace19042e1863f0afe18ec4108247112d0e9e06c850a856f0df4255846481930e9c36c89dd03d20adc06485a70d8503264a280990191028604880a0819303244ee81e90d6e0ade19b88fb0bd620fc2f485b30fee0de415b453f83961d6a1d3c921068e27740f483a709561adc1c0824308ca14fc31587f711b514fe2bb86350ade16cc3fb8381056f034c121851308ca0adc41e822501ea088c29784a3084602c402c853e93c7170c133492193ba169e119876a874f1b5c4ee80ab074e0e0c1a3840910da0f6414680c4814302842d3489d81b2248244bc0d3070203ac44b80f490c7090c4f04469846621c2144c02900d500d61448623005200cc01a431f90c603ca166c31f08d20b9c1b08363059a0c9c2a7468d866e23ea345c37d11390fe6345871307f21a32345c3f707ea1a2a4f0c513083310642964461838e01cc23048db81a603cc07480af11b527764ee8694853f0a7c2f649df8a1a20a24eec2150ec923ee1bc839c8bc3170c2f0441d895a085413285bf0ba222bc20e8353103522be18888fa853b0a740e388ae8a7f077429f816c93b3097c4ec49db84861b02404c307101221b24ecc23f0ed521f645180ea88db11b4247433982de064a064c0c9105d0a761fa83390ba20a7418c887c93af12b43b449d5838609aa49fc333095e034c30740ed843203b2482c2430d210a5605b82949137133c25f83bc90630b9c3104819842a226a1a1c0d90486206407a42e586860b941d2480587ee13d22b3c247106113f612b893e88270cec40243ab8ace023214ec5d10b9a13f4482829c863f11a417383ab063e0e921e6c3cd0825135610883d509a9274e266886c92cb146c4b247b3805626823a3c7830f6607c43a349d187de04b24e7c3e7082505960298164805f00bc08f49cd85520ed218ac11704210a9619d880509ba1022146c2a50c460a3214ac2950629092635e82490de9272e08b818e9393059c0b083eb0fb9255e08b89568c530a8c314489d8666227213ac1cd04e9271e21b819493430f6c08f494382de06da1bac375128522ae25584ad0d31110e22183bc913309444a14709849a09da354c0f100da0b3a352c3db09ad031e31180c68cd7090c361463d934218f4335441d84ca206c2de8359107e227a20cc8ab04cd09a6123826906221072134c4e1048e09a444c85bb06b218da1ddc7f7108a03d41ac843283bf077c25684ab0d49077e35484af0e11025e0ef8096876f0edc1dd8418812f02cc04b40c986420322023c0b7008d18f6121863c938b00ec010805489eb13d418784fc93870844104849903cd03f612a80fc8feb146c2a8888f06421fd24c4c4ed03c918f612286628c1712cc30542dd85ba18f24c1c239131120ce0698832918702d44c1481f868a230a204c33b08110c8e1a3881e820f041c191487b870a21ea4e0c519048a10ca24fc1e1093d08060ed822702d206541008192936f0ccc41d494b813e252a2dbc50f048e1f82285c2230b6e16d42bf863b136d118643180f4871f04244bc437589de13b443784610aa50c5617a850a856f1fdc1c78513107a036418a835a80c70dd403182b689ab0844104849909a920ee47283591075262e128898a937f131429b49bd86760e0c18249bb847209fa4dcc4e9132526de06c82490a8a26d618e80f29243092449049b3867e0c1a4d8c4c5135f0d344614531822e082a204c383060d100e201840888630f9421883bc8a570d14274893486a314ac1a8853090a70e7c42980f4935b0f54108446788ce118c1de416b885205aa4d4c15b13510da61b4836712b1267e15480548e4f00f401d81b88e4b1c9411c82330e4e267c1ca83970cae1b3c12486b28e4f08cc11c87269357168c0ee4559878e15624d4c3eb134f00f409649a5884a))) (q (ReplayFast.packedGroup 6 0x148c286836306961af430588a90d761934274833d0797216c2aa434b8696034c1c082430a4e14341b188890db622142de8821107e0fb4074852d05921aea022c51b0a4e112402289db07951126291852703c501163f7834d09d2146c02285090d06148c2928402808b1fbc1a684e90a4e146c12f823f0a460dcc1b7836b06c604bc10987610f6e264c22783cf09b611243a38783018202f4398854b026a01143ca47ef8a361bdc3d3c51b0a4e097c11f87a68797146c1e586608f2316f413343cb84b6149c3bf851b04be08fc3c8851b06e602d4082810100da1bcc1bd80b5059e1b9c16c87a70dee219c1a686db12a2071c2f585f5104215ac1e547a7842a1efa3c8c5270a361b023bfc5270a362762389c247136a209a388c2551231169609e87ee8b1b16942cc4137878604dc1f083fc80730f8c01c89e908bd0b7e16f82e30e2512361718710885310a44cc858d02d90e2e494838a87d312344b44355848e0fa214fc527053d007e00f83548ef30e0417c4285803e0a122b6c4e90ad91dde1a0892e86fb0df449e47758a86221c148475389d60fac4c9472b8eca1d6c0a7875313521caa3a9c75b0eca04e43a943cb90d2026440e4355879625ac1f8414b8792044a0a3c1470f4e0d5409c81410efd051e3ba81470286052c3c847758eee1dd40a887788f4f04c409b87a68ca712b43294803879226421b8c37b10050c9e0e58896859f11d405a825b00f20b3c080832706e1174e37588a90d310ca61a68103019902761bf8069013a039a0b0c11702c10b061c28328840f0c14103830681eb034c07a40fd858203f21e0c3c10ba5242604c8908923f093c4c1425384a6230a48ec38111e215dc31a8464922b09444c34907849e230a433c4e910cd18a62658628909b08e44ab4629868218a2424c15f126d0cc619888e486cf0dac1b3832c908f0d741af83e685430cd415044498066047a221c449088517de2fb859c835b06b413b483d80fe1d0a40bc5190866211c4bf481191f60c3c413479382861e4a3fcc2570fe90f3628d83cc8ae301fc2b847a782661e9a29ac4e1042a14d21ecc51907b11e5e0b482268c5302ac18545c7873a0c4441e457f868a247207bc2db048e03da15fc2450afd03de22c82bf00e603da1ecc8170a8d0ba61228266855718a4281428f868a2224174840d10920e0c281832705560ab41ec828e86a7171c1a945ad821209442d646298c42104c4de80310c5103ce06988ed102203ca3c7c91f081e07443be844108c6123a1ffc4eb07fe14220bbc1770375051e3cb81470f1d19ce27489b312721542320c4e90ce5031e05a892b018e163a2f2c2e90c4104961f083fd132a04922ebc5e508bd16061a08304876302441d843fb87c20fea21fc3c90ff210fa2bec1cb031d0afe2c086410afa175c0398459057d172e122884c850b0f2c14285cb07e10b0608580b511b90a4614882d505811516069831f04ce0c742dd85bd108a208445a8544916f0e1445b4275847209d22dbc0d30b6d228e45188e690270e0412380d30bfa206c41985af00fe07e440980f487370d1c1c283a509860e6c43080a90c52140a477c7f7125923062b78821108a17ac2a2830f07390c66262844f09d6139c2268318908308f43e0471b816a095446e421f82da07042cc85b1043d16be069824701d615bc3fb8845125a0c744134111822216bc10f470d89d6139c2264707809e032a353c4cb115917c61d082190be1168e2d1839e8ceb02bc1f3467384a20d3449a43db920e2452156c349055900be1ed802e8b5b13a42d687f08ce3037c29382590459000e1f1842900050ebe2c587fb024a0ebc40343fb824e26541fd4329889614ea167c25b00f2155c1b78373059e0ca4080404d83de013202fc05f00d5193612186be816f193405b465389661c6a328c64d0ca102de05b86528c9b193433a84b30ce1193625684af0ce502de255864c807f02dc01f41df83be1c3438384b30d4d206e12380d30a1e210418e881a8acf159c133468b8956189c477868a8c931efc3c481330f3515b64c983cf135d0fb61bf88c082530d34499404d843e15b40ee4047809a04a402381bd07da1922067c513019d23de06f88f69383112c18c4927924e099a134c21904d1259611e89649197041405a88cb075123de12a87e490eb084c4ea4767866e21d44e043e98b760fa42bc8845061e23da29dc521046e14ea049c3350522024a311c62309b91d663b387590ec126fe0e485a10aba00e2306c60d100d26ce27485548e831094403400d801a002402a473b8eb61d0403f873a83bb125c0ee45938b261674001c127000605b2136c76b0ede09b43ad498582120ea20f8c7890e9207c43da49638e6a0a6c3e14853904217ac1cf480381a6214a3f4c23104fd168e4c2808a8763162c2d1880307620772030c7e911e1008e0118060926f009408fc3d3023d24ae05a810312c5031e1a080a9018d248624c81e2805f081c017406380c624da456c341115917f6287824701a60c7c133831d0bf921962ea8845057d1f9e1c08821107e23c4232809912411e161bb87e70c4d1df627584e7077a208c4f6444f869a14121f7c4db1366135a1aac77d0f0a04f43bb435387de24aa1a7c51b10c90c6e0e78467091d0c6611e89be857f0b0415f831906a90b0e16c844f0bd20d4c1a740f781ee) (q (ReplayFast.packedGroup 6 0x109e127842689cb083445e819484e31eb413887c081ff05a44e340b98172163c07f44e386f625421b8c0530189021e06b837b048615e413384e301d6021c03f837089c715bc41087f70bd6171a107c0a10c310806100820e851b035c14682268767117421083b289b717a42f585b31042135e41f8018851b05a4146449b838e24944a8449788ba0eca0a3c0a1122504c609881468627085413540c982160322146c821107e03ac2978065138d09661188986845717ac3544207846605bc33840638a4e037c1cb825911fe018c1d641f584560c4a00cc0d7019e0e0431388f112a607d400c41f383e6134c14689c883e71584103411f8056047a0dbc8230a6d050e0f987b48267119c0db4131892e050c4d481330f5204c43cc413382661e4a24bc7870f02053c09c872d13521dea0a2c1430f0e1e040a7872c8287051439981430e5d05160a4814488af092432e4387870e147425e853888930d341ff88230efa113a056c009015910c623984ef0c6d10a61c3853c884f230c1b281f0884713a40508550878b148411a81748627091c41384e309ca0c4c287838d0702034c41984270af620fc2dc877908460ece1e283b2884f034c389441784722452201c4e90142178a1f7c1e31242126c22740ed874217bc30b837b0432070c07688c70b2e222a1f3c511122e14ba062c911018a02d408543d18a4e08ba1e7c2670b761704422886b10210c961bd85c506ed018e192806287970e1c4e943a9870220921bcc105016a2152141c34d11bd080e10189a080370f1c00d8282869711e42fc414d87860534089413580ae04d4214415d87a6057420b433d86f6214c07243058e1e1cd2181c4d310d90ace32787c4855b148c292888d07950a6e06b838110fa189a129c3e10c1907662b7831111dd028614d8253008a0ab415980a101ae143445483051132076437540a18536094c02282ad0566226406b869d11c61a3405088aa85670d8c02289850d360114156889906c6261412986f106061ba40ecc34103b20aca181c0d712010ab614d8253008a09441a582ad06060cf21a5c30306960cf61b189850de2148c28d83630d360cf44db82850dd10d2e1b180d70702148c28d839f0bd6208441f80e908ca026414288ab0a360d8c2918099050a0d16329869c867b0e0404c88f10aee18d445086f0808b01143624305865e2392159c52506c6094423582b312dd094e02283050c82011412983058a4e1aca129c2530a4e1a42129c29b0702148c28d852706e614341b1830504a626143818667095a034c29686330aea177c45986ff112a0a12182c5270d7e12b44ef42b387aa0acc24743038a4626cc4dc856d08610a6e1b9829b04a60c0a14dc51b05360114366851b06c62614379429b8a360a6c33042b387a20f3c182429b85660a6c19e8302837706fc0dd433d84a226cc28d833d104217ac35483370ded0cf64d985230a360d8c06988ed07da026414286ec8567148c28d837306c60e5415989af137215b41f2861d09b50cd60e6827c85671534181837311860acc14d85230a360d8c379837b0cc21bdc0698337114a1bb43f182848607011428d86cc8567011428d86cd06c62612156c2e30db50a6e28d869e80b7035c1bc83890b6a20fc2dc82250a5a14bc213805b02da125c1e285990b3616742fd82b30ac6115c21e41f1820a0ea20eec10b0ed501160228694814307c42f540918ffe241432340198122006405081dc83e30d0416440458a36149c12f823f0efe07c402241f989d20d1440f83cf0a1107ce0f6874883e313a41b58395069a07c405e844f13260f9c1e7886e83e3149c29181e309d2149428d8363135e264c1e783ef066a07c2022c7a703e6011428d852704be08fc3df851b0a1a0e040fc852d0c6615d414d84d90f990a6e291851b0a4e0d8c142809911e21afa0fcc52703f207bc35f829391e225340674285868220220f9c241008a146c29183730a1a0d8c156829303e60a14415865f095a20a44db891d0cba196c04c834710110a160f9804504820a4c156850d067a0a14329829b013e247214dc5d30dd10a1628d852704be08fc022852306e60d8c17d83411012029405480bd01820a6c10a84ad05090a6e48c865e850b1cc43de830309ae1a941e787b90f061eec14d814d05090cf60f9804504820a4c156850d020a197c1c08215095a0cc44db891d0db6196c04c897083e707cc1a684e90a46146c28488570a0907ce28d852704be08fc29181e3067a07ca19ac4030bfd07ce19f8363060a0cd41ee81f2867b131c19ac2410a46216c4d940fb816a041407d43318c5a2212149c2ad0482011428d852704be08fc32a83810a4e148c0f1852506e614341b180b501f6041435e860b11521aec35f834109d20d9c149886d0152141c0f98403023d0a4e25084c70a5a0ef4319829310d617cc35a42ad8482011429185250a4e143412183810662084c10a899d0c9a100c274834d0a56141c35e84a10c1614b435d8633066a131c43586b5077a0e7c029829305a20ab2198c5270486034c12080450a46146c1b1833d0d6a0cc435d8341066a1af41a5880910da21744d9434b81a60e0429382410a1a026407485770c6a227c295864c85930e042868363104220fc16480e8866b0e042868363066a23ec2f58821107e23b4164c2c90a590cf629382430482) (ReplayFast.packedGroup 6 0xddc2f585db104217a42ea832f06fe1c6c07e806d0d3e1b9c04f83ed05b21fac07282ff06ae219425a84a900d2243c22d845d0b9103a61bb85eb107e239c25285e90a3a1de438d80fd00da1a5c16c83b310c9037616a888105220ac424b40d58dea03543904079800a0d3406e8078814f0b6436a40798e3601dc12a8097016a0e5c1198469039e05bc11081e106d6163c4e880a7023601e44d6813281bb025c06f80b5069a037438840b982de08ba045c26310d101e60b7823302360642002c6db000a14a400880791192022c0e3825f04ba18f43d787c1030e06040c4817b0e7e1e2c3e7836f0f45022e1ad808b1192071c34a81f90cb1022e29081c706b60e14350809f046e14ec29c87ad0e92061425b809510bd01e6008808b01720b6c074837f093618f41bf849b048a09041bb85eb104202d41bf8691013e0fb445a80d106ae040415d80790d710b6e07481c70d7a035c12282db04cd03a637a83770bd6208417440b98116001400880b911ee03a41bb85eb10420dfc24d8241048e1f9432280d107d903a60e3836c817323dc074408b8172004437086d906fe022c24d40b9800a097c05c810b11750dbe033843f13490db632e81f90d350d6e464825f116e097431e884085d31b0c06b83ed0d410b6e2de88210a4d03a633186a112961bd205cc71b00ee095405a8235012e13141e280a7042200944884071847a14c2037c2470a890136122804c800b001436d404d9066206c0268606800b03a4002801106fe0bcc0e386c101ae1be41c682450a320f6431f826708a6116403385bb0b660d6c2ad8224800b03a400286b7038e143c1c6837f05e601ba002c0e9000a004405c81c706fe18f413385bb0b7a16cc410883f00e21b0c06b851313c2033c1128869129e14bc04d80670b1a269205cc1c706fe04144ec810506f2026405380b50d8621a441085bd04ce090405c41f9848e027c2a240e98dbe03a436d419d8396272a074c005016220340e385fd0cb102c600886e0811b08cc08b816f0af901c604f81f8800b004400280710db6004437983770bea170c37c86c1038e0ba2038c6db011a01c204ec2450d2102361bb85eb107e17a442286e111ce128422784df104e022e12286b680e30dfc17986f5071a143c0e386bd00df035c122863f13c20f641338067094a12c4229845508b216ec2fd8510800b1b6c008808b01d20dfc00286f306ee17ac410869f013e252c1f688b50a461c6c1ab807905761b9a002c0e90022022c12f837f038e1bcc1bb85e90bd61fdc410808d02161d6c33080d3048e1f8418b892d013a1dbc28b807100de02c40ce80050eaa1664403408d86ee17d42b582e3038e0232110c0df04aa256207ec0790e3503a6008808b0df1023604b80b501be1c6c388806d014e1324046408b81161b6c07481c701fa17f429140fd816a03f428e837705c617a438d806d00f2242c34b40fd8d36095404f84b3107623741d4830f00f218ec47e84590dc503a612f80e90216169a074c50f04420dfc05a81c701d20cbc1bb849b05c60e2c2f485eb048210ec422883f11ba239c25084a5089e137c47e8455085e08cc3d6819f0f4103a605a809704aa23742c7806d00f2029c371891105b6242c02483aa81171b6c04586f501ab1474350408b8b4e08cc12f810b016a0d341bf86f506ee17ac2fa85ef104220fc2b58617038e126c17187ad048203f4036881d011a022c04c806900ce0ea445a80e909421294258852f01aa140c21c83f3034212143cd83e30a090d9e36083018cc22344379404d874e026c02642f786fe12cc4a4894685af257418042c38d421a6c14bc5b70a49080611b896083f312cc1d440d98fee03620ecc1050fb1069625f849e808301044a1401180221b7208fc7c104c21efa06ec0a70e0d0036010800d00d5010e10986428023004412f86110085028e0c8811f032901160c887b30329010e02288d280231b6c00880a311d2010c12f823f038e108c27480450a9e06943d6405181a60142051c3db103d01461f681d90c1d010e0e3881f097613a41a6850903f226c4465837f00860e5442d8673122609041b5886f0cea27d2021c1c7103e12840fc866109d2216c2aa89130482143420c401180221b6a01fc4370401004636c825f0022042c01f825f008a13a41bf80430aae090424d404385c6071c197837f073a17bc30b834d09d2114423a848507e6010c3f584a10a0d010e04f86970586191201fc32f06fe0e742f78617007e0dfc24d8241069a0cbc1ce85e90fee17ac41085ef0c2e071c274865901a623b4043809905ae21542ab80af06de24c42ec86b8807f0d342748637038e0b8c23740118db2004412f8045016a0cbc1bf839d0bde185c2fa856b069a13a41ca82cf04b6155c2288473038e0b8c24283f30a0e12843f58099103a032c03687df02020db406e832d007e0a5c028880080231b6405a832f06fe0e742f786170bea15ac1a684e904b6071c171846f0aae0dcc1b38101008601b403a808d0092244405180a7002105960d381b5016a0d3417b832d059610440b244c980922442237c4e908a211cc2378485099218e2293c3ed0d350b5e274845108ea11cc23786b909920b5a292c6f312961a7a291c65d0c8a198428ec09f12d914462e7835a85af141c16b893a8a0b00dc2af44d78b6a135a277c23b0ed5)))) (q (q (ReplayFast.packedGroup 6 0x12b418985bd075202642048035004e0e040e38695042a12b418985bf0ba213d42de883f06a210dc410833106b203ac03283f90ac2072c19c4035870600d41c88413050a13b424c829501c60142062c4f509020d42058c25b00850276119822080b70e0c0f8405184ae05bc1e8404f8702034c12388330a1e12842098099101d00ce12187e70f2100a601480330325010e156888e804f1b74002c005004e010c02786d70556130c25080510cb220cc36f4051812602c4370404f8086016c01386590db6013c02881c7013a01bc04c88610dbd02761cd86f880a30e0c35384e90142207c42e854e809f013c0e385fd0dc1013e1c080d307061a9c27484230142207c2a78621048212840e3846113ea218c05787f3058a23a435c404d87020132021c051008614040288043004e00144e0825f0dd20dec32d88d513c61a6404e8355009e099404c8213019a19fa04ec8d50ddd0146013809d0086014432c80b10dbe16dc37040518cb21bcc05886f510261a6a021c005004e027412f810b0dae010c36c805104be0dec08586db0936071c4f982470d421d6c10980e880a30284274837b069a021c36d849b038e25444f982e3048217ac2f785571042185c22888ed090a02641f988550a0e02cc25c84c70e3201440fb81ed0e9a1d740c0875680a30144348404384be042c32e837b0db619144f981c70a7e010a05dc46702ed01060b78040816311ac0a340a5845220e4116409d80b6024e26588b101c9014642d8636809f23b40798821062208aa013c027000a1b5c024c1051085009e00280d5004e012436c86d710c2026405886b68093009c06a80050db21b7c04e86b6804f23dc00280d50dae1b6405d871b00da03f401380b506f60cfc12f80a50dce0b641cf85e90bda17d443285cd0ad6116c22c881d0db6070434180c506e2012402786d30126145402840bb8e3601b407e8027016a0cfc12f80a5014e27c42f485eb0bea175441f856b11ce1de440e81c1038e1a5433e86d5094e0dc406e86d080a303f438d80a5016a037c388862f081e0744036805109be019c3ba84510175014638d807501fa095419f82f5072e01440b28942804f02d40558629012e244401380d081ab016c06a86e081d3072c34240e5899602ac3148911131a140a06ac6d906f613a405a80d501420cfc43382cf04b6155c22886db0dca071c4a885ef0c2e12141f9885d0a0d035619f84cb0156263c31440d181be1c4205dc2ed0921029605280a90b1d02c6122837b0a322304434409d8a1e0dec12284db1182204426b863a81370d9406889e481170bd41ea842c80b7001436b4051872e02ec1a9404d848e16bc2fe807f038e07d407a4005800a1b72008c845104d0016002805b01620134008865901a6091c34a83ed05ee15bc3fb86df10f60b9c16086b7113a1b52008c04d0162016c002801106fe026c04e805110a2252c34840518136091c069837f04be1a6c04f805107da15bc3fb85b3108a097435e892d01ea146418e806d044a088c2a4816903de11440dd808a813b02c4008800500b6013404d809d0162091c1bb85e9062e0ddc2f5882101a60cbc1bf850b124d027604e809b048e1a6c02884a1040103360858922813b026c14b824705860bdc379409b81aa18f404d809d0cba033442740d58136198432e820109421fac04f864a819b084c322409d8cc21e3c321409b8a52148a026c011000a016c058809b04be270432c825d009a1b7c12388330bfa206c250814f0272140c39b89a90f390136002804d13821b7a026c0b1000a016c04d809d0cb2091c1bf850f019a013433c40cd8afe246c26f84a1106d027604d80b100b6001404e80cd13820d9a066c0b10bfa070405885b70a1e013435e409d80b6026c0588005013a27041808668813b016c008809b0c7a02c404e867d03820f3c32e409d84be026c02d801104ba18f4085876303d20014097840f022e1db43a783c30221026e058805b000a027432c828f01361b7c12380d306fe0bec41984a10a06113c20384df0516209c11987c30c760bf4449409d8162001402d8659048e034c04d837f013a1bcc1978377124e17a42f58571062d02762db86d88137131414188cf046a101c29b844110ed01e643b899680d3042c3ac406789d6139c221405b8022001402d88f7138223241bf878f00f2019c19783770bd62084034809f10d21ada034c09d0cee0704493406780f20dfc03380690d5a027c34081c101161bea03cc37f0dea0cbc350809f0dfa189443484a11042140c2f5840d0be61c52034c68104261a6a033c2450d79016e002805b020a019c43989d880cf02d408281f106ca03e41c9834d06f2033401d89a3123608143b5405b800a004412f806900ce08fc03c80d5065e23ec2f585e9108a16cc28e82f30136016c348409b865e23ec2f5883f104217a42d9851d071211dc1bf82f30d46035c289846511e20f9c29784a50962026c0e7828d087a26ac30440d586ee17ac41086c101ae0fb434f40798de61bd435e824505ee1a6a02dc50f00b5019e058838d03d201a41bf82f30db20cbc1bb85e90bd616cc41080790d82035c28c82450b96253c2dc8225124e019c215821e81270a8422e83c1012501e636c83770bd617a442285b305e6143c35b805b81ae0914111805b0a8d01a60028477002201e406a86d901d2) (q (ReplayFast.packedGroup 6 0x7ec3c6402988d6003c2768431014205bc221808e8027004c02080c70bea170c2f685d10bd6176c01383370016018c03a824704c2190c322840b10ea22cc09684a10db6196c01a866080270104031807504c2004c11b87be8027010406380630bda1744013833700261b6c0e186830d0a19dc41784df1105004e02080c7007e018c03a8261048200cc04c81bf01a617ac0138029015e1a8437c8341095a004a03ac0c70bea170c01380d504ca086433b403f804e097c00580d1000e042c3b24019804e0adc00c401385920e0441085ab107e03ac1a88065086e0ce408685ff03fa0c1c0ed83650171002e0058041004e004c1bd87670d6d004e01f809703d2037c06385e9108a009c1bd876709c202d4119809d02de143438885430026046c04687a10f12043c0b5403f91ee03f436f80c70bd620fc2f48845004e27ac25688f50ef2128c210869711f2125a005c04100161b8401f88cd0db6146c16780c70bea170c2f58821004e0dec37281c701da0c4c03a886901321a5405387dd0cf9029e26780b080eb001c3488679047a072c17787aa807f002c37080750d6e023436f80c70bd620841bd894f00ca21a404c80d7107e17a42d980270a26238c33e852f0942072c08b803e80eb096c0508695018e17d42e185ed0ba2009c19b8215110a1b6c235855709be220c36f400b8dc2081c41784ed01be01440f2809504aa1c6c03a80fd016a20bc190806d018e17d42b580a7103a06fc0e3800b0db502be37c86a10a3a1bba005c029001611ac31b84ed064210c40b78943088601ac0c981550195023e00584ed050a0d84035843503260464446408d83820392038c11702c5018e06385f50b86009c07283130ced01361c088a08083001c36c4035846e112c2144029886211ac0e78040800f018c014800701ea009c0e380e3048e09a42a080ef04be097433c81cb0f5d001e07c803500c603d40138029000e1b5c1bf8247038e01341938437011a0194069834700e21b441fa82e1090e184c30a861b0fee20842b4892d01ce023c0578908809b03d401382690cf900a607a8063048e1504077802904be1b6c34a804d04ba0332031c063004e040423b800501ee03e407a8035070a044417283cd047a2604368411181a61adc12184610da9040601a80f7070a03e44b286da81f300a434a40f781ee018c12f80f501de09741fb80cc81ef00a43504063806a018c11a85210dc206941a784cf04ae216c2a9406380521a8401a8385053e10c41dc806280e3014c0e58117064e05840b384450256101444d81e100e103d601a80d991921962066c8410069018e226853a809b0b0401ac03500c6013436f406380c61b7a039c33309560b5a01ac6df00e600d406c86e10d6e03340e384fd0db5033606680d90d6d0336013833301a612ac2b980990052001c00284fd0db6033434a867d04660c9c08b84d481b3009c255837f056e218c14d862b00fe0362039c07300c6232c33040f389b208fc3e64063806a196401384ab000e001403140cd843222e440240738df200d40038027000a12ac3318063868e02d408287730ed6235c26c4029800e00a406e86d68053009c10a800700521b5c44285e1116500a60138215000e00a4270889100e6001c0138215005213844488005103207a412f84d900c60414406823f13ae1c02031c027042a1384448865a8053009c0318029019a0ccc257862511921992066c063000e01ce464865a8053018c01486e080c7009c10a81e9000e001412f84d900c608fc01a84af0f79018e013803506fe22cc48085dd06b218c4370889f03b219ba01ac0070dad00a61c282c100c619b2003c0f9004e001c40c80350d6d001e014838305ca001c0798035038e009c10a86b70daa01cc1a14029804e001c10a80cd0da1001e00380f50dc21b6c41886d5004e001c42c851b0eee128410a8005005103ce02d8658805313b426f851b088e11ac19d8383074a0b4444688f302e210d40e7831b055e0ad401483f3076e0a241528193013204340ab81ff037216a42d5806d0baa187c15e830d09f100d607980f7006a03e600384d10d2903de00387f90dc103ce079865881eb236436d40f391ee001a066c2e1019903a61f1845e80df01bc328407b83da01ea072c5f1004d038e15f8026802b00540a640dd927e009a06ac84b004d031e1d08026800b13c400240b78206031a03dc13f076101be27880b6809f0f7c1a54033928a009a003c9790dbe0414003804f0cb1002624c8284800f1b8436f8033059a179419d838300de041445680ab0942188c26e80d5000e0024120807b09fa1adc1c0829b13c2021403f872881ab0cec1c1830306e901be0138033014201bc23585530482107434a406f804e00cc082825f01a213f411f87be806b091c01382150a6a1f6c4ee80990b7e0c4420985d10cd500ce36d810507060cec01384f10066188406a8035115a02ac20486610df203dc13486e70d060b940e581f2806b0e0c31082d1006a1be407b86e705ca034c0e3802701ba091c0378267063e02642df83110812104c2e882810942102c27982150d55037601386b10e2e085406640d58066041432c804f0dc1034610a8644819b009c1c1833b053900ce01986de806b04143304033820a00d40e380330cb100d635b8035070622b4269829e806b009c0e384f10d2a) (ReplayFast.packedGroup 6 0xf402087cb009b02044b48742808311f4042402f938a01ba008c4770f5a00443e38495091e04f4017804100661cf4035819480831eb409e8005032206bc3a187fd0b4900be23b80110f8e0f843d6813d002a1cd402487ad0f8e04f43e483bf07c2125423b802f05320ff40bf85e7011a1e82017c7ad010201cc3a1402d805e080c3a487bf0f6a050c03d821a802b1cd43e483bf0f5a1e2400a8589033202042f3874307fa00b44b140118f5a0014020804d0e6a015c24587c501061d0c00881ad0e1e065202bc7ad08ee001424987cb055226fc3a1803b138a00940cc404d88ee02143e5848b00a1010601e87ac803b00740e68010803b00743cd804d0c921f2439e80410e6a13c400287bf028205e43e387a11092015c0f489a50b3216c410e404d839e007439e879b0f92010439a8649009a273404383b502f21f143e582a70f4211ec2ac87c2809b01343e3401d82fa073c3e487a1039a1e6c03281bf03061e2432480050d121a1c1bd82e30b460cf41d7801d0b06052a047c2e1091902362128592810f0f4c20a40858ffa236a03ec9a90e6901de03e873c807f06843a1803f074501be041874280d706bc41e403b8076015201ac2a9006900f609c87be804300f40ad802080a302243e2404d82821efa020c13f0f7d00d624580508007060c3c4817d0f420e6439a804d0f8a00d440185830ff601bc0c187891006160c3fd858b02fa1e841f487cb0006010202ec06b00ba010a000c3c307c204dc30086030b16161409380010225016e097817f0f42016c3e381510f7d016e21282a900420bc417689c5007a11dc24582b90e861e6c3e587410bee03a2019c7ad0f9225f43e183c702fe1e840198299055201dc3e3874309021d0409285990ff61e6c302859f133607243e581b3023d00ce3e482f105da0ae402d874308da11dc0af8021091600f401940218042267a03bc7c90f8e0efc3d6848102fe1e8421280750f3606d43e5848f13360f7c17786010572175a03ac3e107fa179c2c9407392f60bc201ac789006a1cd2037c7410e8501363c48735006a0f2439a88030b12158c171817d009a10f2036c1a30f9501a6042873480c706bc3e5405b804a00ec163815f00a901461f2815f11d5013621287a08093021439e404381021d0a020c1a10f3500fe2cc8587006a200a01cc0c10f7e1d240fb8114806b05243df40338f961e6c21080388053020c04087c50e6a014c1784027838a09c2008c0050cf5001e00386d880130d04004886c800f001c191800a800f001c0058011004e00a434a4027800e0e3c08484d90dae034c013869f12021bda013c0d3004e1a744aa84e1106a1da4118869080231a84003800b002200a61c780290ade1fdc08487650ed61b5c069823107de1d7c0f781eb0c1e1d441888181031a03c4036873a8023002c084800701a60e3c36b84d9013e004448087690e4608c448e87048053034c1f686d6804f12cc45183ec8047019407f4019838a1b6a005c0050d89001e00380d900161974081823b04f1002e00380d90015004e00286ca800f001c00580130cba20b4483892b065201dc011401380161974483836501b602dc36b86f50de61a6c1c0809f00e61bc2005c0050d91001e0098007039a042400c884304fa1b5c120824f0cc61914330800b0ca9006621386450cc2197c32a804d0c66177c459838f0dad004625984af0e45001e0098011020a00640038027009200a412080fb06ca1fc2014c0050d260014359800b0d8d009e00286cc8033001402d81df01e5004e00981cd049608c4084827a80272034008c0050cad002e4a3837d061e004431540078d9e00160208005010e002c32c40058d6e0014119800b000e097c0ee40058082001401f80130032021c34840198082002c06a80dd0482018c31e40138082031c2f480050bd620fc41085b30016004c348809100321a7a009c0050082031c01f85f50b8617b42e885eb107e009c19b800b042a035418982410c7a276c050888300de137c48186da800b010406385eb104217a4013837b006a034c0758005048e0eec03f8566800b004c0058007000a00a401986a104ae097c11b81cb00d100ce02086db004e0dec10a89f28053001402080350066026406380130bda1744013833710fe0744350821501aa037412089e306820c241e584a1097a22bc233887900da06f409580ba800b00d4013800b000e097c0288041018e00d401486db000a17ac410837b01a603ac03280330132004c2fa85c30bda174441f8027042a035406e831304821b5c0df834100de1be402183b902320ce44bb83d7061501be25680c4805300d4013800b000e097c014805181921a7a014c01303a2010401a80330132031c2f5882106f617b42e88027066e001410a806f105e0c8426f84f70942243404d805100522622037c0270016001c12f80c90df100d602080c70bea170c2f685d10bd6176c410802706f60cdc00580d104ca090401a840b0c8a128445988e10cb619841a0809b0fc900d60138041018e17d42e1800b01a2099412085eb0bb600d433186451166018e3fa86d6806b010406385f50b86009c00580d104d606fc1328241002617b42e885eb10420dec19b8007000a198c417832109be13b427d84f7094201bc04d805103ca02541858029075a010c23a828707ba106c16e82eb0e96))) (q (q (ReplayFast.packedGroup 6 0xd040b7887112b625cc052800901c20ee427680a9017a05d431b832d00360b2c023401b872a03840ba829509da22340b980a48027260c000c0130212000401786808033105c1074001802600041378231000a0064211803c803300041188005007a004c000800d000a08c4139820f002e00643d480430de1000600081090025000600081030025000e27583490801000602680130062008c48a8007039a0d3401383ff0036047408d8915000e07341a68079003a118c0b880010e4e000a013c65d0492009c36d4031839a005c00a824b0126229c018404d809a093c4c3404d805e1bc401781cd122a008c003865d0de61af437a8249003d012e12882748093003413f40138cfa0734009401f8702007a021c2170d3500f600b80068077005c379403186820da40b78973045200c438c804501c2022a018c9730682160443685ff0062127402f818e805f008c00bc6df0d6e00bc00b86dd12be1a52017c0170d6e1b7434685e90bd616cc410883f039a00ba00bc015002e1adc01d88d10dc100ee01e8658802f202c2014015802e005436b832f06f60e742f585db11661a5200bc03b0db9005601186b7002a234400b898b0dc1005601e86550dae0cbc1bd839d0bd22114002803b002e00f44c581cd04ee090400a86628083112c29b84c108ce123c20780a302e2112201fc44f0e1a14da01dc0230dae00fc4a586d7007e00f401d8664807f010401f801713161a4446886a08083010c01fc319002f1b5c00b894b0dae005c28e8040802f005c011c24b04b1005e00b869f002e1a4401180170dae23443c284a1007e26bc35040238086005e01186c10046005c46884170df1008e35b86d7065e0dec1ce85eb107e20842f485b30045005e02081cd0dae0cbc1bd839d0bd200f42d985eb107e208400b8654808700f43224041807a198201fc03b12aa1e1434f4023839a005e002837b0046005a01ec00b049e040c19a403b813e0c92011c0230c4d007e28984330c7620842da883f003d00be19b800506f6238c00b80238046128404c81db005d008e06b89530a2614bc0118226807304ec0204037800a270a01ac005062900ce002819c805f0014106402d800a0842015c005041500a60028208804b13ac4624021800a135200fc50f000a035c067881505f208940ed84a1086e05a4272401d839e264c033834d07fe140c4f7848e803704c44d38144802709f41208012802b22fc00a401780c223ea00ac8d10cbd004e3b2826d0e5605443b84011813202ac34586d6801b004400685ad00150046005823b0dba0014006800b02120e3c36b810709b20044337893f0d5d00463b986d709560d12006c399000e001611c800a8003001400081a1002200160098001801a074c00684770f361cd400287ad0276000404287ca80031cd400687ad00021224028400d801a1cd43cd8015034e1f2c000819f0f42062c39e8135030a1e2200ac00d00231cd43a18001031601da006c79b0e6a00143d6813b001a1f2c46d80890b221f142b280110f8e11fc04240118f5a04ec01b8010801b003439a87ad12d20142008c2f105320a8c3e18017009500363a180150f59000e207840d00a90006000800303561f24000800303361eb43e5847d0db6066c3d6848f035226a400d40038f920004001800d00221eb4241848108fa1f143e387cb006a06d400dc0430e69004600680030f421f24000806d08ee109423c847b0f8e1f141f581a1030605743a1873d05320a8c02c87c302da165400d400d83221e843e48789000600040cb806d08f211ec3e387c5004200fc39a40038db600343d6801100061e8400287c90002065400f8195091e124c010801384ee1cd40d8801d0e8500460c8800d839a000e000800d0006054c0ab81550e6a00743a181b5000a123c3654003801a1f240028001032e06440ac81d700061c2a006c7a1000a1f24000800d00221eb40ca8013003f06d43a187410ff6167c0e4808101061cd402d87c48027003400881950f7e00143d6800100261a240a8814f00fa1f1a009c02b0f5a000424784930042017439a4011839e004a006c7a10f12064400287c9000206840e787430d121efc3a081490b321dac39a8587007100063cd87c9000204bc00887c707c200343d68481000a048a00ec0810f590046000800d0f5a004439e819902be01a2008c00d0f5a1f24000801108ee11f424187cb0f8a00740af804d0e6900763d68001032206bc014874280231e6c008815f0e6a00dc3d68005025e04840e440118f921e6c3d680110e8604bc0c88305000a01040314011825e00443c4815f002b020439a4011800a0f240e485a10b0e26441f88735131a1f0a006c1cb000300743e4879b0f5a004400687c7027a00540008025003e1cf40ca807f0e8606bc01d87cb0532013a00fc7ad0f8e04f400887c90902005400083bf006605fc3e287a1005e109414c807480031eb409e87c9090200143c481990002072414c85a1138a15742d28742802b1eb409e800507c21cd400a8049027a00dc3e48481077e0f84015817f005a1e8429b87cd084a164c34782d307f500563e487ad09020052006c01d0f3600443d687c900ae1cd400686db090611f43e280350f95003602b87350f5a00f43c48199003e1f14154800c803f00bc14c82a7003e1f0a02bc0110f5a1f2404487c5000a) (ReplayFast.packedGroup 4 0x12dc02084c1001a000c00740138002001c008c23b007d003e17880050f89003628f8974800f001c00083230db1001e0048103000208ec4c581cd004609dc120837b000e197c33188170ca9001e0118001002a134411d838703c60dec0e6898b001a17ac410800711a21ada003c6a10d86279c003400d870e0dec1cf82d1001a112c29b8493099a119a006c4e307421c7a004c4ef0001001616f808f0e39000600081d5001a002400280230075003600081d5001a0424024400d804600f400081d5001a001401d400d84621c22004c10913750016002800d00020754084827e800f050c3df40058002001c48f8007000a245401180170002115c08b80110d79001e01180170012100c00340098012003c48f80008023004c04c801080270a4c48e81db094200aa008c51301ae045c014802d03b61284313829b0c5601942d987970065003e0098017000200240ea800f0de2115c35e801f0de9003e00c8013002e1bc40048013002e003c00886bc801f002402580130002045c392800503aa00d401480370932079c00780b30fda2724061801b09a6273c038812b077a05c44b3818e803700240008117006a004c250801700422134032829b0d79004e125801300130024011803c80131b6405083950002075400b801504621fa44a0824d05ea)) (q (ReplayFast.packedGroup 2 0x32c20f8171032a064421a80450e1e0554238812f00a60bbc32787d10f3e1e941298744800714cc1b18361069a13fc00a81b700061d4c42383e505e2001405f879f0fa61ce43d880390fa900560b88435014611c409482ef0565003e1a684c3017a02b43eb8025032a05c4411400d800e000411d81cd0026) (ReplayFast.packedGroup 1 0x58003000e00042628010800700041918007000208ec0e68013096e0024020834d0982097c006835d06be0d841b18533001e000c4c9832b10ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14807 : (runProg 6 (evenMask 217) (s14807,get4 s14807 0) p14807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h30 h38 h64 h76 h78 h87 h91 h92 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4481 u27 27) u38 38) u91 91) u102 102)
  have u81 := (R (R (R (R Z4482 u27 27) u38 38) u91 91) u102 102)
  have u33 := (R (R (R (R Z4483 u27 27) u38 38) u91 91) u102 102)
  have u97 := (R (R (R (R Z4484 u27 27) u38 38) u91 91) u102 102)
  have u14 := (R (R (R (R (R Z5130 u27 27) u38 38) u78 78) u91 91) u102 102)
  have u86 := (R (R (R (R (R Z5446 u22 22) u27 27) u38 38) u91 91) u102 102)
  have good : Claims4 f s14807 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1338,Z2662,Z3793⟩,⟨(R u8 Z359 8),Z1731,Z2853,(R (R Z5358 u27 27) u91 91)⟩,⟨Z776,Z2178,(R Z3099 u128 128),Z5741⟩,⟨(R u86 Z1132 86),(R u45 (R u14 Z2339 14) 45),Z3467,(R (R Z7433 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z62 65),Z1466,(R u49 Z2682 49),Z3860⟩,⟨(R Z483 u12 12),Z1862,Z2946,(R (R Z5597 u27 27) u91 91)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R u107 Z2229 107),(R u109 Z3141 109),(R (R Z5837 u38 38) u102 102)⟩,⟨(R u87 Z1180 87),(R (R Z2460 u16 16) u64 64),Z3547,(R (R (R Z7604 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z126 65),Z1572,Z2762,Z3886⟩,⟨(R u76 Z602 76),Z2021,Z2983,(R (R Z5661 u27 27) u91 91)⟩,⟨Z998,(R u107 (R u76 Z2272 76) 107),Z3211,(R (R (R Z7067 u16 16) u64 64) u128 128)⟩,⟨(R u8 Z1218 8),(R u49 Z2525 49),Z3618,(R (R (R Z7775 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z231 65),Z1630,Z2815,(R (R Z5256 u27 27) u91 91)⟩,⟨(R u109 Z663 109),(R u8 Z2068 8),(R u43 Z3005 43),(R (R (R (R Z5686 u27 27) u38 38) u91 91) u102 102)⟩,⟨(R Z1036 u92 92),(R u109 Z2315 109),Z3326,(R (R (R Z7353 u16 16) u30 30) u92 92)⟩,⟨Z1287,(R u49 Z2579 49),Z3715,Z1287⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1354 u92 92),Z2669,Z3810⟩,⟨(R u8 Z372 8),Z1772,Z2869,Z5378⟩,⟨(R u76 Z822 76),Z2204,(R (R Z3103 u92 92) u128 128),Z5777⟩,⟨(R u86 Z1136 86),(R u45 (R u43 Z2383 43) 45),Z3496,(R (R (R Z7460 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z66 65),Z1513,(R u49 Z2694 49),Z3868⟩,⟨(R u76 Z500 76),Z1882,Z2956,Z5615⟩,⟨(R u87 Z968 87),(R u107 Z2239 107),Z3158,(R (R Z6747 u64 64) u128 128)⟩,⟨(R u87 Z1186 87),(R Z2484 u128 128),Z3563,(R (R (R Z7651 u64 64) u92 92) u128 128)⟩⟩,⟨⟨Z141,Z1588,(R u86 Z2773 86),Z5238⟩,⟨(R (R u76 Z614 76) u92 92),Z2038,Z2987,(R (R Z5667 u27 27) u91 91)⟩,⟨Z1003,(R u107 Z2276 107),Z3237,(R (R (R Z7264 u30 30) u64 64) u128 128)⟩,⟨(R (R Z1223 u22 22) u23 23),(R u49 Z2529 49),Z3639,(R (R (R Z7793 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R (R Z1650 u16 16) u64 64),Z2821,Z5266⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z2092,(R u107 Z3031 107),(R (R Z5693 u27 27) u91 91)⟩,⟨Z1042,(R u109 Z2321 109),Z3397,(R (R Z7368 u16 16) u30 30)⟩,⟨Z1307,(R u113 Z2604 113),Z3758,Z1307⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z1359 u92 92),Z2674,Z3825⟩,⟨(R u1 Z414 1),(R u43 Z1789 43),Z2889,(R (R Z5587 u27 27) u91 91)⟩,⟨(R (R Z905 u17 17) u22 22),(R u43 Z2214 43),(R u45 Z3113 45),(R (R Z5791 u38 38) u102 102)⟩,⟨(R u86 Z1143 86),(R u109 (R u107 Z2409 107) 109),Z3505,Z7507⟩⟩,⟨⟨(R u65 Z70 65),(R u86 Z1547 86),(R u113 Z2718 113),Z3876⟩,⟨(R u43 Z525 43),(R u45 Z1904 45),Z2963,Z5652⟩,⟨Z990,(R u43 Z2244 43),(R (R Z3184 u30 30) u64 64),(R (R Z6839 u30 30) u92 92)⟩,⟨(R u87 Z1191 87),(R u49 Z2496 49),Z3583,(R (R Z7677 u64 64) u128 128)⟩⟩,⟨⟨(R u76 Z182 76),(R u87 Z1607 87),Z2787,Z5244⟩,⟨Z618,Z2049,Z2991,(R (R (R (R Z5672 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1007,(R u45 Z2300 45),(R Z3260 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128)⟩,⟨(R u87 Z1234 87),(R u113 Z2551 113),Z3668,(R (R Z7836 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z305 8),Z1659,(R u87 Z2829 87),Z5300⟩,⟨(R Z746 u16 16),(R (R Z2101 u72 72) u102 102),Z3052,(R (R Z5699 u27 27) u91 91)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R u109 Z2326 109),Z3452,(R (R (R Z7391 u16 16) u64 64) u128 128)⟩,⟨Z1315,(R u113 Z2617 113),Z3762,Z1315⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1431,Z2678,Z3830⟩,⟨Z459,Z1837,(R u113 Z2928 113),(R (R Z5592 u27 27) u91 91)⟩,⟨(R u86 Z922 86),(R u43 Z2222 43),(R u45 Z3121 45),(R (R Z5819 u38 38) u102 102)⟩,⟨(R u86 Z1147 86),Z2435,Z3521,(R (R (R Z7530 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z100 1),(R u86 Z1556 86),Z2736,Z3881⟩,⟨(R u107 Z551 107),Z1996,Z2975,(R (R Z5656 u27 27) u91 91)⟩,⟨Z994,(R u43 Z2250 43),(R Z3207 u128 128),(R (R Z6873 u64 64) u128 128)⟩,⟨(R u87 Z1197 87),(R u113 Z2508 113),Z3613,(R (R Z7734 u30 30) u92 92)⟩⟩,⟨⟨(R u1 Z206 1),Z1614,Z2795,(R (R (R (R Z5250 u27 27) u38 38) u91 91) u102 102)⟩,⟨(R u45 Z634 45),(R u8 Z2058 8),Z2995,(R (R (R (R Z5682 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1021,(R u45 Z2311 45),Z3318,(R (R Z7334 u16 16) u30 30)⟩,⟨(R u86 Z1242 86),(R u113 Z2556 113),Z3688,(R u86 Z1242 86)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z1674 u92 92) u128 128),Z2841,(R (R Z5352 u27 27) u91 91)⟩,⟨Z772,(R u109 (R u107 Z2141 107) 109),Z3076,(R (R Z5707 u27 27) u91 91)⟩,⟨(R u86 Z1122 86),(R u45 Z2332 45),Z3460,Z7406⟩,⟨Z1323,Z2648,Z3767,Z1323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1342,Z2663,Z3794⟩,⟨(R u8 Z363 8),(R (R Z1754 u33 33) u38 38),Z2856,(R (R Z5361 u27 27) u91 91)⟩,⟨(R u76 Z809 76),Z2201,(R (R Z3100 u92 92) u128 128),Z5744⟩,⟨(R u86 Z1133 86),(R u109 Z2356 109),Z3488,(R (R Z7444 u30 30) u92 92)⟩⟩,⟨⟨(R u65 Z63 65),(R Z1489 u30 30),(R u49 Z2687 49),Z3861⟩,⟨(R u76 Z488 76),Z1875,Z2947,Z5607⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R u107 Z2230 107),(R u109 Z3143 109),Z5872⟩,⟨(R u87 Z1181 87),Z2479,Z3553,(R (R Z7611 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z127 65),Z1575,(R u86 Z2764 86),(R (R Z5196 u27 27) u91 91)⟩,⟨(R u76 Z609 76),Z2022,Z2984,(R (R Z5662 u27 27) u91 91)⟩,⟨Z1000,(R u107 Z2273 107),(R Z3232 u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128)⟩,⟨Z1219,(R u49 Z2526 49),Z3619,(R (R (R Z7781 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1646 u16 16) u30 30),(R u87 Z2817 87),(R (R Z5257 u27 27) u91 91)⟩,⟨(R u109 Z664 109),(R u8 Z2069 8),(R u43 Z3011 43),(R (R Z5688 u27 27) u91 91)⟩,⟨(R Z1037 u92 92),(R u109 Z2316 109),Z3328,(R (R Z7354 u16 16) u92 92)⟩,⟨(R (R Z1302 u81 81) u91 91),(R u49 Z2588 49),Z3733,(R (R Z1302 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1355 u92 92),Z2670,Z3811⟩,⟨(R (R u8 Z377 8) u16 16),(R (R Z1778 u97 97) u102 102),Z2872,(R (R Z5382 u38 38) u102 102)⟩,⟨(R (R Z827 u72 72) u78 78),Z2205,(R (R Z3104 u92 92) u128 128),Z5779⟩,⟨(R u86 Z1137 86),(R u45 (R u43 Z2393 43) 45),Z3498,(R (R Z7467 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z67 65),Z1514,(R u49 Z2700 49),Z3873⟩,⟨(R u76 Z501 76),Z1884,Z2958,Z5623⟩,⟨(R u87 Z969 87),(R u107 Z2240 107),(R (R Z3180 u30 30) u64 64),(R (R (R Z6778 u16 16) u64 64) u128 128)⟩,⟨(R u87 Z1187 87),(R Z2485 u128 128),Z3564,(R Z7654 u30 30)⟩⟩,⟨⟨(R Z165 u12 12),(R u87 Z1600 87),(R u86 Z2775 86),(R (R Z5239 u38 38) u102 102)⟩,⟨(R (R u76 Z615 76) u92 92),Z2041,Z2988,(R (R Z5668 u27 27) u91 91)⟩,⟨Z1004,(R u107 (R u76 Z2277 76) 107),Z3250,(R (R Z7282 u64 64) u128 128)⟩,⟨(R u87 (R u86 Z1228 86) 87),(R u49 Z2532 49),Z3641,(R (R (R Z7795 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z1651 u16 16) u30 30) u64 64),(R u87 Z2822 87),Z5267⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z2096 u102 102),(R u107 Z3033 107),(R (R Z5695 u27 27) u91 91)⟩,⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R u109 Z2323 109),Z3399,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128)⟩,⟨Z1309,(R u113 Z2605 113),Z3759,Z1309⟩⟩⟩,⟨⟨⟨Z35,Z1424,Z2675,Z3826⟩,⟨(R u65 Z437 65),(R u107 Z1818 107),(R Z2890 u128 128),(R (R Z5588 u27 27) u91 91)⟩,⟨(R (R Z906 u17 17) u22 22),(R u43 Z2217 43),(R u45 Z3115 45),(R (R Z5792 u38 38) u102 102)⟩,⟨(R u86 Z1144 86),(R u109 (R u107 Z2419 107) 109),Z3506,(R (R Z7511 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z71 65),(R u86 Z1550 86),(R u113 Z2719 113),Z3878⟩,⟨(R u107 (R u76 Z542 76) 107),(R (R Z1913 u33 33) u38 38),Z2965,(R (R Z5653 u27 27) u91 91)⟩,⟨Z991,(R u43 Z2245 43),Z3201,(R (R (R Z6847 u64 64) u92 92) u128 128)⟩,⟨(R u87 Z1192 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3589,(R (R Z7688 u30 30) u92 92)⟩⟩,⟨⟨(R u76 Z187 76),Z1608,Z2789,Z5245⟩,⟨(R u45 (R u14 Z622 14) 45),Z2054,Z2992,(R (R Z5678 u27 27) u91 91)⟩,⟨Z1016,(R u45 Z2301 45),(R Z3261 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128)⟩,⟨(R u87 Z1236 87),(R u113 Z2552 113),Z3670,(R (R Z7839 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z309 8),Z1665,(R u87 Z2831 87),Z5301⟩,⟨(R Z747 u16 16),(R u45 (R u43 Z2103 43) 45),(R Z3073 u64 64),(R (R Z5700 u27 27) u91 91)⟩,⟨(R u86 Z1077 86),(R u109 Z2327 109),Z3454,(R (R (R Z7397 u16 16) u64 64) u128 128)⟩,⟨Z1316,Z2628,Z3763,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1434 u12 12) u27 27),Z2679,Z3831⟩,⟨(R u14 Z466 14),Z1853,(R u113 Z2934 113),(R (R Z5593 u27 27) u91 91)⟩,⟨(R u86 Z926 86),(R u43 Z2223 43),(R u109 Z3134 109),(R (R Z5825 u38 38) u102 102)⟩,⟨(R u87 Z1175 87),(R Z2457 u16 16),Z3524,(R (R (R Z7538 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z115 65),(R u86 Z1560 86),Z2745,Z3882⟩,⟨(R u107 Z556 107),Z2017,Z2976,(R (R Z5657 u27 27) u91 91)⟩,⟨Z995,(R u107 Z2269 107),(R Z3208 u128 128),(R (R (R Z6931 u16 16) u64 64) u128 128)⟩,⟨(R u87 Z1198 87),(R u113 Z2511 113),Z3614,(R (R Z7736 u30 30) u92 92)⟩⟩,⟨⟨(R u1 Z213 1),(R u87 Z1618 87),Z2801,(R (R Z5252 u27 27) u91 91)⟩,⟨(R u109 Z657 109),(R u8 Z2059 8),Z2997,(R (R (R (R Z5683 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1025,(R u45 Z2312 45),Z3321,(R (R (R Z7342 u16 16) u64 64) u128 128)⟩,⟨Z1254,(R u113 Z2557 113),Z3708,Z1254⟩⟩,⟨⟨(R Z348 u72 72),(R Z1675 u128 128),Z2843,(R (R Z5353 u27 27) u91 91)⟩,⟨Z773,Z2155,(R Z3077 u64 64),(R (R Z5727 u38 38) u102 102)⟩,⟨(R u86 Z1123 86),(R u45 (R u14 Z2333 14) 45),Z3462,(R (R Z7410 u64 64) u128 128)⟩,⟨Z1327,Z2650,Z3769,Z1327⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1352,Z2664,Z3795⟩,⟨(R u8 Z365 8),(R Z1755 u33 33),(R Z2865 u64 64),(R (R Z5362 u27 27) u91 91)⟩,⟨(R u76 Z810 76),Z2202,(R (R Z3101 u92 92) u128 128),Z5751⟩,⟨(R u86 Z1134 86),(R u109 Z2358 109),Z3489,(R Z7448 u92 92)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1490 u30 30),(R u49 Z2688 49),Z3863⟩,⟨(R u76 Z489 76),Z1876,Z2952,Z5611⟩,⟨(R (R Z959 u17 17) u23 23),(R u107 Z2233 107),(R u109 Z3145 109),(R (R (R Z6600 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1183 87),(R Z2482 u128 128),Z3557,(R (R Z7622 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z130 65),Z1576,(R u86 Z2769 86),(R (R Z5235 u27 27) u91 91)⟩,⟨(R (R u76 Z612 76) u92 92),Z2028,Z2985,(R (R (R (R Z5664 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1001,(R u107 Z2274 107),(R Z3234 u64 64),(R (R Z7162 u64 64) u128 128)⟩,⟨(R u8 Z1220 8),(R u49 Z2527 49),Z3620,(R (R (R Z7786 u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z247,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2818,(R (R Z5260 u38 38) u102 102)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z2080,(R u43 Z3016 43),(R (R Z5689 u27 27) u91 91)⟩,⟨(R Z1040 u92 92),(R u109 Z2317 109),Z3357,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128)⟩,⟨(R (R Z1304 u81 81) u91 91),(R u113 Z2602 113),Z3735,(R (R Z1304 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z1356 u92 92),Z2671,Z3817⟩,⟨(R (R u8 Z378 8) u16 16),(R (R Z1780 u97 97) u102 102),Z2876,(R (R Z5393 u38 38) u102 102)⟩,⟨Z883,(R u43 Z2212 43),Z3105,Z5786⟩,⟨(R u86 Z1138 86),(R u45 (R u43 Z2394 43) 45),Z3500,(R (R Z7478 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z68 65),Z1516,(R u113 Z2712 113),Z3874⟩,⟨(R Z510 u78 78),Z1888,Z2959,(R (R Z5627 u38 38) u102 102)⟩,⟨(R (R Z986 u81 81) u91 91),(R u107 Z2241 107),(R (R Z3181 u30 30) u64 64),(R (R Z6792 u64 64) u128 128)⟩,⟨(R u87 Z1188 87),(R Z2486 u128 128),Z3581,(R (R (R Z7659 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u76 Z175 76),Z1602,(R u86 Z2778 86),Z5241⟩,⟨(R (R u76 Z616 76) u92 92),Z2043,Z2989,(R (R Z5670 u27 27) u91 91)⟩,⟨Z1005,(R u107 (R u76 Z2278 76) 107),Z3252,(R Z7296 u16 16)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R u113 Z2549 113),Z3654,(R (R (R Z7796 u30 30) u64 64) u128 128)⟩⟩,⟨⟨Z300,Z1653,(R u87 Z2823 87),(R (R Z5288 u38 38) u102 102)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z2097 u72 72) u102 102),(R u107 Z3037 107),(R (R Z5696 u27 27) u91 91)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u109 Z2324 109),Z3418,(R Z7372 u16 16)⟩,⟨Z1310,(R u113 Z2613 113),Z3760,Z1310⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1426,Z2676,Z3827⟩,⟨(R u65 Z440 65),(R u107 Z1819 107),(R Z2892 u128 128),(R (R (R (R Z5590 u27 27) u38 38) u91 91) u102 102)⟩,⟨(R (R Z908 u17 17) u22 22),(R u43 Z2218 43),(R u45 Z3117 45),(R (R Z5795 u38 38) u102 102)⟩,⟨(R u86 Z1145 86),(R u109 (R u107 Z2420 107) 109),Z3517,(R (R Z7522 u30 30) u92 92)⟩⟩,⟨⟨Z87,Z1552,Z2731,Z3879⟩,⟨(R u107 (R u76 Z545 76) 107),(R u109 Z1936 109),Z2966,(R (R Z5654 u27 27) u91 91)⟩,⟨Z992,(R u43 Z2247 43),(R Z3205 u128 128),(R (R (R Z6855 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1193 87),(R u113 Z2506 113),Z3591,(R (R (R Z7704 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R Z190 u72 72),(R u87 Z1612 87),Z2792,(R (R Z5247 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z625 14) 45),(R u8 Z2056 8),Z2993,(R (R (R (R Z5680 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1018,(R u45 Z2309 45),(R Z3262 u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128)⟩,⟨(R u86 Z1238 86),(R u113 Z2553 113),Z3680,(R (R Z7841 u64 64) u128 128)⟩⟩,⟨⟨(R u87 Z340 87),(R Z1672 u92 92),(R u87 Z2833 87),Z5310⟩,⟨(R Z748 u16 16),(R u109 (R u107 Z2129 107) 109),(R Z3074 u64 64),(R (R Z5701 u27 27) u91 91)⟩,⟨(R u87 Z1082 87),(R u109 Z2328 109),Z3456,Z7399⟩,⟨Z1317,Z2645,Z3764,Z1317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1436 u12 12) u27 27),Z2680,Z3854⟩,⟨(R u14 Z477 14),Z1858,(R u113 Z2937 113),(R (R Z5595 u27 27) u91 91)⟩,⟨(R u86 Z927 86),(R u43 Z2224 43),(R u109 Z3137 109),(R (R Z5828 u38 38) u102 102)⟩,⟨(R u87 Z1176 87),(R (R Z2458 u16 16) u64 64),Z3525,(R (R Z7545 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z117 65),(R u86 Z1563 86),(R (R Z2757 u22 22) u38 38),Z3884⟩,⟨(R u76 Z592 76),Z2018,Z2978,(R (R Z5658 u27 27) u91 91)⟩,⟨Z996,(R u107 Z2270 107),Z3209,(R (R (R Z7008 u30 30) u64 64) u128 128)⟩,⟨(R u87 Z1199 87),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3615,(R (R Z7739 u30 30) u92 92)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1621 u91 91),Z2804,(R (R Z5253 u27 27) u91 91)⟩,⟨(R u109 Z659 109),Z2066,Z2998,(R (R (R (R Z5684 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1028,(R u109 Z2313 109),Z3322,(R (R Z7344 u16 16) u30 30)⟩,⟨(R (R Z1278 u17 17) u27 27),(R u113 Z2558 113),Z3710,(R (R Z1278 u17 17) u27 27)⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z1676 u92 92) u128 128),Z2844,(R (R (R (R Z5355 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z774,Z2175,(R Z3078 u64 64),(R (R Z5731 u38 38) u102 102)⟩,⟨(R u86 Z1124 86),(R u45 Z2335 45),Z3464,(R Z7424 u92 92)⟩,⟨(R Z1329 u30 30),Z2651,Z3773,(R Z1329 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1353,Z2665,Z3800⟩,⟨(R u8 Z369 8),Z1771,(R Z2866 u64 64),Z5377⟩,⟨Z813,Z2203,(R Z3102 u92 92),Z5776⟩,⟨(R u86 Z1135 86),(R u109 Z2361 109),Z3491,(R (R (R Z7452 u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1491 u30 30),(R u49 Z2693 49),Z3866⟩,⟨(R u76 Z499 76),Z1879,Z2953,Z5614⟩,⟨(R (R Z960 u17 17) u27 27),(R u107 Z2238 107),(R u109 Z3147 109),(R (R Z6628 u64 64) u128 128)⟩,⟨(R u87 Z1184 87),Z2483,Z3560,(R Z7647 u92 92)⟩⟩,⟨⟨Z139,Z1582,Z2771,Z5236⟩,⟨(R u76 Z613 76),Z2032,Z2986,(R (R Z5666 u27 27) u91 91)⟩,⟨Z1002,(R u107 (R u76 Z2275 76) 107),(R Z3235 u64 64),(R (R Z7248 u30 30) u92 92)⟩,⟨(R u8 Z1221 8),(R u49 Z2528 49),Z3632,(R (R (R Z7790 u30 30) u64 64) u128 128)⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),(R (R (R Z1649 u16 16) u30 30) u64 64),(R u87 Z2820 87),Z5263⟩,⟨(R (R u14 Z693 14) u16 16),Z2083,(R u107 Z3028 107),(R (R Z5691 u27 27) u91 91)⟩,⟨(R Z1041 u92 92),(R u109 Z2320 109),Z3392,(R (R Z7362 u16 16) u30 30)⟩,⟨(R (R Z1306 u81 81) u91 91),(R u113 Z2603 113),Z3756,(R (R Z1306 u81 81) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1357 u92 92),Z2672,Z3818⟩,⟨(R (R u8 Z379 8) u16 16),(R (R Z1782 u97 97) u102 102),(R Z2888 u128 128),Z5413⟩,⟨(R (R Z904 u17 17) u22 22),(R u43 Z2213 43),(R u45 Z3108 45),(R (R Z5789 u38 38) u102 102)⟩,⟨(R u86 Z1142 86),(R u45 (R u43 Z2395 43) 45),Z3501,(R Z7502 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),Z1518,(R u113 Z2713 113),Z3875⟩,⟨Z512,Z1890,Z2962,(R (R Z5630 u38 38) u102 102)⟩,⟨Z989,(R u43 Z2243 43),(R (R Z3182 u30 30) u64 64),(R (R Z6828 u64 64) u128 128)⟩,⟨(R u87 Z1190 87),(R u49 Z2495 49),Z3582,(R (R Z7666 u64 64) u128 128)⟩⟩,⟨⟨(R u76 Z181 76),(R u87 Z1606 87),(R Z2781 u102 102),Z5243⟩,⟨(R (R u76 Z617 76) u92 92),Z2048,Z2990,(R (R Z5671 u27 27) u91 91)⟩,⟨Z1006,(R u45 Z2299 45),(R Z3258 u128 128),(R Z7299 u16 16)⟩,⟨(R u87 (R u86 Z1231 86) 87),(R u113 Z2550 113),Z3665,(R (R Z7814 u64 64) u128 128)⟩⟩,⟨⟨(R u8 Z302 8),Z1654,(R u87 Z2828 87),(R (R Z5290 u38 38) u102 102)⟩,⟨Z724,(R (R Z2099 u72 72) u102 102),(R u107 Z3042 107),(R (R Z5697 u27 27) u91 91)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R u109 Z2325 109),Z3451,(R (R (R Z7376 u16 16) u64 64) u128 128)⟩,⟨Z1311,(R u113 Z2616 113),Z3761,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1428,Z2677,Z3829⟩,⟨Z455,(R Z1833 u97 97),(R u49 Z2902 49),(R (R Z5591 u27 27) u91 91)⟩,⟨(R u86 Z920 86),(R u43 Z2221 43),(R u45 Z3119 45),Z5816⟩,⟨(R u86 Z1146 86),(R u109 (R u107 Z2421 107) 109),Z3519,(R Z7526 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R u86 Z1554 86),Z2734,Z3880⟩,⟨(R u107 (R u76 Z547 76) 107),(R (R Z1939 u97 97) u102 102),Z2973,(R (R (R (R Z5655 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z993,(R u43 Z2248 43),(R Z3206 u128 128),(R (R Z6862 u64 64) u128 128)⟩,⟨(R u87 Z1196 87),(R u113 Z2507 113),Z3595,(R (R Z7733 u30 30) u92 92)⟩⟩,⟨⟨(R u1 Z200 1),(R u87 Z1613 87),Z2793,(R (R Z5248 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z628 14) 45),Z2057,Z2994,(R (R (R (R Z5681 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1019,(R u45 Z2310 45),Z3263,(R Z7332 u16 16)⟩,⟨(R u86 Z1240 86),(R u113 Z2554 113),Z3684,(R u86 Z1240 86)⟩⟩,⟨⟨(R u87 Z343 87),(R (R Z1673 u92 92) u128 128),Z2840,(R (R Z5340 u27 27) u91 91)⟩,⟨(R Z749 u16 16),(R u109 (R u107 Z2140 107) 109),(R Z3075 u64 64),(R (R Z5705 u27 27) u91 91)⟩,⟨(R u87 Z1083 87),(R u45 Z2330 45),Z3458,(R Z7401 u92 92)⟩,⟨Z1321,Z2646,Z3765,Z1321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1437 u12 12) u27 27),Z2681,Z3859⟩,⟨(R u14 Z478 14),Z1859,Z2942,(R (R Z5596 u27 27) u91 91)⟩,⟨(R Z933 u81 81),(R u107 Z2228 107),(R u109 Z3139 109),(R (R Z5832 u38 38) u102 102)⟩,⟨(R u87 Z1177 87),(R (R Z2459 u16 16) u64 64),Z3545,(R (R Z7556 u64 64) u128 128)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1568 u78 78),(R (R Z2759 u22 22) u38 38),Z3885⟩,⟨(R u76 Z596 76),Z2020,Z2979,(R (R Z5660 u27 27) u91 91)⟩,⟨Z997,(R u107 Z2271 107),(R Z3210 u128 128),(R (R Z7015 u64 64) u128 128)⟩,⟨Z1201,(R u49 Z2523 49),Z3616,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z225 65),Z1625,(R Z2810 u23 23),(R (R Z5255 u27 27) u91 91)⟩,⟨(R u109 Z660 109),(R u8 Z2067 8),Z2999,(R (R (R (R Z5685 u27 27) u38 38) u91 91) u102 102)⟩,⟨Z1031,(R u109 Z2314 109),Z3325,(R (R (R Z7352 u16 16) u64 64) u128 128)⟩,⟨Z1286,(R u49 Z2576 49),Z3713,Z1286⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z1677 u92 92) u128 128),Z2847,(R (R Z5357 u27 27) u91 91)⟩,⟨Z775,Z2177,Z3080,Z5738⟩,⟨(R u86 Z1127 86),(R u45 (R u14 Z2336 14) 45),Z3465,Z7429⟩,⟨(R Z1333 u30 30),Z2659,Z3774,(R Z1333 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14807 ok14807)
