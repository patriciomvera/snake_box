import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s28635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 1384489) (lf 6715371534432717832222) (lf 1384489) (lf 1384489)) (node (lf 61028331806735) (lf 116561118134336) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 846773496901402644) (lf 16846250155) (lf 16846250155))) (node (node (lf 7379454317793767399556) (lf 9371630615761105649680) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11216124835161333628944) (lf 9371864810638310735902) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 8855446076609906933904) (lf 9298077857433082495048) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057660081) (lf 96768432144426) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14026940559) (lf 138548129792016) (lf 14026940559) (lf 14026940559)) (node (lf 31339638497305) (lf 138550545711156) (lf 31339638497305) (lf 31339638497305)) (node (lf 1007643) (lf 129756533588076) (lf 1007643) (lf 1007643)) (lf 8389615731)) (node (node (lf 10268893333) (lf 131951596797976) (lf 10268893333) (lf 10268893333)) (node (lf 13893165191) (lf 112162266251316) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 747674507715854348) (lf 7315693637) (lf 7315693637)) (lf 3375389))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 136350046027806) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125265038) (lf 136353133035596) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 104463537258516) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 139277) (lf 7084306408210998558736) (lf 139277) (lf 139277)) (node (lf 133053122240658) (lf 109962437656616) (lf 133053122240658) (lf 133053122240658)) (node (lf 778263) (lf 9298276018015710412876) (lf 778263) (lf 778263)) (node (lf 16712098005) (lf 103365904629808) (lf 16712098005) (lf 16712098005))) (node (node (lf 10403111059) (lf 9371846788543219826704) (lf 10403111059) (lf 10403111059)) (node (lf 35738356211743) (lf 1835104) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 846754804398145544) (lf 6510321749) (lf 6510321749)) (lf 208915598770268)) (node (node (lf 1302559) (lf 7379517368183718068248) (lf 1302559) (lf 1302559)) (node (lf 128107132035271) (lf 8265042163909842763828) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927463) (lf 96766418878476) (lf 16040927463) (lf 16040927463)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3506553) (lf 11208302727) (lf 11208302727)) (node (lf 1044931881915957412) (lf 7527091324072197799966) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 792723698129174564) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 43432789811215) (lf 113259361976336) (lf 43432789811215) (lf 43432789811215)) (node (lf 12148056213) (lf 131952670539816) (lf 12148056213) (lf 12148056213)) (node (lf 9076798002143725928598) (lf 116011094310920) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135043461781291188) (lf 11945836594) (lf 1135043461781291188) (lf 1135043461781291188))) (node (node (lf 117110136283283) (lf 86871619387416) (lf 117110136283283) (lf 117110136283283)) (node (lf 1441187619047669808) (lf 113263388508236) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 7010564463514253410312) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 1148555360443547838)) (node (node (lf 15100797073) (lf 7379562404179991855128) (lf 15100797073) (lf 15100797073)) (node (lf 13758980235) (lf 109963377180726) (lf 13758980235) (lf 13758980235)) (node (lf 108807751488355205487820840) (lf 107761535320076) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3408193))) (node (node (node (lf 79791760605869320014209030) (lf 3506559) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7315218469) (lf 7379562407478526738462) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353743) (lf 7822347334334842257472) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695761) (lf 1062952877159186468) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 44531361898505) (lf 9297969740255699828752) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974220161190) (lf 7822347321140702724136) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272265) (lf 950357389050527782) (lf 15101272265) (lf 15101272265)) (node (lf 17114783975) (lf 1062953978281427006) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 7084306412609045069848) (lf 10671562903) (lf 10671562903)) (node (lf 117111747322053) (lf 138553498501216) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 6124985642184786214924) (lf 15101272273) (lf 15101272273)) (lf 3211535)) (node (node (lf 125906229469349) (lf 7600977376260437671960) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323595) (lf 7527172402059630149686) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835670185) (lf 104463134605326) (lf 136904835670185) (lf 136904835670185)) (lf 3408207)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 57727112241189) (lf 8855193846986918133790) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 138551351017536) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68726792478797) (lf 7010564470111323176980) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9597722763) (lf 6715326490739862650896) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607889) (lf 9371873817837565493278) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 9371873840927309676616) (lf 1990867) (lf 1990867)) (node (lf 8892402629997261095088) (lf 103365501976618) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 114908697043081) (lf 7600923328666862616592) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524816023593) (lf 112162400469046) (lf 66524816023593) (lf 66524816023593)) (node (lf 1810635) (lf 15839420524) (lf 1810635) (lf 1810635)) (lf 17114833147)) (node (node (lf 253979) (lf 98966247473176) (lf 253979) (lf 253979)) (node (lf 57729259986953) (lf 131953475846196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908965) (lf 6494019602851450667020) (lf 1908965) (lf 1908965)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999369) (lf 98966650126366) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412365) (lf 131955220676686) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152652) (lf 130851816718356) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 630797) (lf 7822176171160722800656) (lf 630797) (lf 630797)) (node (lf 29140480991253) (lf 131952670539816) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038938879508502) (lf 9298276019115222040654) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980582629) (lf 11811618864) (lf 16980582629) (lf 16980582629))) (node (node (lf 1677893651) (lf 9150503874056812068880) (lf 1677893651) (lf 1677893651)) (node (lf 106115691372703) (lf 2080894) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 6493992579054663139336) (lf 6241820749) (lf 6241820749)) (lf 16980484285)) (node (node (lf 10551960982613777367054) (lf 9150404799263056248856) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128106595131529) (lf 7600977391653600460852) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577847527) (lf 103363488710668) (lf 16577847527) (lf 16577847527)) (lf 3326247))) (node (node (node (lf 11208417415) (lf 3375485) (lf 11208417415) (lf 11208417415)) (node (lf 1044931881915941000) (lf 9297978755151535980574) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 53331750363153) (lf 139654620758136) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374758) (lf 96768029491236) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 9961593097067841052678) (lf 136349106503696) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 31339772796967) (lf 7379562412976084877352) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901717) (lf 116007872430092) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 8707718984583891894322) (lf 2023543) (lf 2023543))) (node (node (lf 810731505810817156) (lf 7084261376612771282968) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1441187619047669808) (lf 139651667968076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 778271) (lf 936852085713534984) (lf 778271) (lf 778271)) (lf 3195139)) (node (node (lf 15101075609) (lf 8855301930079440338968) (lf 15101075609) (lf 15101075609)) (node (lf 1679437) (lf 123157516910646) (lf 1679437) (lf 1679437)) (node (lf 136905372803303) (lf 114358605185036) (lf 136905372803303) (lf 136905372803303)) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 83572547584016) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315267597) (lf 8855301933377975222302) (lf 7315267597) (lf 7315267597)) (node (lf 132505178579145) (lf 9298113881832055013440) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 846773498109362214) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44533509398541) (lf 7379517363785671557136) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 8855446054063609479208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564270233) (lf 116011094655026) (lf 14564270233) (lf 14564270233)) (node (lf 2039929) (lf 1062963873886077008) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 8855193843688383250456) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311429) (lf 139654083887216) (lf 125907840311429) (lf 125907840311429)) (node (lf 1594336947366314084) (lf 846758103201513484) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3408145)) (node (node (lf 1026919682362613892) (lf 8855364980474223640600) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 114912724033677) (lf 9298077847537477845046) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150634525732254580904) (lf 6493992585651732906004) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3539279)))) (node (node (node (node (lf 80273610948740) (lf 3514795) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833174537) (lf 1294366) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858267791) (lf 116561655005256) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194637) (lf 855765297222058004) (lf 7584194637) (lf 7584194637))) (node (node (lf 10403045515) (lf 7526983229984559317008) (lf 10403045515) (lf 10403045515)) (node (lf 1080969475564830864) (lf 9371954882630858309662) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 102762089264516544363790356) (lf 9298276015816687157320) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1990771) (lf 882808892466692138) (lf 1990771) (lf 1990771))) (node (node (lf 11879456905) (lf 9371810759746200797200) (lf 11879456905) (lf 11879456905)) (node (lf 94300641405253634983526424) (lf 131953610063926) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1728715) (lf 6493884492663606050824) (lf 1728715) (lf 1728715)) (lf 17114816747)) (node (node (lf 10671579275) (lf 7600869289869380583448) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874249) (lf 7379562419573154644020) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 8707628891700623392780) (lf 15906676933) (lf 15906676933)) (lf 3440927))) (node (node (node (lf 13221798021) (lf 3482023) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824393) (lf 7822230222052832739358) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434569) (lf 123159530176596) (lf 62127843434569) (lf 62127843434569)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999))) (node (node (lf 918813498284261508) (lf 9297915697060171284496) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996995749) (lf 8264952085320225423400) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023641) (lf 9372081019704308629600) (lf 2023641) (lf 2023641)) (node (lf 16711983285) (lf 8707718983484380266544) (lf 16711983285) (lf 16711983285))) (node (node (lf 3556974613) (lf 9150512881256066826256) (lf 3556974613) (lf 3556974613)) (node (lf 105565935550622) (lf 131954281152576) (lf 105565935550622) (lf 105565935550622)) (node (lf 761933) (lf 6494001586253917896712) (lf 761933) (lf 761933)) (lf 14093884496544902529118)) (node (node (lf 10671546511) (lf 112160387203096) (lf 10671546511) (lf 10671546511)) (node (lf 8560226109437932765320) (lf 8855364995867386429492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 855787292689154060) (lf 15503777959) (lf 15503777959)) (lf 3309873))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 40133852209159) (lf 40133852209159)) (node (lf 1917099) (lf 112160789856286) (lf 1917099) (lf 1917099)) (node (lf 101553901350691461164236816) (lf 7822320312737077985344) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144045712696983758) (lf 103365099323428) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 927820697673220230) (lf 98965710602256) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 34638307680295) (lf 7527172394363048755240) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 116008409301012) (lf 6510288921) (lf 6510288921)) (node (lf 8523800631) (lf 1540152) (lf 8523800631) (lf 8523800631))) (node (node (lf 954862087250813060) (lf 7822131139562495524888) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953559217) (lf 136353267253326) (lf 12953559217) (lf 12953559217)) (node (lf 1826975) (lf 7674728314962298044424) (lf 1826975) (lf 1826975)) (lf 3514795)) (node (node (lf 123158188507288) (lf 7527172385566955733016) (lf 123158188507288) (lf 123158188507288)) (node (lf 44535388872717) (lf 139650191573046) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 130851279847436) (lf 136905372803301) (lf 136905372803301)) (lf 3408201))) (node (node (node (lf 110511187435657) (lf 7084234350616960499728) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288670225) (lf 7600959365160463040542) (lf 3288670225) (lf 3288670225)) (node (lf 132505178579089) (lf 9371954901322555981888) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107241) (lf 1062952877293404198) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750792) (lf 9371765723749927010320) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 35737953558569) (lf 1474612) (lf 35737953558569) (lf 35737953558569)) (node (lf 761931) (lf 14966816824) (lf 761931) (lf 761931)) (node (lf 1693419988264353848) (lf 15973449838) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1026937276696404100) (lf 7084369478396991160372) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1925351) (lf 6272631652368769122316) (lf 1925351) (lf 1925351)) (lf 3522833)) (node (node (lf 10847144912192706764806) (lf 9298167903037351002136) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 130306960629901) (lf 9371873831031705026614) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 7010510426915794632724) (lf 7449960491) (lf 7449960491)) (lf 3391829)))) (node (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 113260301500446) (lf 26940786647049) (lf 26940786647049)) (node (lf 131405532684431) (lf 138551887888456) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 882808890990297108) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13624500363) (lf 9371657637358869921808) (lf 13624500363) (lf 13624500363)) (node (lf 133602945179827) (lf 9372062969021915398174) (lf 133602945179827) (lf 133602945179827)) (node (lf 8117540287063797563540) (lf 9298086866831360507980) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16846348531) (lf 129753781469226) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 8265042144118633463824) (lf 3422724115) (lf 3422724115)) (node (lf 16913006781) (lf 1638472) (lf 16913006781) (lf 16913006781)) (node (lf 1663131) (lf 7010393326728413020168) (lf 1663131) (lf 1663131)) (lf 208915598884972)) (node (node (lf 156136825372692) (lf 9297969744653746339864) (lf 156136825372692) (lf 156136825372692)) (node (lf 99135754527523827993837576) (lf 8855301945472603127860) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15369543845) (lf 846773496364531724) (lf 15369543845) (lf 15369543845)) (lf 3178789))) (node (node (node (lf 2617319431) (lf 3408249) (lf 2617319431) (lf 2617319431)) (node (lf 128104984289445) (lf 9371756724247253647390) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843434513) (lf 131956428636256) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503521126143666995278) (lf 846770199440212004) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 112159850864772) (lf 1179664) (lf 112159850864772) (lf 112159850864772)) (node (lf 12148170901) (lf 109962437656616) (lf 12148170901) (lf 12148170901)) (node (lf 1728663) (lf 950340894362599432) (lf 1728663) (lf 1728663)) (node (lf 16980287669) (lf 129754184122416) (lf 16980287669) (lf 16980287669))) (node (node (lf 5704425477) (lf 9371954874934276915216) (lf 5704425477) (lf 5704425477)) (node (lf 1144019871287656606) (lf 112163608428616) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 16980386013) (lf 846770197561163784) (lf 16980386013) (lf 16980386013)) (lf 115457101795695841518534718)) (node (node (lf 10671562897) (lf 131951596797976) (lf 10671562897) (lf 10671562897)) (node (lf 1663051) (lf 9371954894725486215220) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 1062952875548573708) (lf 66528037642313) (lf 66528037642313)) (lf 3359031))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288686629) (lf 131951999451166) (lf 3288686629) (lf 3288686629)) (node (lf 114912858316945) (lf 9371846814931498893376) (lf 114912858316945) (lf 114912858316945)) (node (lf 62129856946225) (lf 11006312484) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1187857) (lf 7600869285471334072336) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 9371846801737359360040) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272277) (lf 1004396186398179364) (lf 15101272277) (lf 15101272277)) (node (lf 16712130791) (lf 15570108472) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080563219) (lf 9371657641756916432920) (lf 2080563219) (lf 2080563219)) (node (lf 55531042054213) (lf 138552693194836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401457348696) (lf 6493893502061884063756) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227913)) (node (node (lf 3557105701) (lf 8855337958876459368472) (lf 3557105701) (lf 3557105701)) (node (lf 100344237589254090412032012) (lf 7822284278442500816950) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835899561) (lf 9529917454) (lf 136904835899561) (lf 136904835899561)) (lf 3391821))) (node (node (node (lf 7379382255801213173892) (lf 7822104113566684741648) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7583703057) (lf 9371846796239801221150) (lf 7583703057) (lf 7583703057)) (node (lf 132506252353681) (lf 7600977402648716738632) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 6567833617236861780010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97316511015053) (lf 113259361976336) (lf 97316511015053) (lf 97316511015053)) (node (lf 66524279136281) (lf 113261777895476) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007699) (lf 1826872) (lf 1007699) (lf 1007699)) (node (lf 16712016089) (lf 129757942218856) (lf 16712016089) (lf 16712016089))) (node (node (lf 10330573011789929414664) (lf 112160387203096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 13893181639) (lf 9297978767246163886132) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 846766899294666764) (lf 1876069) (lf 1876069)) (lf 3424537)) (node (node (lf 126456052383911) (lf 9298275989428408090648) (lf 126456052383911) (lf 126456052383911)) (node (lf 8707854109071898132620) (lf 9372080996614564446262) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 7010528441314304147476) (lf 15906726059) (lf 15906726059)) (lf 3539285))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3391835) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 26940786663461) (lf 92369580261406) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 123158187999296) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 7010555462912068419604) (lf 15772246187) (lf 15772246187))) (node (node (lf 1006739467) (lf 6198817656675055681552) (lf 1006739467) (lf 1006739467)) (node (lf 106114751733905) (lf 8855364983772758523934) (lf 106114751733905) (lf 106114751733905)) (node (lf 8855446076609772716176) (lf 7822347338732888768584) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132506789224625) (lf 801734195918815274) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 114910844559503) (lf 139647641436176) (lf 114910844559503) (lf 114910844559503)) (node (lf 66524279119913) (lf 139650057355316) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608356753915930) (lf 1728700) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615723)) (node (node (lf 10268876937) (lf 138548666662936) (lf 10268876937) (lf 10268876937)) (node (lf 1035941177416278150) (lf 113261777895476) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315693605) (lf 846767998806310924) (lf 7315693605) (lf 7315693605)) (lf 3391773))) (node (node (node (lf 11074084997) (lf 3162479) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061833) (lf 138549069316126) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092016033906830) (lf 138552156323916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 8707800032884510294036) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5167521805) (lf 7379454313390888255504) (lf 5167521805) (lf 5167521805)) (node (lf 1482805) (lf 112161460944936) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 9150666037728258162766) (lf 974919) (lf 974919)) (node (lf 16712097973) (lf 855780690384846896) (lf 16712097973) (lf 16712097973))) (node (node (lf 12013723795) (lf 7600977371862391160848) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956087) (lf 1966192) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 6051198663690790535176) (lf 6510321741) (lf 6510321741)) (lf 16980599021)) (node (node (lf 10551960965571011592206) (lf 7527091320773662916632) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912455614601) (lf 9150485879449511854132) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577798375) (lf 7010564465713276665868) (lf 16577798375) (lf 16577798375)) (lf 3211559))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 8560081976655523119240) (lf 7600878300367170224158) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 53331750395921) (lf 138554572243056) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735759) (lf 846773497975144484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 43432789794827) (lf 116557896908816) (lf 43432789794827) (lf 43432789794827)) (node (lf 846776247694688404) (lf 136350717116456) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777753) (lf 950340894631034892) (lf 1777753) (lf 1777753)) (node (lf 1117025763797401780) (lf 855787295239290930) (lf 1117025763797401780) (lf 1117025763797401780))) (node (node (lf 117108257235077) (lf 6641539518842936737816) (lf 117108257235077) (lf 117108257235077)) (node (lf 1441187619047669808) (lf 116561923440716) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 794719) (lf 103363220275208) (lf 794719) (lf 794719)) (lf 1148555359906676926)) (node (node (lf 15101075615) (lf 7527136356769936703512) (lf 15101075615) (lf 15101075615)) (node (lf 15772278987) (lf 112162400469046) (lf 15772278987) (lf 15772278987)) (node (lf 108807456308923179341512744) (lf 8560226075896518934540) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3440961))) (node (node (node (lf 79791760605869320014209028) (lf 3539327) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7315218445) (lf 7527136360068471586846) (lf 7315218445) (lf 7315218445)) (node (lf 123709085573265) (lf 8855365002464456196160) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695729) (lf 12617809956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44533509398543) (lf 9371756716550672252944) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220161174) (lf 8855364989270316662824) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711950553) (lf 116011094556710) (lf 16711950553) (lf 16711950553)) (node (lf 17114783927) (lf 12752224318) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268893319) (lf 7527028270378879615000) (lf 10268893319) (lf 10268893319)) (node (lf 112713432342661) (lf 139653010145376) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 6272559594774731063308) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293455)) (node (node (lf 98967322140804) (lf 8855355973274968883224) (lf 98967322140804) (lf 98967322140804)) (node (lf 114912724082829) (lf 8265042165009354391606) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150666052579048063176) (lf 114358739402766) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440975)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 31339370061863) (lf 9297915704756752678942) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644899552838074382) (lf 139650862661696) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930661) (lf 7674647256766074994708) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (node (lf 131954281685160) (lf 9298113863140357341214) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728659) (lf 9298113886230101524552) (lf 1728659) (lf 1728659)) (node (lf 1085498367919390896) (lf 1062942977796014122) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11879456909) (lf 8855301925681393827856) (lf 11879456909) (lf 11879456909)) (node (lf 66524816023577) (lf 113261912113206) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056413) (lf 5239505895649074839560) (lf 2056413) (lf 2056413)) (lf 16980599027)) (node (node (lf 221203) (lf 7084360455804573614104) (lf 221203) (lf 221203)) (node (lf 57729796874309) (lf 136351522422836) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 6567806579146423091212) (lf 15638241477) (lf 15638241477)) (lf 3522845))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 97318121824421) (lf 7379508364282998194206) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434573) (lf 136353267253326) (lf 62127843434573) (lf 62127843434573)) (node (lf 1135039063399416012) (lf 6494001601647080685604) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 112709673787531) (lf 8264898028930557345808) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 9372062995410194464846) (lf 1777875) (lf 1777875)) (node (lf 16980582613) (lf 936852088397889584) (lf 16980582613) (lf 16980582613))) (node (node (lf 3556941843) (lf 9298077826646756917264) (lf 3556941843) (lf 3556941843)) (node (lf 140200686117047) (lf 112163071557696) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 846766899026231304) (lf 8389369941) (lf 8389369941)) (lf 139104127525053)) (node (node (lf 86441664369572064459407374) (lf 9371765728147973521432) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128107668971721) (lf 8265060178308352278580) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 1044912086343680012) (lf 16040911047) (lf 16040911047)) (lf 3162411))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9371765731446508404766) (lf 1400875) (lf 1400875)) (node (lf 62127843385361) (lf 139654889193596) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080995317913796814) (lf 7674647265562168016932) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 113809185431691) (lf 138548129792016) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638441930791) (lf 7822284270745919422504) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385241) (lf 116011094343692) (lf 5973385241) (lf 5973385241)) (node (lf 8523817079) (lf 129754318340146) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 7379409281792660979736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926222979120) (lf 116562057658446) (lf 175926222979120) (lf 175926222979120)) (node (lf 1843423) (lf 1062952875280138248) (lf 1843423) (lf 1843423)) (lf 3252619)) (node (node (lf 15101075601) (lf 9150449835259330035736) (lf 15101075601) (lf 15101075601)) (node (lf 59928551710789) (lf 131953610063926) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789404841) (lf 8707908114877520871436) (lf 132506789404841) (lf 132506789404841)) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 6641512492847125954576) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315169293) (lf 9298023791147809767454) (lf 7315169293) (lf 7315169293)) (node (lf 114912724066449) (lf 8855446067257749012544) (lf 114912724066449) (lf 114912724066449)) (node (lf 13577312605488510795824) (lf 8560081975002093977638) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 44533509398537) (lf 7527091316375616405520) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953558581) (lf 9298167911833444024360) (lf 35737953558581) (lf 35737953558581)) (node (lf 16711884953) (lf 950367285460631602) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 13960183888) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10671546503) (lf 9150341748868272947224) (lf 10671546503) (lf 10671546503)) (node (lf 1026937276964864197) (lf 138555109113976) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1892581) (lf 7010429357724455305228) (lf 1892581) (lf 1892581)) (lf 3440913)) (node (node (lf 125356406513796) (lf 9298086838244058185752) (lf 125356406513796) (lf 125356406513796)) (node (lf 121510062301325) (lf 9371864823832450269238) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150666052579047833768) (lf 846766899831537684) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3211601)))) (node (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (node (lf 57728185999399) (lf 105563719991326) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967695) (lf 123158724870216) (lf 131405666967695) (lf 131405666967695)) (node (lf 68726792429645) (lf 936830091722686484) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11476787339) (lf 7600770206279531741200) (lf 11476787339) (lf 11476787339)) (node (lf 1466419) (lf 9298239963929923944478) (lf 1466419) (lf 1466419)) (node (lf 12544200349672429731860) (lf 9372081006510169096264) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2023667) (lf 936852087995236394) (lf 2023667) (lf 2023667))) (node (node (lf 14026940553) (lf 7527172381168909221904) (lf 14026940553) (lf 14026940553)) (node (lf 139101174472885) (lf 138550679928886) (lf 139101174472885) (lf 139101174472885)) (node (lf 2056403) (lf 6567671468958578475016) (lf 2056403) (lf 2056403)) (lf 1144052860663513322)) (node (node (lf 86871821664394) (lf 8264952076524132401176) (lf 86871821664394) (lf 86871821664394)) (node (lf 99135754527527676485877828) (lf 7600923348458071916596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 93467883945996) (lf 15906676901) (lf 15906676901)) (lf 3473695))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104984289447) (lf 8264952079822667284510) (lf 128104984289447) (lf 128104984289447)) (node (lf 44535523123217) (lf 131955623329876) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 6494019616045590200356) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918813498284261508) (lf 9371702673355143708688) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12685058227) (lf 100066832859176) (lf 12685058227) (lf 12685058227)) (node (lf 1777815) (lf 9298276037806919712880) (lf 1777815) (lf 1777815)) (node (lf 16711852213) (lf 7674728336952530599984) (lf 16711852213) (lf 16711852213))) (node (node (lf 5704458261) (lf 9298113855443775946768) (lf 5704458261) (lf 5704458261)) (node (lf 139650863194294) (lf 136352327729216) (lf 139650863194294) (lf 139650863194294)) (node (lf 1024093) (lf 846767998537875464) (lf 1024093) (lf 1024093)) (lf 14093884496544902398014)) (node (node (lf 12819095703) (lf 113259898847256) (lf 12819095703) (lf 12819095703)) (node (lf 8560262138234951729288) (lf 9298086853637220974644) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 882808890453426188) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195187))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 22541666230281) (lf 22541666230281)) (node (lf 15704875146) (lf 113260301500446) (lf 15704875146) (lf 15704875146)) (node (lf 114912858317001) (lf 8265042170506912530496) (lf 114912858317001) (lf 114912858317001)) (node (lf 1974385) (lf 936838887815708708) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321764490) (lf 7084360451406527102992) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638307680279) (lf 7822320299542938452008) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 116011094409236) (lf 8120901705) (lf 8120901705)) (node (lf 7986798647) (lf 882809985133166648) (lf 7986798647) (lf 7986798647))) (node (node (lf 1237015) (lf 8264852997332330070040) (lf 1237015) (lf 1237015)) (node (lf 106115624304816) (lf 138552290541646) (lf 106115624304816) (lf 106115624304816)) (node (lf 1843297) (lf 114358336749576) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 123158188507280) (lf 7600959361861928157208) (lf 123158188507280) (lf 123158188507280)) (node (lf 59928820162573) (lf 7379562420672666271798) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 6272559595874242691086) (lf 132506789388489) (lf 132506789388489)) (lf 3424585))) (node (node (node (lf 110512261177481) (lf 7379382255796850196496) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703081) (lf 8855337962174994251806) (lf 7583703081) (lf 7583703081)) (node (lf 132506252353737) (lf 9298239982621621616704) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107217) (lf 12617826342) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389090457605734408) (lf 105562780467216) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 35737953558553) (lf 105565196386356) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007709) (lf 116011630624824) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 127556100358206) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1253401) (lf 1245208) (lf 1253401) (lf 1253401)) (node (lf 1026937276964839556) (lf 7527091336166825705524) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1990887) (lf 6493992581253686394892) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 100616656707719) (lf 9371954879332323426328) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854109071898132676) (lf 9371900852629469298742) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 6494019607249497178132) (lf 16040960235) (lf 16040960235)) (lf 3424597)))) (node (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128485) (lf 116558836432926) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125297862) (lf 139651399532616) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127639757) (lf 1062952876085444628) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7453250302387237781643) (lf 92368640737296) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 100067639189650) (lf 9372080983420424912926) (lf 100067639189650) (lf 100067639189650)) (node (lf 729159) (lf 9298167931624653324364) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 801737494453698608) (lf 16577880243) (lf 16577880243))) (node (node (lf 10134659219) (lf 8855337954478412857360) (lf 10134659219) (lf 10134659219)) (node (lf 16912982196) (lf 1671244) (lf 16912982196) (lf 16912982196)) (node (lf 2056347) (lf 7674476113383164837896) (lf 2056347) (lf 2056347)) (lf 208915598884956)) (node (node (lf 156136825372684) (lf 9371756720948718764056) (lf 156136825372684) (lf 156136825372684)) (node (lf 99135754527527676485877768) (lf 9150449850652492824628) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 7674638245168773726220) (lf 7449944167) (lf 7449944167)) (lf 3195173))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 128104447385737) (lf 100066161770526) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395977) (lf 136354475212896) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735787) (lf 8707628904894762926116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1171471) (lf 105562780467216) (lf 1171471) (lf 1171471)) (node (lf 103915996881045) (lf 112161460944936) (lf 103915996881045) (lf 103915996881045)) (node (lf 2023623) (lf 950356287525617672) (lf 2023623) (lf 2023623)) (node (lf 15369674933) (lf 130853695766576) (lf 15369674933) (lf 15369674933))) (node (node (lf 5704687637) (lf 9298275985030361579536) (lf 5704687637) (lf 5704687637)) (node (lf 139650796011678) (lf 131954818023496) (lf 139650796011678) (lf 139650796011678)) (node (lf 14832804045) (lf 846773496096096264) (lf 14832804045) (lf 14832804045)) (lf 140204578889919)) (node (node (lf 12953313433) (lf 136349643374616) (lf 12953313433) (lf 12953313433)) (node (lf 5302231115) (lf 9298239976024551850036) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 1071960074803331084) (lf 66528037642281) (lf 66528037642281)) (lf 3211577))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288686605) (lf 136350046027806) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573321) (lf 7600977398250670227520) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856913489) (lf 855787294299766820) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9346855575561) (lf 8264952072126085890064) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 8855355982071061905448) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564368585) (lf 116011094540324) (lf 14564368585) (lf 14564368585)) (node (lf 16712130743) (lf 15838576696) (lf 16712130743) (lf 16712130743))) (node (node (lf 2080563207) (lf 92369177608216) (lf 2080563207) (lf 2080563207)) (node (lf 46734143692805) (lf 139652204838996) (lf 46734143692805) (lf 46734143692805)) (node (lf 1585320401457348688) (lf 846754804666581004) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3293449)) (node (node (lf 6778429477) (lf 9150485864056349065240) (lf 6778429477) (lf 6778429477)) (node (lf 100344827885064449117683724) (lf 8265006136212335362102) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803273) (lf 936852086116188174) (lf 136905372803273) (lf 136905372803273)) (lf 3457357))) (node (node (node (lf 7379454313395251101828) (lf 8855121781696298680336) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416572945) (lf 7600977379558972555294) (lf 35737416572945) (lf 35737416572945)) (node (lf 8855446076609906966728) (lf 8265060189303468556360) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507191877809) (lf 792726996664057898) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114908697059469) (lf 123154966773776) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737953542185) (lf 116560312827956) (lf 35737953542185) (lf 35737953542185)) (node (lf 679963) (lf 116011631607876) (lf 679963) (lf 679963)) (node (lf 136905708339416) (lf 130857453863016) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10330573028832560988180) (lf 113259898847256) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 15503794375) (lf 9371765743541136310324) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 7674584201973245181964) (lf 7315726437) (lf 7315726437)) (lf 3473689)) (node (node (lf 126455112851590) (lf 9372080980121890029592) (lf 126455112851590) (lf 126455112851590)) (node (lf 8707854107422429315212) (lf 109964048269376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 8707628896098669903892) (lf 16846282987) (lf 16846282987)) (lf 3359063))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 31338833174565) (lf 7084306415907579953182) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 131954281152576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 8707655917696434176020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 86871082516496) (lf 2885787659) (lf 2885787659)) (node (lf 132504104607913) (lf 9150512888952648220702) (lf 132504104607913) (lf 132504104607913)) (node (lf 696403) (lf 8855365006862502707272) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 7010564482205951082538) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9731940489) (lf 7379562399781945344016) (lf 9731940489) (lf 9731940489)) (node (lf 66524279119897) (lf 1490998) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827037) (lf 1827004) (lf 1827037) (lf 1827037)) (lf 8523833459)) (node (node (lf 972861642219094152) (lf 139648178307096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1646665) (lf 116560312827956) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 8560036924712169029644) (lf 6778560549) (lf 6778560549)) (lf 3440925))) (node (node (node (lf 13221568645) (lf 3244399) (lf 13221568645) (lf 13221568645)) (node (lf 57728186064937) (lf 139648580960286) (lf 57728186064937) (lf 57728186064937)) (node (lf 1712209) (lf 139651667968076) (lf 1712209) (lf 1712209)) (node (lf 9298240007368016167116) (lf 127553281785876) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5167521805) (lf 7527028265980833103888) (lf 5167521805) (lf 5167521805)) (node (lf 31339638579237) (lf 113260972589096) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 9298239990318203011150) (lf 581655) (lf 581655)) (node (lf 16980533461) (lf 1044931877552980016) (lf 16980533461) (lf 16980533461))) (node (node (lf 12013756563) (lf 8265060158517142978576) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956063) (lf 2031736) (lf 69823350956063) (lf 69823350956063)) (node (lf 8389402717) (lf 6272559592575707807752) (lf 8389402717) (lf 8389402717)) (lf 16980598973)) (node (node (lf 10551960982613777399830) (lf 7600878297068635340824) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035269) (lf 9298059832039456702516) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257863) (lf 8707664920497642422284) (lf 15638257863) (lf 15638257863)) (lf 3227943))) (node (node (node (lf 11208351879) (lf 3187075) (lf 11208351879) (lf 11208351879)) (node (lf 1044928033423917192) (lf 7822239229252087496734) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843418129) (lf 139654083887216) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773485263) (lf 8560081973902582349860) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 9961376916589078724614) (lf 123154966773776) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1499191) (lf 138549740404776) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 950356287794053132) (lf 6510288981) (lf 6510288981)) (node (lf 1135040162306883764) (lf 936852088532107314) (lf 1135040162306883764) (lf 1135040162306883764))) (node (node (lf 117110136316053) (lf 6715326495137909162008) (lf 117110136316053) (lf 117110136316053)) (node (lf 175926223028280) (lf 131955086458956) (lf 175926223028280) (lf 175926223028280)) (node (lf 778319) (lf 9127264264) (lf 778319) (lf 778319)) (lf 1148553160883421374)) (node (node (lf 12953264273) (lf 7600923333064909127704) (lf 12953264273) (lf 12953264273)) (node (lf 13893197963) (lf 113261912113206) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487591464) (lf 8707800028486463782924) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473729))) (node (node (node (lf 84122371432583) (lf 5829855753602429288464) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288637453) (lf 7600923336363444011038) (lf 3288637453) (lf 3288637453)) (node (lf 132505178595473) (lf 9298086860234290741312) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722499121) (lf 129753378816036) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 26939175837705) (lf 100065222246416) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986125593821334) (lf 9298113868637915480104) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101272217) (lf 14161362986) (lf 15101272217) (lf 15101272217)) (node (lf 16577781943) (lf 1062957276816310340) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282175639) (lf 7600815246673852039192) (lf 12282175639) (lf 12282175639)) (node (lf 117111478853765) (lf 136355548954736) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 6493920523659648335884) (lf 843877) (lf 843877)) (lf 3326223)) (node (node (lf 125356406538405) (lf 9298077831044803428376) (lf 125356406538405) (lf 125356406538405)) (node (lf 130305886871693) (lf 9298059833138968330294) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063144) (lf 129751902421006) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3457359)))) (node (node (node (node (lf 1204359) (lf 3473761) (lf 1204359) (lf 1204359)) (node (lf 26940786663433) (lf 98966650126366) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967755) (lf 112163608428616) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930637) (lf 97866467393556) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 7084261372214724771856) (lf 11476770955) (lf 11476770955)) (node (lf 131953274978448) (lf 9371900839435329765406) (lf 131953274978448) (lf 131953274978448)) (node (lf 1744981) (lf 9371900862525073948744) (lf 1744981) (lf 1744981)) (node (lf 1085498367650955440) (lf 11408965674) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 14026940557) (lf 9150449830861283524624) (lf 14026940557) (lf 14026940557)) (node (lf 66524279021593) (lf 116560447045686) (lf 66524279021593) (lf 66524279021593)) (node (lf 1810587) (lf 6051162634893771505672) (lf 1810587) (lf 1810587)) (lf 16980599019)) (node (node (lf 221195) (lf 7379508360984463310872) (lf 221195) (lf 221195)) (node (lf 44535120437257) (lf 138550545711156) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 765688906225369100) (lf 15638241445) (lf 15638241445)) (lf 3359007))) (node (node (node (lf 11074183301) (lf 3441009) (lf 11074183301) (lf 11074183301)) (node (lf 92919941079177) (lf 7527082316872943042590) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523155985) (lf 138552290541646) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135037413930598604) (lf 747687701855387684) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112709673787525) (lf 8855193839290336739344) (lf 112709673787525) (lf 112709673787525)) (node (lf 1387139475112869908) (lf 139649252048936) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1827033) (lf 9372081009808703979598) (lf 1827033) (lf 1827033)) (node (lf 16980582581) (lf 1062952877964492848) (lf 16980582581) (lf 16980582581))) (node (node (lf 5704425491) (lf 9371864802941729341456) (lf 5704425491) (lf 5704425491)) (node (lf 140200686117023) (lf 113262583201856) (lf 140200686117023) (lf 140200686117023)) (node (lf 761941) (lf 8560027915313891016712) (lf 761941) (lf 761941)) (lf 1139548160517701820)) (node (node (lf 10671579279) (lf 105563317338136) (lf 10671579279) (lf 10671579279)) (node (lf 8560262142083443769540) (lf 9298077846437966217268) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 1062926485121597452) (lf 16040911015) (lf 16040911015)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 163834346430474) (lf 105563719991326) (lf 163834346430474) (lf 163834346430474)) (node (lf 62128917192721) (lf 7527172407557188288576) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374734) (lf 8707664933691781955620) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 113810124972175) (lf 139647641436176) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930775) (lf 8265006128515753967656) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288969) (lf 950367282910494732) (lf 6510288969) (lf 6510288969)) (node (lf 8121147447) (lf 104466221613112) (lf 8121147447) (lf 8121147447))) (node (node (lf 954862087250813074) (lf 7526983234382605828120) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953575613) (lf 123159127523406) (lf 12953575613) (lf 12953575613)) (node (lf 1827023) (lf 12617580552) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 105563720712336) (lf 9298023787849274884120) (lf 105563720712336) (lf 105563720712336)) (node (lf 42336231399437) (lf 136351656640566) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835915977) (lf 127552744914956) (lf 136904835915977) (lf 136904835915977)) (lf 3195205))) (node (node (node (lf 84122371432581) (lf 6715299469142098378768) (lf 84122371432581) (lf 84122371432581)) (node (lf 1450033) (lf 9371810767442782191646) (lf 1450033) (lf 1450033)) (node (lf 132506252353741) (lf 9150593972437638709312) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 103365233541158) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10035389073414974177288) (lf 7600878292670588829712) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339772813337) (lf 9298239969427482083368) (lf 31339772813337) (lf 31339772813337)) (node (lf 9150593986187708924056) (lf 1044951123972915250) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1693419988264484952) (lf 15570796648) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 12282224791) (lf 9297915701458217795608) (lf 12282224791) (lf 12282224791)) (node (lf 954875284611965060) (lf 139654889193596) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925349) (lf 8707529812508821061644) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 1368103) (lf 9371873814539030609944) (lf 1368103) (lf 1368103)) (node (lf 130306155323533) (lf 7822347328837284118582) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052578913616040) (lf 7674584206371291693076) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3342673)))) (node (node (node (node (lf 1409359877) (lf 3195235) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 109961766567966) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 131954818023496) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389501005) (lf 9932570644) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624270987) (lf 9150296708473952649232) (lf 13624270987) (lf 13624270987)) (node (lf 1378131176279400466) (lf 9372026940224896368670) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 14832803989) (lf 8855365009061525962828) (lf 14832803989) (lf 14832803989)) (node (lf 2056435) (lf 1062952877561839658) (lf 2056435) (lf 2056435))) (node (node (lf 14027202705) (lf 7600959357463881646096) (lf 14027202705) (lf 14027202705)) (node (lf 12886450356) (lf 139650191573046) (lf 12886450356) (lf 12886450356)) (node (lf 1728667) (lf 630578718380752904) (lf 1728667) (lf 1728667)) (lf 2072701)) (node (node (lf 156132396138508) (lf 8855247886883911794712) (lf 156132396138508) (lf 156132396138508)) (node (lf 99135164195684672269221896) (lf 7822284277342989189172) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1876165) (lf 6567833600744187363340) (lf 1876165) (lf 1876165)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 128104447402121) (lf 8855247890182446678046) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192783) (lf 136353669906516) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438324303) (lf 6567806592340562624548) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 112159850864778) (lf 98965710602256) (lf 112159850864778) (lf 112159850864778)) (node (lf 99517816152213) (lf 9371765736944066543656) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 9372081032898448162936) (lf 1728711) (lf 1728711)) (node (lf 16980418773) (lf 114361021104176) (lf 16980418773) (lf 16980418773))) (node (node (lf 46732801155093) (lf 9150593946049359642640) (lf 46732801155093) (lf 46732801155093)) (node (lf 1144019871287656606) (lf 138551351017536) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101305045) (lf 7010510420318724866056) (lf 15101305045) (lf 15101305045)) (lf 14093884496544365527102)) (node (node (lf 12819095695) (lf 116558433779736) (lf 12819095695) (lf 12819095695)) (node (lf 8560262142083443769480) (lf 8855446060660679245876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 936852085981970444) (lf 1908841) (lf 1908841)) (lf 3309875))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 40133852274697) (lf 40133852274697)) (node (lf 15704875146) (lf 116558836432926) (lf 15704875146) (lf 15704875146)) (node (lf 123709085573325) (lf 8855337980866691924032) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946281) (lf 1044925280483213348) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 927828394321764486) (lf 7379508356586416799760) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 30239992635415) (lf 9150485872852442087464) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973286937) (lf 950367283447365652) (lf 5973286937) (lf 5973286937)) (node (lf 16712130803) (lf 12751192120) (lf 16712130803) (lf 16712130803))) (node (node (lf 2080579607) (lf 8855148807692109463576) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517712) (lf 129751499767816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178761)) (node (node (lf 123158188458128) (lf 7822320290746845429784) (lf 123158188458128) (lf 123158188458128)) (node (lf 59928551661581) (lf 7527136373262611120182) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789388457) (lf 846773496498749454) (lf 132506789388457) (lf 132506789388457)) (lf 3457353))) (node (node (node (lf 110512261243017) (lf 7526956208386795044880) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477585) (lf 9150485867354883948574) (lf 4362477585) (lf 4362477585)) (node (lf 123709085524113) (lf 9372062987713613070400) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507192107185) (lf 127554489745446) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 79724190736521) (lf 109960827043856) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524816023607) (lf 109963242962996) (lf 66524816023607) (lf 66524816023607)) (node (lf 761883) (lf 127557509644344) (lf 761883) (lf 761883)) (node (lf 13872496543862660726840) (lf 114362363281476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 31337759285257) (lf 105563317338136) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630279) (lf 7600878312461798129716) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 6567779557548658819084) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 127005875314855) (lf 9298239960631389061144) (lf 127005875314855) (lf 127005875314855)) (node (lf 8117504253868195217548) (lf 9298167919530025418806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 765693304271880212) (lf 16846266603) (lf 16846266603)) (lf 3473749)))) (node (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 123155906297886) (lf 31338833158153) (lf 31338833158153)) (node (lf 8191291231262545068174) (lf 123158993305676) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091621) (lf 12617678868) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 6641584550441164013584) (lf 1155085) (lf 1155085)) (node (lf 133053122248883) (lf 1376296) (lf 133053122248883) (lf 133053122248883)) (node (lf 974937) (lf 9150666036628746534988) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 8707664940288851722288) (lf 16846315699) (lf 16846315699))) (node (node (lf 10403094675) (lf 9150485859658302554128) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550132) (lf 1687630) (lf 138551351550132) (lf 138551351550132)) (node (lf 9224371956932425629850) (lf 76974940848136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1711436586065690716)) (node (node (lf 1279072873453092876) (lf 100065759117336) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99135754527527676485861384) (lf 7527172400960118521908) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274535) (lf 8560081960708442816524) (lf 7047274535) (lf 7047274535)) (lf 3309861))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 128104984289417) (lf 7084369466302363254814) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843418185) (lf 138553498501216) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090831) (lf 93469494558756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 17043571204107) (lf 109960827043856) (lf 17043571204107) (lf 17043571204107)) (node (lf 12685058213) (lf 116559507521576) (lf 12685058213) (lf 12685058213)) (node (lf 1630359) (lf 950357387037261832) (lf 1630359) (lf 1630359)) (node (lf 1135043461781422292) (lf 936846584397103154) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 83418980840614172431630340) (lf 9372062961325334003728) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1581121) (lf 138551887888456) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 8560081958509419560968) (lf 16980353237) (lf 16980353237)) (lf 140204578824383)) (node (node (lf 15100797081) (lf 138548666662936) (lf 15100797081) (lf 15100797081)) (node (lf 13893214411) (lf 9372026952319524274228) (lf 13893214411) (lf 13893214411)) (node (lf 62129453998121) (lf 12617613324) (lf 62129453998121) (lf 62129453998121)) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7315267627) (lf 138549069316126) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595529) (lf 8855355995265201438784) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913457) (lf 882808892064038948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44531361898509) (lf 8855247882485865283600) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 9150503887250951602216) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885013) (lf 14161313828) (lf 16711885013) (lf 16711885013)) (node (lf 17114783987) (lf 882809993186279486) (lf 17114783987) (lf 17114783987))) (node (node (lf 3691241495) (lf 6715371531134182948888) (lf 3691241495) (lf 3691241495)) (node (lf 11953940561512800755716) (lf 131956428636256) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1585320401457315920) (lf 7674485122781442850828) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326217)) (node (node (lf 10773348927599102173188) (lf 9298059816646293913624) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 100344827939109294114947084) (lf 9150449851752004452406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905372803241) (lf 1044938477173276686) (lf 136905372803241) (lf 136905372803241)) (lf 3490125))) (node (node (node (lf 7379454317793297612932) (lf 9150269686876188377104) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 62126769446953) (lf 8855355976573503766558) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855378520966094717072) (lf 8855355999663247949896) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507057856721) (lf 846773498377797674) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9731956873) (lf 131951059927056) (lf 9731956873) (lf 9731956873)) (node (lf 35737953542169) (lf 123157382692916) (lf 35737953542169) (lf 35737953542169)) (node (lf 1007691) (lf 114361826435152) (lf 1007691) (lf 1007691)) (node (lf 2056315) (lf 130857722298476) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560988168) (lf 116558433779736) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13490512007) (lf 105565196386356) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 8707601870102859120652) (lf 7047258181) (lf 7047258181)) (lf 3490073)) (node (node (lf 1035927981128999046) (lf 92369580261406) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8707854109071898083468) (lf 112163071557696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 6567833605142233874452) (lf 16040943819) (lf 16040943819)) (lf 3424599))))) (node (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 7822176178857304195102) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 136352327729216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 96766955749396) (lf 1941613) (lf 1941613))) (node (node (lf 2885804043) (lf 6641539514444890226704) (lf 2885804043) (lf 2885804043)) (node (lf 132503030800529) (lf 9298086841542593069086) (lf 132503030800529) (lf 132503030800529)) (node (lf 1745107) (lf 9150512912042392404040) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587504) (lf 8707664936990316838954) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 97316510998665) (lf 7527136352371890192400) (lf 97316510998665) (lf 97316510998665)) (node (lf 35737953443865) (lf 105565330604086) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810643) (lf 14966833214) (lf 1810643) (lf 1810643)) (lf 8523833451)) (node (node (lf 1269787) (lf 6715425574329711493144) (lf 1269787) (lf 1269787)) (node (lf 57729259987013) (lf 123157382692916) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906709733) (lf 91268860657676) (lf 15906709733) (lf 15906709733)) (lf 3473693))) (node (node (node (lf 10000375941) (lf 3342703) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 6715425577628246376478) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523156041) (lf 123159127523406) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399416036) (lf 129752305074196) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5167489029) (lf 7600815242275805528080) (lf 5167489029) (lf 5167489029)) (node (lf 31339638579221) (lf 123156577386536) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 9372026966613175435342) (lf 974871) (lf 974871)) (node (lf 16980533429) (lf 1062946276330897456) (lf 16980533429) (lf 16980533429))) (node (node (lf 1220629) (lf 8855355968876922372112) (lf 1220629) (lf 1220629)) (node (lf 69823216672799) (lf 2064508) (lf 69823216672799) (lf 69823216672799)) (node (lf 794717) (lf 6125057697579801018376) (lf 794717) (lf 794717)) (lf 139105067180221)) (node (node (lf 10551960982613777399822) (lf 8264961083723387158552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455598217) (lf 9371846808334429126708) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257831) (lf 97865930522636) (lf 15638257831) (lf 15638257831)) (lf 3309863))) (node (node (node (lf 13355835527) (lf 3219847) (lf 13355835527) (lf 13355835527)) (node (lf 1044931881915957384) (lf 8264961087021922041886) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192777) (lf 138555109113976) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203773452495) (lf 8707655926492527198244) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9961593089371192508422) (lf 131951059927056) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34638441930803) (lf 139649252048936) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385289) (lf 950357387305697292) (lf 5973385289) (lf 5973385289)) (node (lf 1135043460841767092) (lf 12617924658) (lf 1135043460841767092) (lf 1135043460841767092))) (node (node (lf 117110136283269) (lf 86871619387416) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028272) (lf 138552156323916) (lf 175926223028272) (lf 175926223028272)) (node (lf 1040479) (lf 855787292420718600) (lf 1040479) (lf 1040479)) (lf 9408965512754617893054)) (node (node (lf 15100747921) (lf 7822284261949826400280) (lf 15100747921) (lf 15100747921)) (node (lf 1053955576194228362) (lf 116560447045686) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 108807751488355205353373736) (lf 8781587004781436207116) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3506497))) (node (node (node (lf 110510650499207) (lf 6198790635077291409424) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267621) (lf 7822284265248361283614) (lf 7315267621) (lf 7315267621)) (node (lf 123709085556937) (lf 8855392024062220468288) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129454063665) (lf 792724797640802342) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 44531361882121) (lf 7084369458605781860368) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974220062870) (lf 9371900844932887904296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885001) (lf 116011094638640) (lf 16711885001) (lf 16711885001)) (node (lf 9372063017957968363702) (lf 13154877508) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671546515) (lf 7822176175558769311768) (lf 10671546515) (lf 10671546515)) (node (lf 117111747289221) (lf 138554572243056) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 6567707499954620760076) (lf 876645) (lf 876645)) (lf 3375377)) (node (node (lf 125355601207428) (lf 9371864807339775852568) (lf 125355601207428) (lf 125355601207428)) (node (lf 130306155323589) (lf 9371846809433940754486) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855486620552901755048) (lf 130851414065166) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3490127)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 57727649128487) (lf 100066161770526) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967751) (lf 113263120072776) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389533805) (lf 103364025581588) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624254603) (lf 7379409277394614468624) (lf 13624254603) (lf 13624254603)) (node (lf 131954281685136) (lf 9298167906335885885470) (lf 131954281685136) (lf 131954281685136)) (node (lf 12544200349672429731908) (lf 9372026963314640552008) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1085497268139327664) (lf 855787294702420010) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 114910844559501) (lf 9298023783451228373008) (lf 114910844559501) (lf 114910844559501)) (node (lf 94298575369917379513745432) (lf 123157516910646) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056415) (lf 6124949611188743929864) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 10671579283) (lf 7527082313574408159256) (lf 10671579283) (lf 10671579283)) (node (lf 57729259970569) (lf 139650057355316) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941733) (lf 846770197829599244) (lf 1941733) (lf 1941733)) (lf 3408159))) (node (node (node (lf 13221666949) (lf 3457393) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402149) (lf 7600869293167915466782) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412361) (lf 139651802185806) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399366860) (lf 846768000416923684) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 79174300680324) (lf 9150341744470226436112) (lf 79174300680324) (lf 79174300680324)) (node (lf 1387139475112755220) (lf 98967321215016) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1777863) (lf 9298276029010826690656) (lf 1777863) (lf 1777863)) (node (lf 16711983317) (lf 12617908272) (lf 16711983317) (lf 16711983317))) (node (node (lf 1677893637) (lf 8855364976076177129488) (lf 1677893637) (lf 1677893637)) (node (lf 140200551833759) (lf 116561118134336) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 90169080578056) (lf 8389369933) (lf 8389369933)) (lf 2089087)) (node (node (lf 12819095707) (lf 109961363914776) (lf 12819095707) (lf 12819095707)) (node (lf 7969930299079227113608) (lf 7822347327737772490804) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 9395699724) (lf 16577781927) (lf 16577781927)) (lf 3244337))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1400970) (lf 109961766567966) (lf 1400970) (lf 1400970)) (node (lf 101553901283135817486237712) (lf 7600959383852160712768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1144046262788341966) (lf 97867541135396) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 711647915559436422) (lf 6715425569931664982032) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65425170178103) (lf 9371810772940340330536) (lf 65425170178103) (lf 65425170178103)) (node (lf 8120967257) (lf 950350790772703252) (lf 8120967257) (lf 8120967257)) (node (lf 7986896951) (lf 129754989428792) (lf 7986896951) (lf 7986896951))) (node (node (lf 954862087049461892) (lf 7600770210677578252312) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575601) (lf 131955220676686) (lf 12953575601) (lf 12953575601)) (node (lf 2089183) (lf 104462731952136) (lf 2089183) (lf 2089183)) (lf 3318163)) (node (node (lf 123155906756752) (lf 9371810764144247308312) (lf 123155906756752) (lf 123155906756752)) (node (lf 59928820162629) (lf 138550679928886) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915945) (lf 129751768203276) (lf 136904835915945) (lf 136904835915945)) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 83572547584016) (lf 92919001391241) (lf 92919001391241)) (node (lf 4362477609) (lf 7527172388865490616350) (lf 4362477609) (lf 4362477609)) (node (lf 123709085556881) (lf 9298167925027583557696) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312604388730732592) (lf 1044926379994841126) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10035389090457605750796) (lf 9297978747454954586128) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524279136309) (lf 100067638165556) (lf 66524279136309) (lf 66524279136309)) (node (lf 761939) (lf 14161510456) (lf 761939) (lf 761939)) (node (lf 1693419988264484920) (lf 15839232108) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 12282159239) (lf 98966247473176) (lf 12282159239) (lf 12282159239)) (node (lf 1026932878649892996) (lf 100067638165556) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1990885) (lf 81373255860236) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 1324114368224616454) (lf 9298113859841822457880) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 130305886822541) (lf 9298086854736732602422) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 90169885884436) (lf 7449976939) (lf 7449976939)) (lf 3375445)))) (node (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061861) (lf 112160789856286) (lf 31339370061861) (lf 31339370061861)) (node (lf 131405532717199) (lf 136352864600136) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104396091627) (lf 855787293226024980) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 9297870661063897497616) (lf 11476885643) (lf 11476885643)) (node (lf 1378164161628233746) (lf 9298275992726942973982) (lf 1378164161628233746) (lf 1378164161628233746)) (node (lf 14295802005) (lf 9150512914241415659596) (lf 14295802005) (lf 14295802005)) (node (lf 1990835) (lf 12617859114) (lf 1990835) (lf 1990835))) (node (node (lf 7674638247921714299016) (lf 7822320286348798918672) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 138551351550132) (lf 1572928) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056395) (lf 846753704886501384) (lf 2056395) (lf 2056395)) (lf 1711436586065690716)) (node (node (lf 1279072873453092876) (lf 9150395792063801491480) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 99135754491495030974873608) (lf 8265006135112823734324) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1876133) (lf 792710503989641228) (lf 1876133) (lf 1876133)) (lf 3522847))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 9297969747952281223198) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750412305) (lf 139652204838996) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438291535) (lf 765702100364902436) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112159649513604) (lf 100065222246416) (lf 112159649513604) (lf 112159649513604)) (node (lf 12148170917) (lf 105564391079976) (lf 12148170917) (lf 12148170917)) (node (lf 2023635) (lf 950336496316022792) (lf 2023635) (lf 2023635)) (node (lf 16980418741) (lf 127555160834096) (lf 16980418741) (lf 16980418741))) (node (node (lf 3556941829) (lf 9298167898639304491024) (lf 3556941829) (lf 3556941829)) (node (lf 139650863194270) (lf 139650862661696) (lf 139650863194270) (lf 139650863194270)) (node (lf 15101305037) (lf 8560036922513145774088) (lf 15101305037) (lf 15101305037)) (lf 14093884494345342271550)) (node (node (lf 8191210140077751713934) (lf 123155503644696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443753096) (lf 9298167918430513791028) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129454243913) (lf 1044938477039058956) (lf 62129454243913) (lf 62129454243913)) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 15704875146) (lf 123155906297886) (lf 15704875146) (lf 15704875146)) (node (lf 132505178595533) (lf 9298059838636526469184) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 1062939679261130788) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 927828394254614662) (lf 7527082309176361648144) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 93696104730989123407855638) (lf 9298059825442386935848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 1044951121959649300) (lf 8120901657) (lf 8120901657)) (node (lf 17114800375) (lf 936856480001851448) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691192343) (lf 9297870665461944008728) (lf 3691192343) (lf 3691192343)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 130851011411976) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211529)) (node (node (lf 1351717) (lf 8265042148516679974936) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 7600923349557583544374) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899593) (lf 7674638246268285353998) (lf 136904835899593) (lf 136904835899593)) (lf 3539273))) (node (node (node (lf 6198790635083801870468) (lf 7600743184681767469072) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7583834161) (lf 9298059819944828796958) (lf 7583834161) (lf 7583834161)) (node (lf 132505178546321) (lf 9372081002112122585152) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 129753513033766) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9731956877) (lf 112159850332176) (lf 9731956877) (lf 9731956877)) (node (lf 31339772715033) (lf 112162266251316) (lf 31339772715033) (lf 31339772715033)) (node (lf 680011) (lf 1728568) (lf 680011) (lf 680011)) (node (lf 1693419987324829752) (lf 129756331606096) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10330428896601853558792) (lf 109961363914776) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 5302198343) (lf 9150404814656219037748) (lf 5302198343) (lf 5302198343)) (node (lf 133056612319460) (lf 738667308461096972) (lf 133056612319460) (lf 133056612319460)) (lf 3408153)) (node (node (lf 100066833784966) (lf 9372026936926361485336) (lf 100066833784966) (lf 100066833784966)) (node (lf 8707800064226900869260) (lf 9371954895824997842998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 846770198366470164) (lf 15906726091) (lf 15906726091)) (lf 3490133)))) (node (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999397) (lf 131951999451166) (lf 57728185999397) (lf 57728185999397)) (node (lf 8781650092566125297806) (lf 131955086458956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8707718968091217477652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1140957189) (lf 92368640737296) (lf 1140957189) (lf 1140957189)) (node (lf 133052988022930) (lf 105564391079976) (lf 133052988022930) (lf 133052988022930)) (node (lf 729111) (lf 9298239989218691383372) (lf 729111) (lf 729111)) (node (lf 16980582643) (lf 97868346441776) (lf 16980582643) (lf 16980582643))) (node (node (lf 12013707411) (lf 9298059812248247402512) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 1736788) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 6493893499862860808200) (lf 1810525) (lf 1810525)) (lf 1711436586065690716)) (node (node (lf 156136825323532) (lf 7084369463003828371480) (lf 156136825323532) (lf 156136825323532)) (node (lf 110514274869385) (lf 7822320306140008218676) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 8707655913298387664908) (lf 7449927719) (lf 7449927719)) (lf 3326245))) (node (node (node (lf 10134560903) (lf 3473785) (lf 10134560903) (lf 10134560903)) (node (lf 792726454291169416) (lf 7379517371482252951582) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 6567833613938326896676) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 17043571204103) (lf 112159850332176) (lf 17043571204103) (lf 17043571204103)) (node (lf 12685058197) (lf 123156577386536) (lf 12685058197) (lf 12685058197)) (node (lf 2023575) (lf 116007603994632) (lf 2023575) (lf 2023575)) (node (lf 1135043461781422260) (lf 1062947375842525234) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 117108257235091) (lf 9372080975723843518480) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356228145) (lf 139651399532616) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 96766150443016) (lf 16980353229) (lf 16980353229)) (lf 1148555360443678942)) (node (node (lf 12953313425) (lf 139648178307096) (lf 12953313425) (lf 12953313425)) (node (lf 15772262603) (lf 9372080995515052818484) (lf 15772262603) (lf 15772262603)) (node (lf 66527500509225) (lf 104463000387596) (lf 66527500509225) (lf 66527500509225)) (lf 3375425))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 2885984269) (lf 139648580960286) (lf 2885984269) (lf 2885984269)) (node (lf 114912858284177) (lf 9298077853035035983936) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856716849) (lf 936852087592583204) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854089) (lf 9150395787665754980368) (lf 26939175854089) (lf 26939175854089)) (node (lf 855784546461073558) (lf 9298077839840896450600) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14564368537) (lf 14966620196) (lf 14564368537) (lf 14564368537)) (node (lf 16577880247) (lf 1044939579771912254) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893331) (lf 92369177608216) (lf 10268893331) (lf 10268893331)) (node (lf 11953940565911115702276) (lf 136354475212896) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15101305041) (lf 6051198665889813790732) (lf 15101305041) (lf 15101305041)) (lf 3162383)) (node (node (lf 99517145063557) (lf 9371846792941266337816) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344827939109294114897932) (lf 9298023804341949300790) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789159081) (lf 12617629710) (lf 132506789159081) (lf 132506789159081)) (lf 3359055))) (node (node (node (lf 7379454317793767399558) (lf 9297843639466133225488) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62126769446929) (lf 9298077834343338311710) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906966672) (lf 9150503904843137646664) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507057856689) (lf 8707655929791062081578) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 11879456911) (lf 136349106503696) (lf 11879456911) (lf 11879456911)) (node (lf 66524816023605) (lf 131953475846196) (lf 66524816023605) (lf 66524816023605)) (node (lf 614427) (lf 127557510332520) (lf 614427) (lf 614427)) (lf 8523849851)) (node (node (lf 10330573028832560971784) (lf 123155503644696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503843527) (lf 109963242962996) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 90169349013516) (lf 7047258149) (lf 7047258149)) (lf 3522841)) (node (node (lf 126456052375686) (lf 6641584558137745408030) (lf 126456052375686) (lf 126456052375686)) (node (lf 1695823) (lf 113262583201856) (lf 1695823) (lf 1695823)) (node (lf 16040943787) (lf 792714902036152340) (lf 16040943787) (lf 16040943787)) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p28635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x108283ac4a3073541ce37f901aa0e314dc2368562a0df04c40cc506d80aa05e2835c58d03c9417e37f905f1e15412626684490aad406629390188f1b1efc3e3885910221e344079049034941a680c8155102606943cbc7cb0f2d419e29384d1203205ec832c80b20c720f43bc50618db21b542bb505f9e3e406a7edcfdb03494176426884b0e39416e37f9014a0b31efc3e3885910221e3440781a509ea156280ac323202a40827ebcfd710ad415e3df8342a07340e43c650558e221c3c2bb502f804e052400780b68f2b1e548178346a0a7161c3135051813a066a827c811101d41360cc904b8f061dda792c18902aa3f3c0d240819e4a05ea03fc07f000a02027f4c5d11fd13e362d085871f19412624f8558a08f3b1c73182a51da141162da86faa0871a8c3588576a07b1b5c2a7869f0d521c2481e504182663fc62428ff0a07f1624362503d8e7e40ee31d863f0aed3fd62a38ff4a07321644034ff58ab2201c42c878d10ae3fd2808c54720213fde2998ff6a06f20443c481989ff7132c2428ffaa06b2ddc819c3452063203c817c8110f8d40b627385db0df540ae403902990b2215a813c5db0d1d409606d8196a04714fc310872ca043151c36883230e65407e09d8ffea03b201c5bb501b8a8e1b4419387329fef0c947fb501989a2156280bc733202b215c42c90138f7e0d12808c5251fa63ff4425849d109a20242ac500f8da20c8c7fe500d86f20ed2805cf370e354026426884aa00f20245bb50058fe2400e42687d0a0033cdc5bb47f3907a1fca7ffc52d090a13142498f4116ed3ff62a386ff1fa61ccc425884d10b53fee249817b1ff31fc442687769fef151c37f8fd3109621343c7885b1feb069425387329fe71fc4426878e9fe3124c7f7c7f3107a1e140cc4fed8b421cfa7f5c71b0ab23cde79b884a9fd31b5c2a785c90aee1c4431d873e9fcf121c3578f450aed3f96280871a9fc71a7c35485768f0721343c14fe18de23f7e407881110813f761908f111fb70d147ecc78d1faf21643df4fd582ca1b8c1714fd38dfe1c6a7e8c1891e223f3e0cc8fcd8f1a21643c04fcb8a760d8424c4fc9811a193a3d0c05d0f4221143aa4fc78b6216bc2604fc58bfe19227e1c6e30e813e2e2d88f8a9f8315d4092829e9f7f01040fd4fbd90823eee408877c9f73161c2f24fb781f202ba7dac5f904ab023412a4fb38e523ec62c7862c817316b43244097812e147205ac0b5000e02e27d7c4e709813da62d685ff1ed207fa7d6c5f904a13eae25f81849f53165435f4fa78b4e08cc7bc4f51895e12c47a84fa58b4219227d1c11f05723d927d0c09304a51e667bb87989f3f02dc7cec3e507e214727cdc72906393e6601381489f2f02341274f9586fa00427c9c4db09813e462c485e69f1f00bc24b814e9f1b19c42f34f8b809607f240ec83510393e262f986269f0f01140ff47498e92000a7c2c5930c4d3dce7b982809f070fbc1b94f81805a0aec0f54f7f82fa1d4e3a9877e9efb145c1fc4f7b809613027bcc04503f53dde42287a08f4b00c42cc81e88e971d2c3d24419808e10642d583829eeb17d42fb851c9ee71e8442287ac9ee305bc1734f6f84563dbc0f38f6b8ad615b47b54f6f800a001c0fd857104a50a5608c82948ee700c42cc836e8e9f00c42cc8370827b04f43a787728f5721143d54f6d8bf218a23d9c8470f653dae0fd8f698016094a1fec4b305cd0fde1fe850907ed180e018859903cd0266301809904a93d9e08f8f658d2e0a7a7b1c5970d2e0a7c7b0c00903d518be14d829d001215bc0f5462b8c5615b43174c95807607ba642c8590f1903562548791107a1ff2069c0d3001603525d1c697056e1b0a497cc8517463d8421e8427125d32166428f61123610ac48a4c85992a31f42168c84992b111421c8c789747112c21f84331929237e46f899700aa2e8a7b0c923124e10c44894f5f80723d762ce81ee9eb7091c11f858d0bc53d660498f578bf2095a328c5ad0be619427aac3491ea720ec41e87c29ea3152c2b0873f0a2e106a7a7c8310fa917b62ca83708bd717b42b585ea9e9b152c24384d9098134b610782031a593d2e2a58455077a1072798c54d1e613d2604680ae9e8f17fc32546e78c02094a34cc4c10a3a1a642bb87110dcd0ede0b381b7032200421d8c3b7095e0ec27a2c5fd0bf614727a1c4e903093d0640485c7909a1fc22e2c5c70aca171279fc1971e7b1fcc41e87849e77149c0cb85571e731e0c79bc84d10111f9e1dd83d88e77153c260873b0a391d463a887e69e6b13842a5845b1e5e14242b144a1894e12843994f338a9a0de41de845308393cc61bc84209e5f0de42a5845b08393cb62a584670a6e158a795c3bd07e53ca634e829e8c9f17fc12b464d8c9e15c43264f2782fa3c963c688590ee93c8e37183369e431ccc78fc7951022218278ec6e50aed1fae04b825488a30e341ae84510f9a211c3f5418f8b3617c431c416782ce063c0db4f1b8c8a034278cc5890bc53c5e17f83449e2b186c789c6230aed3c462a4818917b93c3e25d84b100ea0eca786c4d705f21bc25eec3211e152dde2a184c50a4215624d4c9a916ee2f741768b9a9353272c4d482eb132d2dde17e82f316ed3c2e0ae81a49e13150c22684d10ab93c1e291854308863c1626885549e07022c047851c9e0315b477fc02d03d5) (ReplayFast.packedGroup 6 0x1bfc38b513b8a4e15640c48807190a068a89ccfcd034544de2e388090ab10f5e1ab849107ae44d63ed87f4a03320242ab48338a520d5c80c84908ea3100c33487511065429e1bb90a6a2671bfc3995131a1861c6a897c84f0e3544b62ca836e8d8f0ef420d46c18d8e15bc360508b899614ac84a8ffb0b8e129c845512b89fe1012894c5571e824252893c5ad03fd416618f81b68ad314c4099907f06ae4162001c0030ad14496371874087130e243fd51238b160dba890c6550805447e7fc81789ee307cc7b8511da14a0eba88bd1170dd9446e3068668a1c320548705119806216640f5511789460e4a870c5b90ded41f6384873ea0df0eec20150678f06209a832c3bd083941667fc8490a09318cc201504186f20eb27f3c021004a12627afc04309813cee29a85629e4b05a40084d2d8d423f9a42cc54520c9213617e90e0908f13ac84848458a86419a41ec54320b120ee2a48f24906b14b4820478d8a861e321dbc551076d20c62a18f3a904f14cc83748238a864122410c5331fa5205e2a1907c9023083469647cb842a3d7a0d3c549034d15762a1855c880b1514202448f890a123a2adc5430ab51cce2a38732835715240d541a38a92068a0d4c54903511cd62a387348e63151c39847398a8e1ce2205c545081510262a284088807151420144078a8a101a3dbc7cb0f6d1ffe40887fe8edf20443b7478990221e223acc8350eb1200642388008e93211c3a447cd908e1f323cdc8470f351f6e41887da8edb20c43b644a9907a12a240ac83d10751ff642687fc8fb321343ec450390b2140a3dec7bd104d20163de88208fdb1ef43f647cf8f7a1f3a3b1c8050ec51d6e402875a90072114411475f908a1d7a2b4c8170ad1200640a85688a07200428147fd9006140a254c7fd09511ffe3ff84a88aab150c2aa511582ba06962a481a48aaf150c2ab47378a8e1cda786c6cd1e192f762a48bdc9fdb153c7f650e789d6439a5d1c59717453d8e15b8f62a2270adc31745638a96158a24cc487093110762a6841c883f153420f441b8a9a106a210c54d0841108e2a684228e8f153c3a3473f8a9e1cfa3a1c54f0e851d062a787408e8b153c3a250b78e1242da888c32b212d3cb62708f2c82cf15440b3510f8e2218fc82141b78aa206da886c37b098141960d184ff08093c16268854302fa4194782510b877a0fe27f6c6e11fd944263848fc2873316fc1cc51078a9a0de4260510582da0b8a881c2f702ae3fea822c6db208944060c4905ea1ff214c3eec8110fb943f63fb8852a0e3152c838500386ee1f9c1ca90030fb143ee0b28184a1231b5c37d86a31fd1406680283928efb150c80c439980b2135c1868399094e05f43be881110821bda379c4d721f2424437950f989ae14cc8544ff18122064a7dec5331fe115662a185588fab41340bb4399890e135c18685bf1f7a1bd4252883f108220c440887d50efa0e640bb8355024e12627dec4d7061a01642df817d1f7a1bd2425c6cb0dfe14cc425871aa1ef20e437650f588de0732879c54902aa06927ebc4470cd93c9e26a80591e4d0d0e7eb8342a1e31efc1a347d38e1a1c2c2bb461d907a1f4a30bc61d0c2d1de63bc883d0f860d123c5c7cb0f15185e30b8576a1df14e484350ed8d4e1adc81d485790b2151c42b8732a1d73f7c37a50e98f0a418c0bb4ff59fea127c24e8f20a1cf1b6c37d50e58d9a1bd27e1c551065e3f0a232c5510c86033439f84bb08c912462428490a1c7028c0cd50e1826243041a550df8a96158c86ec4790399436e0998ffaa1b3015c0794fd98a923f6286bc7830f8143562f99088a1a70ddc1cd50d18df616942604ff182763fc23a6c13b0331000e00188050e99433e293818920d3152483450cd82aa05ea865c12703313c2e2a483271e15432601681e6a18f1e0c3b450b98a6242e23fbc8110fed1dc63e587708fbf21643ef50c5803e02ba3b5d0c50cd905fe3b580f082ef05fc24f81768eff1dfc2a284070f961fa2862d0291051430e28084f3033143060bd90bfa0c61f0a85ec49f093a0b62249c485099204ec29684929f97121c7e550bb8f920d2a818c54320fa40c478b482f906220ba85cc0a3033d42de2a786d70e8141fe265907e901f203c40890b58f8e0d2a859c45d1e6142c609981989fb715247ed484b8de20b86170884aa15f14cc098906f209605ea790c5471e41428626b90a0a15b424437850178a8e405a855c6ff1fd542a62428133092505060a381410021429e2dc839aa14b12f425d82e2a1470ef428e502b8a86149437f902a8fe314ac3f850a182f63ef4378509f827642762968ff085c3213441c42df85be12fc170509b8f12204442947f18dfe1b2c24284c90fe14266296813302aa3fea790cf210349425e37190838a9e420a84ac4850925424e29984d720813f660d28fd90691216e20980d28fe3124c3f887f7109a204441c885b10a61bb439886550e2d42462e38838a11f1b2c7fe4feb8a86133c2928feaa11b12141ab848e8f7321643dc508b90721bc23fdc8590ff612a2844c6dd0dc215da80dc5012035421e2a5847309c2158a3e4c7cb0f91421642f87e590621f92841c7090e81420602a817ca0ff04cc0bd505f8a920c9c82f507d899e149c2ac502b8e6640ac2ac507b89a641e62dc86f48aab13342238554a0ef169c2f3446588ca)) (q (ReplayFast.packedGroup 6 0x4b062ff8250a57f1ad484452bd842a38aa875c4cf0b7643ac2ac4e35a16e2c926bace351aea098412f8da49aeb39341318d749c6b3a1c71a826b1b154aee7819297015d4ade95b92b985f20bbc4b752b792e20c1457752b58b260792959c531015206727c3c5ad1f0d067e05088fa832b065427a819ea563133c2ac52af880e13c42ab52ad80564aae04480b0a55300b40188498a54f15b432552a583fe1b842d687469e43057436684cf064e3c84914d2290ab14a8e23486210d1d3f2e40a8f0c8d3b136c7e581270d394a86417866a880b1e4c3f287910a9203041bb84a909ee101294fc4d702f5428627e84028d3b1b34850469b853a1a7434d8740a4330c9c90c8f0aa3b31f4c8ec529d814610fc076529b89b63f2a94cc4db07694a5e013802b09314a563e9872ca527161c1215291a1121d12782c4491e094a3e2688558a0330d5c29087e70fb24062946c51707e5486e90d9114a5173c347ef877c80e701cc1d752898aea1b0a89bc521226d1e7e3cf835c85c31bc417087209e2717cc7895287898a14b42219128a50b1d6c40f528382ae2112940c4c9213d481e28b8742a243420c38486dd240e1cb2824c43d07760ddc82443d7887a0eec89083d6a4ff0cb43a046f38d9a1bca93ec4630c95436e296815721b549ee0c490f2a4f3135c02a9148a4ef0ddc06a522f826a48ba8f4c52906ae47a293ac0d708c6033a939c7110e8d49c61279268a4df185438e4bf98d9a1b2c5fc5269a4d249c49378e7ca4e309641328d8ea4df097c6cc52699c8649a471c526d84b2099c74a526b84c23ab2934c25b1af105c608d8170a4cf00b4932c59703d50dce5828327142102060aa808121e500be01783729e0b015478245a589e615621d5c3ab074213022d1c5a50b461302931c5212129275e26284cb098e275a930c5970d8544d629483dd226a425292fc59303d50cee2a8854f067549760ab817aa4b70d5c2485259a1fa3f4a92bc00704a548be295922ea4ab0d5c8f35209811a4822790c4f509e63c82850c1572141494e226855aa38f149c8e3525185da42ba927c1311089493619390cea45704c4915516ba1de14e4236862122d6408a795c6211e55492e3c1819aa4931b6c816524790ae201a7a0cf41092505463c19006829b0544004814c855b42543fc87b7055948be0ab922ea21f1b5c3a0910f0e8949162968b7710121e0c8e3524388e2045a920c00700f140960aa8189099604cc296911f212a1fbc3fc8c850f1640940d1523f82760bbc856523d826614b4193883aa42f14e42719216a477402438d523982620c14422523782620bb44225235805202ba919c28306a548c62fc8f84a2ef45dc204522f85da3fea916c5090ac548ae176817aa453406c403522788ae107a912c02506e5488e2cb86bca4430a141a9521f8a42155a90ec6430835486e81c8b76a4333c7c39b52178e121b5c85b873f069a1bec39686a90d3e168490152158b424152909c7410e8a1bec388870f242316842c48576a41f164c906c02903d5482e36586f0a41315b412952078b1e1b0a902c58f240717cc2bb52018dc6191c8fb51ff8dfe1b2c38b86ed0caa1cc28fec7110c95468606091a1080d47ee2f086faa3f303040d151f7865641543a051f584323aa23cfc7cf0f3d47ce32386450aed47c62c8836e8fd31cfc3a08631063e1fa42044f0b83123c2a8f7c189034947b61c184c0a3d704ec70e51e9891e44d41ef51e78a521f9c89a848e8fd31fa43cb81a6a3cb1e0464287df234f469c0d151e38b123c648f0c5730d7d477e2ca836aa3bb3ce42ac51dba09e15628ecc6950d7d475e3b88854a3ab022405751d385de1bc28e8c5a51e31473e1bc841aa39b2024898c783201244c288bc53b09320d5488b51cb89fa0f728e4c8150c3a445a8e3c18903314716321873e86db00ac1b651c3805617b28e0c37720dd46fe27591bd8bba1bea89bd137212946ee1b8859107f13cae22b8f2aa3731b5c37d51b7a072155a8dac70923671b5c39f51b1830e06da8d7c4af097a06122ecc5d90aed46b62758184a35716641b951a98fca20328d3c4a508094696214906ea34718cc2048407094a468627f81a2a33f0de423f519d8be618a28cdc0410481466625d8422a0ff055c17c907e8eff0554060877f02f5465e2d0864aa15b42b484a519580560dba3ffc54702ae1b443ff88610e61464e20190850e6146468318858a31f1d4c42a518d86ee03048c68858a23f447c84a518d8c3a0e6a8c5c52b026a42528c4c16d0dc60cbc171518786aa049c24c518583ea1b942d951838dc60cbc3a35181817606da8bfc3dd22fb1f6c3c3516f8dfe1b2c8b7517b80f245e60068148a2ef1f943c95175860a05ec8b9c4a70de145c68b683b2a2df18cc398516d89761bea8b5c51707f245a61f9802b06e1459e27f83d8a2cb009c0574ff99ff205da8b1c4fd0e6145862808732a0373214814901b1e153cee26c8f3aa2bf15dc1e1863d0835457626b83051095456e37f91598d961cc28abc00f029145562c48f1922a715cc35e5151873a4016802848ea29f024c32748598f221f8c42c514d8d961cca872c2f921c9452e1e083f4a293055c17c817ca28f0ddc20245c18b82200440d51458b1e189a8a1c3bf0a393c960b78f24a283138c2b14f3f8a6604cc79f90f8a27f05540c481a2a27b) (ReplayFast.packedGroup 6 0x1b7482a903b0e853e4e2438f92a63b10bc1bb8402a6370b0c34b86bca63301bc2f34d3d8dae3af269bd0fd0e31349e11b81e69023349c69e88111c62086469b5317894e069298ac2850bba091a989c4c7213d4c2e371930aa623365c6d6825d1b1934f66938d3d1c8a081c735530f8a424b248d4530184724c02986c4dd09314c2e0b284c0a61302a40ca530782da0b9a982c13b0a5a3f4294fc26104d63a2412a8da8878b0c2c94f40cb81960f1420e45f5a03218942fa873e90671e0c80490c30e3d0f5e1bb853109aa0d5c099849110661fbc3ef83d6a083117482041718a6a126208dc171023600140a445d98b9e176241ac4cb10694c0e2d085fb0aed484e27186d724251c8613c93028e331c642798720a607183c33540b3800a002c0594f83805616447c140d78a9a1544002800701ad4b8e1278251000e4c0a683c33d0a9e154419b92e31a0d4b2e01492caa60715b40f353018b1a4bfe01481e6a5fb03fc06952fb8b4e07e297cc58d04764bde01181e68f3b1e743ad805aa5eb15c431452f38ebe031a978c5ad03f94bbe1dd86ff10bd4bb62d381fca5d718cc5a952e98b5a07e2973c0c1169d4b965098b2d018222ea583c325064e2c1a971c54f0aa22ca41928a10831f10040c752e18b4e15da96fc04103ed4b7602092db8b4e07ea552c63315494b6678f87388f331e6492352d7864a0c8c51d52d5864e2932969c33705c54b1601c923ea57f08c402085ad03f507c601c81f0a57b1974955c59b0b85491e01d923f8b3e07ba90fc54d0a9e19c43264f5d80763d728f4c1890a4e065a8d4c4c5243d448637f92470ab542de40287a89d7f16b47bc4ebd89d61bea729c05d1c971f3c3ae4e1382620c044224ded9bda384c72982a91d7938fe00f80f52555382e15582a71c7d37b66f68e0b0556392a6f6c2a5054e37b2726cebf05560a9c7264ebf9cae0aa475f50198be61892320c64106fe106a1d4c3a90b1600941b84f1b898e47a2789c4cd0ab93c3e02292a490c3134c2dc91c890bf10d4319885f0e62127425185572352100a42fc85f10c21f9482784030936155a770cd991c8609ac7564ea38bf239d62c98628816f00a405b4d75820a044c1fa4d29899e34a42ae4d31905e2032694d2a11019349e694821b041e089c6934d299a5208841048d3085a70b4c7574d29a57a34a2169ce6304ca36f2017c2d3005e0d4a619c8c701462d12610c41d0c9500be619858f005d1a6e91f8e62805f15b401782d30e121d0c888872d0a121adc2cb8c2125821a6c6ba4c21a1061b8425d87090e863a8c1448c210c9530ce01782d321061b743848743216e422481d85f30bfe1cb429e8c331cea0a34762c10b1d1f3a3c7628d8f04c235e2762c26322413a3e6dc8e6104be3a5273acba31d8d30ce84186dd216e0b4c3848743211217cc396853d0d8614fc29c850d207647cc01784bb097e12c4888828308fe39d48898237047230ca73ac0b50bfe17cc73a8d75016a11fc2ff85f305720a840078f1b036e073c0c28075125e36d474982631dd139d600682a11ae930ce1da892f1d89308607c810f08392b06003800f029500be16987090e8600bc2f98ac106a619d484186e10dba3c4c35b8628805f0b4c384872d0a7e444485b90830e862b0435c8e8f0a721adc6108bcb05a61c24396853f222242dc841874315821ae4747853905261adc61080b50a1a1b7425f8d831f0e3b840db92c506a6073c1158233058600bc78791f3090224bc6da4c218dc21b7425d84b124663b84738903b0bca30cc3088abb184216ec73a4c33983e30cc6208c39099202a48f98c29085240648f38c1506aa0ecc08983ac9dc31b840fc4e8fa2224afc168c2d1160906b63388fb8812306b404880ce9b633b8474782631b614b460c18076a597164c0f35129898a44a2962c2d324414afe1698ee2a5731dc440950d5814603ca560cac121a94ade91f8e50a49711542b1523f9b7a097c74b4e358b2e07925e5c0a9014223da560cac11d4614fc16991111da23b8c6de82c724952b0629c853d0a3e38d416990830dc21b2485b911106a60a0c1448af1256e3bb491f8bcb158230cc17781d9055d48fe2dd8abf15662af4267923ea56f16242f2526191a209c4557524b81520284475512184d638e286ac2d321061c243a190b722421cb435a90d49d470b4c84184b709621c2485b854f016a14fc95d91209c6f492c3c74df5814223fa169ce3525960d441899083096e12fc25887090e86153c16981c524c237d47548ea32582363412c825d1aee38dc6d64ea384b609941348ea31c6e3962930c0b50a7e3c0c057801f004e06126fac2ef15e10b4e1899111256e0b4c88883130d36420c3848743216e37d45784ea3a5823a2a6facdf504b2097412d8ea30e52395a751ce371b5a3a0e01492649c6f17cc2c990889beb1b749608e831bea4b1495f8e370be6099c7454df5829a37d415492611c6d0b4e965835122220c4c84192b90d361c243a18e9b1d460b4c96892c11cf54b46578897309ae04c40bd8dff0eee05343c192c5032a097c72052cf9e06459274fce9f1d520a9c1528e0724ce3922966c78303294b2e8888b04a5933ce40cd47b78266381a157c49302761fe43db82ae9ccb39246bf82691cc94b1e04c85ff0fd71fac28e52c58a7a12c495481eb0ada4afa961c31315e1))) (q (q (ReplayFast.packedGroup 6 0x3ccc2f154518f9a206aa27c0c12341513618690eaa343468425284088cdf183c13c866e88a70ef422991cea8970c148665447886e148c2ab8807190a1f7ca2354498dc60cac3a254478776511606091a6a55f1e4c64287e5100e4aba90ec3bd08ae48728eec52723ba47a27a0c31528813c7e7a08b7683573c7c0d554438b6a19a2a20c709204543b638490ed0e7d13e638486b5263d10f621e90490c660eec1bb87e3232613e4254531fa63e1d02a1fd017285750ac1a2543d9fda3c62a1dc1a5094e1bb2a1cc277068d50d66428447286950de3c683468abb111c2ae5435900e3c4a3dec7bd0f513f5e2dc8fd6a86744b424c5431a3b61f1aa17d329178150b62748143006550ae3e08783218550a67888b04a84f0c845825341864a4d02a12c325183502060c481310101508e10692c4a84306240d341f385fe25ba026c1f30099507e4048783238d507682f8bd4a8370ddc2138394a833049c8e35417804e052aa0ad09b0e39504e2b88626a823210482793ea9cf7181c988826304d239eaa07c46b06c20fd2834c52520d150361a390d70335502e0c4909c926724cc48f8357125546ee8dd83f4a7474e8c465540989e2066aa03c3211fb305747ec540584fa2aaaa01c5310152066aa00cb530182232a9d8c47107ed0a569d88344827b0a5408c813ca7ff0c7c1598fd4a7fb4ca45e147b58f920d1a09ec13d0f694fee13a8346a7f342fc1a553f78142066a9fac27706954fce30787188feb0d5c3fa91c086cb4a5c058403386ca3f9c94b92a900651e563ca81a4a7e33d4432184610a12142c20d84bb0e7d4fbe3068533014611140cd93ed8f0e1e2c3ed88552395470621391c0a2fb0eec8be83d8a7d7133c9f153798a564de2033c36109b63e5403383ae9eab3d543774c7da7d631f42df8adaa7d716ec2dc8ad0a7d309fc0609322a7cf0c2c4b753e581be22d29ccd3991ea60d129f1c5250ab14f8628e8f45078d4f7e9ef84390896274a9efc873086221da99ec9d913d210cc43d44f585fe0d143e1881522e64cf427a8fdaa2e7127c8b953b1a7623f6a9d6c6f704fe4eb29eec30b21993ea67d48498a7b7426c0cd53d9905e21428f2c0c1077647940cd53d784fe22da9ead1e127a74dc432553b18f86127c9d846f78b72134c37b53d184fa0d2a9e7c82f0f0d4f1e26493c6a2ff028c8bf90e2a79b04cc4b753cb864a2c0a9e3c189213d261e17a82ff0616261a3fac7f5278d4f2646982ef11cd4f1e2648529091d2d365ae864316994f16303868aa21b1b948864f938a9e05943718f93073e3d0a9e1c70927830cc43a042e18d9a0b829dfc16500ea3d0a937c52f24dd4ef635b86a70aed4eee060897aa773118479d53b789c2116c2b153b59eaa1bc29d9c27f06954ec640a9172a75f16e487253ad8f860d2a9d5c4e106f2116c1d753a98c0e1c625b8c30505f22dc29d3c4d9252e4e029d2c5910b0e0eb29d1c27f16cd4e861928b289ea3190c2308f510ac54e7e81d873ea73b1b8c39f539b84b2398a9ccc6cd05ea1bc29cbc5870bc54e561dd80628f431f2c01c87a0a72709dc5ae47b38b1e4c6a14bc7a30f660a5a3fac7e50fe94e461928c3ea71f01640be51e18ad647829c6c5a30bc542b626490ac92cf08dc9b4487992ce015c43c538ba0521cda8d5c03123554e2618282f916f14e1e2c78f6ca70b00b492f4e578112033a08fc11f053d36b67538e5704ca36b29c1c1f703f201247e35381a25a05c29bfc1fb00920b8a1b7c3a71fce0dba9bec61107bf09e40528d9e87b70f6c27883dea6f7092411f85a71e31448e1d29122a6f3132484a46f7902a1bda9bbc2f91db54dd625884b305c54dce34a8712a6e315b42ba86bea6df0c9c472536d8b7226ba892c32b22494dae2b685750d794da62cb92fea6cf0b7c1738169053d4d16120934504914d960aa91f8a6c71bfc62253618dc61d12256c4ad0a394d7e34b9346a6bb165c0f4535b8b1e1af29acc7090e5941ce424902920e5466e8cd8248a6af0cac1a943fd89620ff28cdd19b00f14d56112822901e14d4e0608c2ea6a3185405283dca69f10a4631534d899e1564405881520c645d28cfc3b3233e0ec29a5c0c10fd1032e1bc80caa3a71b348e95349808201ea9a3c5970d7d49ce20f842306f2120a312c58f203249cc3125345808207fa944c56d25114d0e2dc85bb11454d061908bd0a67f4b5c52f533d868a3f6c3e0933b8a0248ea99cc005000e033a999c4e108b64032809c325202632148149332a66f09d41a551cb8e3a13cc8e550138616404a99ac60d0e314cce192914d0a0243ca37ac4d706161bd22e5c5cb0baa4152802c2530ada07aa1c9cd6d1abe099c6b2437d896e122414f82e4809b0df40264063890a14a43fe4061a00a0e4a000c0610002018a377c6ef093a1bda998c2c30d2e0a82997c32111c9496e294925aa1c714c4871522b82ae48aa83cc4cd20f14b5619192d4a5a3008496851298a4244a2935c25924d5439626b90e4a293135c8a44ff783123fda996c6ff204106b62d081aca49714dc92540b7811a02da995c093049d462e265918a8fe3151c3f8417189b205c2933c2c124cd106629c914088233d3479d8411083216ac239864aa6530bd47ee53278c66428439a524582764912992c6ff064a3fd2991c795034d4c862aa8447101a20bc337531f8dc2) (ReplayFast.packedGroup 6 0x479609d9262901f205c184880e8edf4ae42ad40f1a8ae03c2216c189014610b48f2451980de06121e3c0e506950d8e2fe83c682831dbc3e340ab884a44a2033c0ad0a321434235929b281e3b0408e840b0156019c0a040ad8a3214342358363015a0fd21dac4e7076953ce209864ca9e3165c86454658afa5192a77d0e70b1251ea7fcc307026601647fc47eb813217e43f554eda0661df2a75c0db02f1501e0c49406a9d30bd480a54e794560d5c51854e589120a7a04ac09501a14c2ea138a109ebf153c985416382c63d7a719c2631c65504e2b5941287474dac8a240438746010c1c154e382ca0584198526d87da18aa935c3191da1447e099852d223d13be0ab922b02621dd43bb87fb0f0613ec27781989f5f1804960873e9c87179c2f286db1f5d38e671c926d24d639f271cce431cc2097471c54e1814238daa6fc2f71da153767688e63040a39caa6dc67922c1536605a853f1e0538be10e82111c5d535e1f680b4a9ab08e48355151887e0d5c8a8463d8c7a473aa69c5891d794bf61758fdc8e9b14b43a6506f836a4bf2398c7df205241bc2518730a9a31b6c171502b89a240aaa67c16505c5516e299945aa99b18546dc414f829e0612a65c2eb06895326a188346a3b712748ed54c58dfe5312a30c45528c150fe3688323287d531e02581faa2c33fa438791b28b4b1efc2d2878d205212748b0417b82ae0be40bd54c585e64052a61ceef2983398ca36c2611d2d45ae23686210a721cb48b5851728d943c6192873521e13f661758fd8a97f12e42558184a867187c2bb49d59fce50ca48bc5351fce4e02454c6d70e8921e62d38f788b17162c454805900a6245a2c5c87913a90dc62c58370a97b0f3c1c6835ca9770fbc7b64f8b821e02d20fecf8b03fa012426047998f320772a5cc00b000e01ea03bc00b000e01da2bfc57f03b950b610281dc9c7f4ab471f83aea4bb05b4203914b8a3606da41dc32510754206179925c9f2b11d4270856280d31354840401189d23e540088069075d4126196802e8fc3183429986ff209241743f04ff99ff2496a760c07109d214ec1b0929b08d650b41d7813f1f2a02ac8a54e0d9c1a0aac1548ec09c1b38541528e0ca96752cc8cfd19f090552de7318e1d05523b1aa5acd4d071e3b9aa59c4e709c6120a211c3c3084552c6006800f01a152be7c385ad01a619343258fc30ada415277ec65d0cc63bf2a56c11d0325326e2988533193544e60c4913923d152ae280871ca953110c052908525734ae407754a78afa0e3c0008e4b06b93f7e26785b90aaa3f7c37641e98b1a07a2a52c6970539528e01b801301b60172a50c57b0b3a0e4433085c2a54b15f43e58f0f86ba1f343d14ee1892604ec6bcc7f90f160652252cee11af10e6e24f84a5073505ae9528f0f02d606da019c4db0065527e3c588551fa5527642a871a907b1bfc19281890f2a0d1c253883ca9371f7c81481a8a933135c18586f0a92f106c20f8381019d01f6362930d0d7d0106020822d00f939567208e55041e38b2770d4971dc209946dc549784d6099c6cc4d799cc235e477054959f8e47b2a49c33d130e26a216cc6d105b118063008250a88b04c441d51638fbe3214a2250858a46110c2ad440b823a0522204c48709121b12203c6e30e8d06a620484070946458a0d3c1a9034e129425384ff0a02102c8428738a923002400382530aea0a7aa32c38f06b9314e06c946518a6112c635548f86420574a46c1890f29522e36b91bea91309fc4079252a90f055491c544f8a4e15629bfc2df0ae61b7c9bf45d7826620ea250c32509410ea61d483fa8b9b175c2e69054894340a464284a0a55f1f7c642944e89371e4c95787e509361022a42c5250ab546860608c850fbe44ac18f87450c6246829a0d341267d498e2629262a8bb1314a2e525b898e496a88bc4d3222d4aee24392baa2eb135c8ba48338a6620ca992c52526493a7e1518e9e8d3b0be434e440588661012928c15724a1472626991c8a2a3131c8a84569899615a28fbc6e323ed447e265911ea007109c8014451803211421ebc42b07ad520ea3c81a2a33346643a254818d1a0f9c343547f877e1812a3ec2b728f71a5c362516d895e45b2a3cc0c116a11ed63da88128bdb08cc1484025804a17b2250c1a7035214042504f1388923c4a1bdc5cd06f60eb2a3bc13522514c5e30f868e90af48ec3e0483d90ae1efa39acc8520521cd439b8501262d169619287bf0f8e20f4814904f0b4a1282a3ac6ff05d640526bcc2691af151ce06e855a95a7176412448a9915201545695471892e51c26ebc58f0d8935766ae80e51bad2b56457805515a916de2db8002a64f1cdc251932686ff0dfc20e546f80a651baa38d14507f551be17b817ca8db16541f9512b8fbe321406081a9034e12948954b71866213e231bcb7113160bbc4cf40c3818618dc00140cb88be032aa25c4cf289551ae30a83dca8d309fc5915223a77e2c622ccc6030b324efc1b842c3a4460b0a9c5d38b100d5196a328905089a3152a33c3bf0b56192a969c16525a5519622484471215518e2928fd2a8c30ef420f545f9e6e1c72a2ec521091d516e307871ca8b3183c7775457809e0612913c3bd244d428e2a690a2a8ab10dc06091a78fbe321428084fd234d0d9e1b38498a34703048d150e1899e1574870880aa8a7)) (q (ReplayFast.packedGroup 6 0x3f948714e2b83124fda1b3d04f24a5089600f91d48213007c0468109015d086e0158f8307de4a648f84125856604947b2420b9f823d12104c53b06cd080e10482031caa082c1098e448413082410d8217043e39aa104ce2d1c560894718420384060824752559b8a7e0c6a7d9c5f91f6554662b695189af7545c6cd8d7b04ce3712accc191049d565e03791ac832f12ec1da409f8a5a027c09c8196901f09bc40755958a4e4482a38c53b28e1217687584e5039903be05080ee8fc71f8c42e90a0ab271b340ab87faab230b0424c5137826644da854c4cb0a5a1e3c2e390a8ab1f14ac80752d9864e1b4496c8f0aa7f30bcc9fc9080a5df01c47a145c18afa1702291c52325dd40e681c9484ab1b0c7c8f750d38b7a434a966c80902664b32986c53b261955460999080a0cf419c404449b8a4e062421b80c109364abcaa850b18a4e42c2ac5c5bb1dd921161868844ab1318c4a245587a1ae4ecaac2cf2d1691560e1858ed09db316e476c55819d2e3abc12e8eeeaaff499c0b8557d8aa6074292ec32f24b943de38d900921ed55ee1978fc302da452a964c0a1259146de8db91eea7831b5c9e055798a72138c86f557789c641c29e8c30727a155d60c49573a09a4332ab8c4c71f7955be289850f0981141628285070b4555b695c8556a303066c07681872301542e94b91d4a8fb135c182953a83d34aa40f453518a6e158a8c6c15523194c9e08680b4a50f02a4050892ca39b029429791a9261e202427f87d926a143ae29c8562908b149c87584a7108944863be8131239940ae2cb947c9e3b1a5ca528f1d26cd4016158900481570ca4196831f037e02ac0e181bb164240ac5828973164e4a2c99391038d5a2c92815c52511722c145948b23089a1b448904aa1a1c62d12055c1c30155256e815895b00aa2a82815c05300ae25da055cb21069e0d340dd81bf06520cb405545c9a09e5212055c31f11722c1459489730da240ac593928b164a1aac58f81330b924a1c54e8b1b0bba1884055868e8b931aac58f8527250e2c6c811870d1fc6440c36c85c91d7a25ca993c77d1016418caa68af0a46f06f459051c182ae48da3f2c7e52381415e13f8323264e415aa1ec28f1b414566384943c908704c442150a186ee10c431990a122b120fe02a85b9089641ec41f88411e9e3eeca854ea5840a3a92ab5c6db2ad146f636d91bca03b001c0f5438982ae1b34872838922913ce679c90848e6b1cd480e540785ea501aab4c4e32379069e21c81a6a64f40a43ef863308724c9a0d4c1891fb5069e1928633035203040d3508b8616422a3f8c1330fe145de1bb8633018245dc8fc5567880a12a427d91f8aacb0bf409a90cca44b138c84384730bb640b429a84bb244941b626a906ca3230cbc9b04069818210cc1bb8155232201a2ab1c4b10e7d55869549264aabf102c00394aca31b135402a918c9c6f14b48584bdd8a62028c0c48e3717b955760da80d2a44b0eb41da85952449457e25d86d522bd52567bd949480c3131c1ab842706ee0182aadc2f321b555660c48834834b06248e38fcd03493ce679c90e2aaaf0624aa7cf0b2a9e1e3a795c53f1e554f1638f86312789555636c85c90df5481636c86d50d1e48143465553a09605e28bdc02122f5519600c9464a62f01bc0e951f786564d8431f91f69cdf174c98b4e6789ba1bea2e6c6d709ce173437d421b9cde086c7334d339c5e34caaa8c1a3100e127c2ab52158dae22a490a8740a2c31b5c8b08ebcaa9f1e0c871434186ae400a0a0d0d502820d02aa6c4d12455552e268946f82ae51baaa4c5332889551e0fc92e90dc241f28e7c45d239d55162c486bd0ae617a2aa1c0570a524542aa0c0530fa942be0c490aeaa7f11b479d45d78a5a175aa9ec5310859447e02a911eaa7706240aa90aea74b4e9434750dda1ba3ceaa9cc4d3080954de2398f3aaa6b1a8481d4f519ea2190ca99c50b236554c61bb84eeaa5f161c3388626aa5b17cc33a9144aa5717cc33a8628a92f525c069512387d2448a02fc0312a1d00560ba801500bd54a608783e9016942de2ce90b6aa4f3ddc3e550b78b8642dc64a5479a8f22882a92c2bd1c69548e2cb8d26aa4301e4a8fc00b015d547611990769f6f02247db4d278046349aa8dc3d101ce244aa8cc5750d89545e05480a110e9545639493710c59544e05080a9125154462ba862caa1f0af4932540981820624050827501de1d9c3b491630f065022a86c0a11b5d542e1cd8068a11704cc845550985fa493aa1bc1890a4e50da39ac3250e6906a63cb88630f261f9406086330351541e270845b245a473a8b8c4e722e147ee27386db23f5541602280d0a9f353e492d55039f22439aa80c6d70e1246d434f86fb0e5a17cc2ec54ff83121e541a384a70f7e1f04814878321861ccaa7ec527014209d43b7449182661242a7dc325219d4e2e9c5877ca9f31fbc3ef91c0a1ff43fc38e534d8f16215438c526fa806140493752078a6604c49a6512f8a5a42a285fc7f30a0244ba421c34b217e05da1e3c8391082210c3c18fbb0f9204c417e8195078e05da874d0e90329466690391988067051c01954f78a5a04cc0cb54f58bc20ed2a2bc433228d4c960c49324a81f426c41053db990a47ba899c189064a066c3c08c85205247bc2539132a4c74f6c7e9525589a6495286cc27121b1) (ReplayFast.packedGroup 6 0x68c05d81cb11fe03048368c2b1e5e305aa58c5332962441489089baa9631c3c38486fd0a1606eca58957cab3b296c9228c34aafb14cca97c6fd0e3552c642987891fd6296c92291c7186a049cad254119fd234f28e9c4cf2822474a9b0c1e929b949f636b870f0e12153c14e94ef15a653928f0c32b242546163318ea8a20b1bf47f54fa1a892190c794c32b0dc6146c0df816d220a06dca588f289ec312cc70b4f1d8b1e16243434d698e1e22a469e8fc126052b4e28d850b09ba1bec2d08d2c930f12ec3a24689801201ea0c0c4ff033105a64c38ed081fb03f45784123916a09fc57f40fd8e120cf418b80fd0d12060436b870f0e22144c2a78169053a3ca40918ee3065e0744abe8d6909c6168c2bb4169867a1a2436b8f1d02d235a4197910482d33c74384833d062e03f434481810dae1c3c38885130a16153c569814d09ba15dc37d8e670b4653c40b4816d029207440e68007004e158c12b811524d13c76384833d062e03f434481811d87046c5694e5b8dae138c70bc5890df535a636b85892af92b4e7638ed10f4b0a9c70e411b8dae1c3c38885130a9e053426e86af0aee1bec2d192150366046a0c0c6d70a26153c2758ad30f4a060475e85a30b1241523d2c70f0e7a539414e86d70e221c242858ebd0b1201f43d294b695a72b4c70b870f0e22144c2a784eb1d9a0aac1538e5b1d86165c14e8f1d02ca3f1c2bb4ad38e1e047c7618ecd054a499c72d4689964a1c2419e83172b390ba638d8853109e3eec40a917481fb56a4ad186e3063e0cf438787110a3635a47d0816d036e0ba4171921303aa03fc07e8f6315a50ba618f95a30dc63e840b6870f2b4e0ba418f95a31f4205b428d81b71ad256a419e870f0e12142c7b08fa9095e13640ea810101fe172c8f091850d12163c82a51e18e1e40ec2c7868e9ec31c2436042e9ab463e840b6831f0a3606dc6b495a90dc60cf4388936123c2075407f80fd019a192c2b581f50b420ba41218f611e514786ad495a3063e1c24387850b23c21b048fec4d91f5147869b0816d0a3606dc3718711082205327d0c31f2b4635a419e95a903a207347d0870923c2136436051e1867a56a40e681d10a160c7cad18d691f421c242b190df08c6478418f91fd26c13e8638887090a1655ac27193610ac6399c93e4d699ad206847d0529f85fa383a6b4d5ab1ad23e8619e95a903a20c7c384870f0e22484c19e8317253e0bec17f82fd12d5380618b8e1c9ad3568c18f851b02da06dc6b481c10dc6142ca978f29296256b4271956f26c2103c2b14d69863e146cad1816d036e56a4384833d062e1c3c38881d51f4203fc07b952f023e37dc700825b1ad154be371952eab5756a409895ab128156b6371870f0e124d9c8f08f78ab570c7c28d95a302da06dc371870f2a364d9aad4d5a30dc60c7c384870f0a1656a4ad595a50d8156ae387831f2b461b8c0b287090e22144c2a784eb26ce3f547e385770d5e53baad4c1652b4f047c17155a589be3ea294fc6bf268e163c728929f1d9d1e962ec87a4ab472c141758709067a0c5c768485790ae4eca91dc5330dfa48eaad0cf950399567e3d2859700f92fbea9e8beeab3b0bfc768557d8df63af427181d0aa5f0ba4a8dcebf26c14a4e2c992929d430bec13d8ea0aa0b1c2459354e58e1e1c44289854f02ca13ac87385cd22c217642d19502a9a7122ca72516988aa0ef48b4910aa3b70d1480b91db0f8d47ae0a691eaa97b1ca48a2542da85a099466e54a784d23402a48c1e7000e3d5aa16c2bd1a054f7e1078f5ca62316b40fd800b0c9d48462449210a4070f548db45c3a8a2170a846c5a1211947c61c791f0a11b12242c392029f0319d42f9864a9d5b00dc06f805c9d4f1ca48464e8b8912122c159829e99a7334c0ba8cc0895b12ac256479d840e005c15581750f3a50b23dec59f248e1ef431c4e7d84ba363c7c08d629cf73ab46cc82631cf938ee73d931104b63a2a6c8ce7b1d4d35f66be826504d2096c71d4d7d9ae235f412c8d909ae309741338d70a1fb403487e8820a11b163c204500d898e4232274c4e900ea403263dcc7b088a110448c4c7b9226113463d433986721bea77bc38d2a3510562a684b5082a14721e8d3df1dee0f446e753df879e0f546e440cf8126033a837c34f20de03fc0da93df03a64fc419b546b86624e7419b5415801a003c06753df869e4e9e07f828e9e473c8c198533d8a6e14e480c43398db61b5c19c52a58026039c02e5299826620ea077c27901dd2ed65da81d915d1480604480fb082654122d2c3250b4947c600c92a4a36f0064a535137898a44da0bdc4d702f5468e299913ca2ff0684abe40618a520182248c4cb0921245e26c8916a25f1b8c7d750058b0252f27e0c6d729a50df6245837c86bf16141af46358c6a401264dc5f32a5d18f6265912e87870f0c31e40418046010231ac2b1292105be2938c9a809b05bc02640c38c6a030a21ec54708793e4e21c91a29e8344447a04f83a40251222ccc0310b313dee297946a9e8b4f7c99e455d828a3e4a1bec4b906f901ae266855c809b01ac0264ea58a6a4e9a1afc01d06bd0cee19d81ff00923dea735c6d90b4e3af2733c56b0ae61b642e78e670d89395629391b69c8b14c472284ff09fa50548714e458a62028c1ee917f0fb61404428871c9c6314bc716c7832012)))) (q (q (q (ReplayFast.packedGroup 6 0x1ede52f8903188a0624050844d10611c9e1a8831302e604c43db430386a21c9a139c351062609cc557830312be04c4395830515861aac3dbc14d0e4f381c6f7872904ce389a181c1c90376071455f8a03113e149c0c480a103361e0c40492b115861aac9228abc84e70c4c1398303039206ec0e28b871452234429381890142066c3c1880925622e2c3558b7717090c0e1398303062626241a8872b061a2e2c355814d0f6e2e12181c31304e649840e281cb037e26245c38a29031234545c286ab27b62e2a139c351062609cc39381d91c820c0418189bb0d5605349fd89b48e4f09cc1898d770e4e076439583010606088c4dd86ab029a26d409d8d23020a357a393c265013a0d443f5929d19ba337c3934d7784e609c443783010e5509ce0e481bb038a35dc1398271111623ec0c4852703361e143c187f310124ac447f86ab23ca230a139cd77038a2f2c04e827104e623f4310929c9aef0d440ec8e489a2b13440aa813321621e14831817904464332686cd0d1aee086468a4d0d842e088c6864de99f8e168c10142a99bd237f46ff82a91d3537f615582a51bf937a67208e0b1bd150460078009015d4fee09d8de8a7b70c3439553619d02097c6d04e8d9d7209ac6d04e3da576136426f81ce99ef02846d047eb9afe392412d8e3c8e570d4467b8e591d5233e412c93611d1a1c9e39587270fd500860c1802102910496a69812487270e4c9e0ce6505564d846cb5383816a36ba9b0cedb04ce396204bc097049d37e69338df8a5eb3a7c746825904ba096c72c8edb241e36ba970c22f20d50496092851c86e300ac1b850079c0e3a7c1558f631c91124e77084930b8e401c47d4ee181423b8295cc26d01d6037c6ae529d84da399413382651b9d454e2b591528243003409091eca5230d4475c527d809e435291dd56327053c2622692b91e1148be7e38fbea3c316241d9518b8dc6462a8e7c6d7231703f43a051798d9a1bd28b3c0fd1fd91ce607e93c08357106c20e8631017606ac39c5157888a18341ee4197a05a176c0cb5131837e22e286cc0a121b1446e220911aa253057472a50598a4e4fdc9fd94fd030e4162882d29b024e3cba82cc0bb20b143fe22191a9027620243c190b8a1d3070445c4fc189c6492a73fcf3b163d0f16299904d0789391e6be8e471cfe097c6cf47dd81461e243ee916721c53ef62998445014618341ee90e29f770d340174fa1850a481437d4f2f8a6644c2794c13b0e9a3b0e79e925a9ad315ac97a47a180261e82601c58d0472179a2f2c58d04721792569cad3168a111c59c4ad38876110c45e43dd89fe140487f83dc91530c04a9d47d58e1e1c4481d92908e3f1e0424f93da8bb30be476845cd84a238e227dc00522f110b609883012a810f4e72c82a71c9d0d9ea78959e853b07d417341e9827604c44e34177800e455a08dc05521d103f607e8b1702ee046c5914177aa0a14cc0bb81e9038607240e593f12aee0a741b3886f136610b44d8429d82ee07a40e18af12a0a284414e954883d307a4590417783d25414578853307a605cc0988f2f060a51f40bb8a57037e0f4c0b98f2f28fa14cc098830502ee295c196851711f613ec32191cf233246443a28c1301762f2425d805502f648743bd8c1d0eda4a7227dc3d30a6604c40b98f2f060a51f40bb8a571e522f240bd87770f06067c0ca417789ae142c0e181cb210e4fc44458a4f14a601542a2843306ee1f540bb84fb09fe1dd4ac987df1476562420143d38a66142c1e989b72b4e072c84393f1031221bc4d789b3085a55c44d8953f13690f4e0e48b2083d354140f49105164907a60f4870f0dae13747f486fa86cf1c3ca08894683d32bc4a8281e9163e04c429985170dfa142c8c5922f28ee55643fc87f3084a1e2c42781950e3e027430383d307f229447d08bc283d31bf47f585330a2e142c0f4813b098a42548948fbd0ff21fcc21281890f16213c0ca871f013a181c1e983f914a206ec4d841e98e1e30d4a0889b482372bc407e8b1702360624a828c0303d207248f083672a92267488a923b0f1d0d9e60181e9053b0c7c90941e99642046ca829245180606240f4829d11521b5c299854f0b9a2b4c60889b520ce155214ec70f06560d3414e8ec283d31c3c38887090a1634f42758fc11ad249f436285d903d20d34823411b86ce2c847dd83671806070c0e491e12b4e28ec09882ed0236432e1a692128237300c08d8e0e9f7703f458b4367aa0a14cc07e86fd06ce29347dd81b911e61134805855a9f77541429980fd224226b21b3cfbb2a0a1bf40dd81bf0a661c6c890885306ce21ba7ddcc030e1e1c44384850b1f7634f42758fc11ad21b142ec92e1069a4d845014fbbaa0a301e2999121128d300ea82853301fa1c3c38486fd0a1652c46038b7d0e36214c42787891f761fdc40a84931802432c526957d1fd6300aabecb7d180e1c3c384850b23fa049c0de91751359432e5be8c070a6651f40c490cb135952c657895050a661c3c38486fd0a1652c4abe81bb039230ec52b81890e36214c3c487f7092630c4865d0cb2b4955f6a5885330dfa3cbc38d8853109e1e247dd87f7102a124cabe95a7026245d2ad3c9b72b47070c4a3557d9e5e14cc38787090a1651f40c489b7136a432c8fe4f2f8a2e26ec61d81310386296c0c48155104e1e043c28c8520c6) (ReplayFast.packedGroup 6 0x9e40508d9e8fff17747d047b584fe1ed21a1d02105e60d0a21ed15b061642ec431419788d2065a20ac73108290b76269843c85b70b6c16e94948e631dccac844f7a32613dc3ff47178c661bfc297860d0e62212438b4d7d89aa01648694d77a5d62db220ad2a926b9025629b90a2808f011c25a851d082a02526b9c17107d23cea110cd4d1cc608847764d659b7a3bbc1318e968f4b1e947634d5f86f2086a6a7cf731eb916ce25784b10b6534fe6b28d1102ea365a697ceaf0c5f18bc74b4217842e396472482231a5d085e6a78d45042e34fa6a7c21d23e9350630b92949a6b159c31c4d259d2e4e6c7574d23811a3ed4373c6e70e5926d64d889b5201a26ba66cc41b229e026420e4c35a4ae079a608d2c10d0d2e160aa863d0fde0d4c642958c932f265c2ed898c906314a480647fb9f5a1ede300872c8eeb12947cb8e388e4f2e045c1806116fd1c962a293948c5f096c6de43938a2e19043e943039d060bbe73d82ef0606096c6dc43039d2a0bbe134825d1b1d09ce27595551fc5092e26f8d5e81f703eca6b419fa79a2bea0bdcd7d060505461898fbb0496067c0bd81bb038a05445c78b85145223442968f0b031253820a8c83102f607140dd81c9033e092c189827322323eec1778151186e240c61f8a5f0276028487f84c50f6e057489c8c251e564d4a0a8cfbb04960c4c0bd81bb05de07140e4819f064e295452b813b02a21c9a177cb8f064e28a20bdc19f04960c4c17785470da20e4c39281570c5e0c9c5c28a29090a04cc26581bf038623445c380a1032a1e043c287830ff6418c404837502f605e4836946f23522e2c0278b7f155e1094a7a462f8e4a0e4c189819f029a0d343178e1102662e12317c7250626067c0a6824b058a09cc317834d0eea30440ba8c171a6a0b246a04c1780464992608ce09059237c23bac72506260d340cf814d0eea05d47104775862609cc692834d1a9d1c961c9831313110e4e189834d06a209cc12582c50c5e067c0a68393136a04ec3928e031d0630441348d6a8e4b092c0cf831306a209cc0a682ef072626d409d8327128e06fc43780a119b2348c13c8c3513710e4e17681311c290bbe189819f04963eec5c789bf186e0bb486d419f84960c4c13991191f761aacabf8d5f09be136c0cf8b8f137e30fc60d82ed0262055c29383931e0a06fc481419f862609cc6af84db09be130c88c957f0d56092c39282ef136e04c491587750eee32143c18f0b032a295c0df819e85df149c17789bb182e0bb40ab954d1e0a1dd447f8c85037e3c2c52d42ef8a4e1b441778fe125611c966af84db09be4464abf86ab13122dfc5c38b8b249a055c293872514523c140df88d09abf14f4ab04d25804608b40f1472b84d239e2125d2c304e60c4c582872b04963d8c9338e831a2a02846c68d63054e362a125c72b0142349439482731ec60c4c13983511d06092c66e82a71b4a09746ca4d258e5609cc05092671a4709cc1a8831319b209743948e831ad930c6618825b04c63812618cd6504ba35b2418c27306a20d341898d151ec6348c418926718623b541538e831b45348e76a8e85054e37e268ac251049e15b480e472ba2620c4c1a682730e562c9468a81c503962844590948712e53456189834d04e61cac88c888511fe062494088c30a7a55fc61581ce99bf0c144644cdd9c76364266cce831ac930d61398351062635bc06c920d005248d405a91d50b1a002c04692a31ba601e406f8d249863380c6b5825d241e387a615c4df2ac13046139834d0e523b549338e1f054e3b22418c25b04c61ca4758472b8e564b847b182de8e571b6c37d8f6309665342392c2f9131207240dd8b871e4228a22a6c25904ca364a249d3611c9109ce13992c287a717cc3388fa48607391c181826b1c650c0e6b982611b110aa670683d31bdd09ce139849306060aa42a681c50e4e1e0c404852725621c92393d1c7032a028444547258d562c922a6c2730d562c9424983030552149c958872b10120c143c191c7128d0e4e4df8c4914be471c825944a85530c0c293849304e60d4409381310d560aa40e2894713760624958872b200e2024394929d0f064142154c273024e0c0c2a984930a7a0d4418981cf09be1c9439482a90e564a7480342a9824e504495d92971eca02bc1548e4d011a09741338cd8860709cc29e835106260c0c09381310e4e26dc0e284df11f6067c24c87250e520e4ca0880b525763d9494d83e90a9a304c6f68433184d1c9e098849304e614f41a8854b0392072c43787250e52028471e93c086070c0c59081c912e50c0e24982730a7a1aac1818c3b14b6072c0c481551bea23fc0ca87810f0a321483191f920da30ac9db8c16892709cc0dd81c30d56124c61d8303136d124e189827303761aac0df84930e4e1cac15582a71afe393ca088f648e4f149c0ca878310121df495889ba892709cc0dd86ab037e02846fa886f06070c14395427384e63eec3938303027630dc4da81c9037607146188a551186149c0c480a103361e043c18c8510123c2c9588f13178e30d48fd8c1086070c4c181814d039206ec0e28831092630d46188a551186133c55ec0a123b9124e249959d187520c61a8827306260c0c0a68183049207140dd81c90bc22af46188a55118630440c480a1089213344184abd9ffe304c52b84c72815)) (q (ReplayFast.packedGroup 6 0x54f4467406580ca07940d9427387c60fac28e41e5908e1b5c19e80fd236618eca458ebd0cf219c42e8827303c9057e006815f23d9079618e81e51c723f2425241b380ca17b40d987790fde473c18f95771ea2138c8dc85b5070e265c4c88061131d06ce19e87790fde06ca0cfc48d033d06ce07e91b30c7e18ec31891cf2aee3d4427186d70a9e489472d91b90f6a19e433b8419081219ac0e081b3062e13041c18005001602c412b82ee8cd7250c4a5894f0cd625323f7c779091a0534099833d01fa46ccabb8f5109c648948dc85b50cee10643938317253d1ed633e86712a6645023bcc4e321211a8e0d081d08bdb17b48e786a3065e1d4e19e81d08d4717b403286a3239e0c7c81e833d062e1d4c3bc901f13111de64c982eb134d1d4e246814d1c1e04ec81a89928d4704cc36b902d13ae03f48d986430c6214b484a909d0fde1fe427f87df0ea642045e28bc9263a2f02101c203128e18f42e38a5714ba20249f145fd865e36322f6c0650d5a2c9c35886a30dae40b44eb852d207646cc37e8b210753402c9f142cd85e60bc44af4203898a132c4a940658ef2019410182cd0e3e473c18f838715fd0b360de833d1cb61a8c16691f30dae13ac37d833d037a17b438f82cd0b42396c32585f30bfa485418f94e307521ed43c08c8525ce50823dac18915410ea60c484eb0a6e4d4421283a90f0244ac5a743a98a5a12340cc819b024e02741d491ac8e3f06f450f466b827653e22f6c1c7118d080e3bc8065037a1b5c19e820301fa473c39f866b0bda14e419890e722ce3f8c2f9831526b117b613f80d90dae0cf410191cf091a06f418b833129c6439ca7782e50bda3aba335c77900ca080c8e7831f0a2a071c1c388b487570eaca4a438783120e1a28ac1bd0917071c44243878e9a1c7c84f412382460bac9eb43118ae63a6a101c1bd0d4608c410186d709d61bec72d8189067a0b3490a91f3063e4fa458e4203837a08c435186d709d61bec72d86ad04050b3e53b8f2d14fd080e19e82cd0406288a166c6d70e8a46cca728330840716d427586d704060c7c98187408463071c45c420384fe18c41a387c51cf620bc336842508724d448f98a7a80cb0194591416ba0aa46ca032c065067a074c59080650ef2080c118844d04fe0584262852d0ab2204c3b8880b09d61b5c242816b01e20a4680f8aee8463407c45a42038ef22c8403284c50a5a1564404900911720b3422686ad101a20bc27586d7067a52243da831f04620a4410181610a9e37a2101c27f0dae2f3c55983870c624ba433685b50426080c15e8e6884631de40328b210a5a22e43da831f29120b3413f86ad054605cc100823106221eec3e6844d098a14b42ac880920121e0c36b8bcf1f7a0b3c1c3d52f0e8d0b3e262852d0ab2203441788092012171c40387df0c6219ac336860b0d621a8c7ff945d0e3647cc09c835d070e13f42018bc4859b0584262852d0ab2202c27586d7090a05ae16285430a9e52243da82c7059e0b34165831f09520dd4ab784c10916122428a82a102d633826f4c2e71bd2460c92e85131f8e3de26f4c32f02c216b475f81fb036e012c28a8f5e84631b5c0b0832f05ce07d411891830e22410a118c4eb065e3f5414c86d702c20b9c2a786b105663e8c8f991ad277e52541188ce680cb2c8c3bc8b210372019413ece79248a2bc2032c6ad098a14b42ac88130f9220243c184eb0dae153c2468f0502ca3b2409381850a3201940888a9d04fa0d1c18f8fd505ce0acc81581fb19ce37a2790c27d15393c1698594389d93471c5084e79a03e28323bcce791d2a25cc19e81cd0ef20cbc90947798266132c909831f0ef22c12758c18902aa3f3c8fc4e799cf2070474a4e9b8aea192a0c0c18108053a564b991371641067e09d819e9d0b11bc9a84e7b9cde1f023bcc2f30ef2420238ed18f0e3939e6508955912e539be80493349cb34cd44c14e4f8a5a26745e083570921020617e80809c9b500c7e68f1090870bf442142e98a6604c41744e498616135c4254e47a766435c7de4e4188961f8c30e8d7c9c7b06840e64d7d89ae015485347d79afa01647bf87d69c772d6caab8b0c9697286ca9e8b4a9c671ab457845f58dae163c2fa47e9816a36f223fd27308fd1b56804878324dd165636a86c488af03041bb84330fd10e4e22b8f2b0b2a0e4a710c53321ed387e299949f1c550fe6194835286e31a3c1f9837107f11f563ea931e9c23516c9ec87209c1b18048d94e0b8a66516c84d93f69c133b447b287a4824b0594356853f09d61b6c1399555237e1c341df9023024a053e172814f001a07ea703c52724a53816050827528191ed63da92528b3316642ca931a8d6f1adc7a04e0388b20fda6ffc071263137f6365944c9bf3413c78946b78d4e1adc384854f0c4214fc876931f207612dc8448f23077e51fcacc851c82cf154c0d081d281e30cbc7ea84eb02c23d947d18167017603c26fac2790edd37c637f94e88c331864a194def85fe0d2a0a7c4eb2aaa46fc0a74ded8f72413c85e8558829f07ec7df8005029d374e7da8d248b9317244294da388d239ba6cfc809289d365e1868ed080ef01dc8624d91a7ee1404a2d434386460bcc2688342852f1c141068297258913ce05081948693204c3b890d886870d0c1a484f32861363e13c80a11b2d363688791ce9b13) (ReplayFast.packedGroup 6 0x4e40b3d56b21ce16d45638c1b184a550c4814139aaee2f446128bdd12050096032806d024a080c1be851916c6312c275848d02ca2ddc4048783238e049c19e816725de061401281130222013c06c81890a5a066c04e812d0272202c30e9009100e32142628707067e47bca10815b0106306c612874906ae506c3b080c6867f5094612843b06ae3b5c19f8eb28e0f4ea49d8429182ca1b6c96982b9052114669a08c3f0312486c5e8437d80ca049452f433383122ad45f588f117ce2664871429189d614640e9420380da049419e82032af20742101c2031b1a0a447fb89bc852314b494c420380ca01b40928a5f0666080cabb922505210cce0368125066655ac1014333824a01942968a5d14be0ccc807894486670494032901514bd0a46296829112ae253487e894a852318f43f9884f104229dc5058ff914fd09f60998ec282c70c9450e412580ca01b413e89d7115603640de816109d6154424695550d5a0a4409286db21ce40b48df869f0b6a0ccc7ff8127030a3efc1be82e502c61a2414f43338a5a0ccc09d8c13183a17060518ec286672ac45d08bab00ae4542148c06500da09f44eb8b290d5a22ac0de852d05222c84262901f14310a46032806d04fa275c19e83330d5a2ca40de8653040217748df86c9052248dc5bb8ef3100e202481485c70e661cdca2e87070e0a166c2e04a1994322abc13d94c894330c8c5b7429186460a44587492584f62ab2455c1b90d5a06f40b084eb0aa214b42468aa1024a1b6c81691bf23be22ac5bb8fff101204ec2e388d7201a2352455c52d11b6249448c88ab0276131c1ab82fb055a33cc1498fe093af09f40de8e68936b09ec707499984f6431c70742cd8b8a4a14000427d80da3a540e082cd04fa43bc4cc886f01461ab44c4813b1d8626ba4ccd577136109f60368e95059a43bc0e09577091a04cc4cc86ad2ad6053431e87f90f1609f485c88f51ff2227a13ec133067a2e0413e8aba933301b409990ef133226d4051955b1af2393a4dac8e513ae23d24ccd0ef2aee23dc5e18157223e30324aec78503290b360368e95038255dc0328a19130a48940e082cd2ad655dc27186db0df616d44ae887f13ca2774aa1896c92bb14b4246882110a61fdc4da42cdaaee4894abb89991f8e26f437f8de912ba0b344ce49999e522662707c43f00ae435250cc06d2aee019450c956b1c1e489431e87f3109e20846118c191ff22b12707d56b2aee1ed46128e0f014640d60998d790c792866032806d14324056aad863d0fe6213c4108bce943355dc3da8133143230924ccd577244a26627d2c0a3281e06524ccd577202a3e9443f89dd1332028c09d8ec39d86065280ac9e52b1e268a4aec52d20b626844ae8357087e09ec3ee90b49bd321b46f488669f8f27944d189631e831bfc6f44f29aaee138c29685dd0d621becaaa8f411f4a21fc4ee80a3098e0d5c21f91e71e5227aa7d2c52d201e20844d088530fee40327a0c9e5201e268a794c46122bd383e4908ff91165286650c80a3032a1e1483187f314f6496c5f34a1991e2275c49047b5aaee489213ec3151c6a07646f5419f9c1e30fa036cb2300da09f40328fc70f6a1ab40cf81c715e222e413f8f4114211ed620c819f038e1ab42968a25119a2c0c0c4813b03321e04642909f093e131c8fc8b3f08b62d520cfc4190a72138c19e95a1039a3a14231864d0d5a3ca4246814d033e38a43198a1915f21ed44bd4f299f4a062479487b516053f1e13e8fc7037a12340a6833d033e0c5470e427d964640547e38065206a09f457e8a1d27263d0281acb0316c6491451250159d2a05845908b771012204c3c187c90372405280ed2291609405645c844d20b1401e36d94ce9fdf1b4490c4fe19d360b927e3c6ad00d9108e211847c9f7b06241928e049f7710e4077863329361d9a794c99b13ce3ca44ef4fa592b22a0453c83d715113e861ab8ee6954323444818aa111c93e46a738a2c9eff0c94a7f406d80da2c8a7aec4c7080901b65938e691b1a01b413f883d142220d40de897280db01b445c4f51826626121cdc44b04fe0d1ca4687c30c3a0e6a7a0c325027653fa791c53722d13c1622a86c69d3713047e394c69cf7523c58a48358a5a20d485f863c9cd30194593852d16422ddc40490091fa62ca2707d01f160520ee1758ed080db20ec0e3806c9c07282c1788a489bd30bc480a406d964e01b441d81b91fee295c683cb770a0b2024804882080db01946258065107613ac296848d187e31145bb88071012341c0dc8c850f06402452f8f110312471c5e8819b024e0594873809d25de46b428c81132a0601b499a85050b46309428891ba90bf07044a3483b90be36344b9852d026620ec0e08a1090bf36345938b2312e61bfc296813316422ddc40487830b8e402485881950922468c27f809d06aa181c306885f1636380c58e4d8d80ca2ca2670cf910df51ed60c484cb0f6932867f7925a96eb496484a40d58da2151c785815d01a92a8609d899694f7132caa849d782ae0bcc2b449a78f16215499a4943944e53144a1499785d650fa4c9ce6b1f7d0da61b483f2931f4b04158817a92bf18443078ca08fdf12c425f85188f6b5594825874c8cd7062452d45ed88aa442a032c06516491746371832f260d0fae3a28743097e452a0f2c2fb05d628020d9cb7316ea))) (q (q (ReplayFast.packedGroup 6 0xcd458892fd15fd0cd619a833f96264bf45804335815a0bc497e8b0485e32bdc5778ec11e2250d457a42d9a1ce059436d84dd090e39ac2d185a105ce143ca3542d79472289c7a089fe815b149c05642d595022904a3a8a2c859b0cf439c41438286082214bc6690ea220ac27e905c834b06944c194fb02aa54245df41a5a64a26140aa90cf2a124f2a0cfc00f0ea5063635980c28317471c0d28783093e367a053c2f31fb9003e0128125001e06f40618973067a1acc18b8af105fa3b42028c0a11b79000e26a8f3b084a04c4928908109de06340c587770ef61b4c36787831e9e065405388330c2618241ea800300a20e52078c1310a66494484085010e39003e012812501e2003c0128b1f164205bc45c82cd02c22c9c0cf831f2021067e0cf8b05052e2c6ca688fa310424a6c4298df916310b36593852712e64484578419f85360c8c2938b8d05d6265ca65819f024e1f1c611929b209e208c60c429b8a66403a14bc505210903c60128125018603c459441b3a10a3ce499d880881e3003c590829701e217f458240f1836622e4359852728d22c14591844d24a6204c3b880f0852f1acc19e831710762bc2101c67b1dd506ce19e81d4833f40cc842417d8146455c9f7400f8382003c0dc8972801f00940d9800e82531df44059063100e40a43dc84d10da20c8c17981570686067c16c902127160b5c0be8129052d06ce58f86ab16421df4404900910422c9a0d7d42b202e0d14253849d2181056e0988996801f07040078b28815b11042ad8e6f1011003e0128125015a1544012833d02b617f40b780fd239e46cc23281b9035e18fc00786a10d5e40ea007c3171a061504586851d06c6002c00781ff053639cc76382d505922d5c4be924f15f505be3598b1e82b702b40b786d70186137435980fd02b606e419784070c622c8458d82030aa2121c0b684c106ea1df440387df234a06cc621877d10121e0c0b68b891852209c06691b083670bc43be415b815a030c359816f02b62c8458d81b3037226e20d9c1b90365056e1668b210efa056c178c8091cde2c9a166cc1d17861df440590632a9a2e02101c981036711042ad8809201239620adc77d1016418c588954d15fd02b60e08025015a056c594414f829e26120cfc2f32505056e58f81598d5e1acc07e9535236502b60dc8025015a04963558b1e815b02b44c28025015a2c7c5b1877d10121acc092814f82622e3a092cf2f189502b6056897280cf14ec35784dd090e0d840a7857700ce450a056c0c30d6602b407e8fc30efa202c831880909a204940988af0824b42047978bce815b030c35980fd02b23f0c19e8317015a067c70e40ad824e102c58780ad0249056606186b301fa3f0c06186b302b2056c0cfc131170d056e19e8e0082b31544061853b090e1acc07e851d077e1abc26e8127161e1a8424b8577024a053e235837a824b4e4c9fc84d51825030e0128b1e80db3dd431340658a5a3282012cb2500da0494101802500ca030c0ac8325070e05640e39577029e43bc20c846102b6439c2da872682b743bc0d981890a5a1b44788815d0f1e1e0c0cd815b014623420adcb9d11ae3d745d4414f82b2071cabb852d091a056c0a7819e82b7071cabb852d02b50a461dc81ab88c206aa0cfc8cf16f22dcc051913282b70624788878f0f2e1e0c431819b265a2eb405188e082b3071cabb815902b643bc09d888b14a21704527415b82b212340a781c72aee056c09d81c72aee563c53f889701463b0c9128a7682b704ec5248a411f4a22220acc1c72aee12344438a2d01460564877841914563e442128461098e479c51741598a5a123451b900f144e053eab594ef029d030e0328025024a01b4296819f03120c9414882cd0e6a2ddc7fa921b100e20243828c850942171c8f7815b02b249145b786db205a2dfca2e900d06b60d541ac8b8101863cac5c142cd833e0c941c38b8685230a44992924517190a4619283871fee2eda0cfce7914ad047e36d84eb25a61a5c08f8167a62e43ea0a7c4eb2aaa059436d814e827301c423b83b480cb0094101812500da04e4abb81c7244a1ab40cf80652ad6439c2da8ff7158a240460c954318450196032806d024a080c0128139067a1ab40cf81892aee48940e3852d091a0cd41488ff702ce477c19f832503120bc4aa789331da50a4603681250406009409c86ad033e0a443569577244a0b3219fc8ef17ca438c79e900c859b14b45e78c1918463c447f9900c852300940368125040604e4356819f064a14b413791011565067eabb9225038e067cab590e70b6a0a445058a7f112e550c53b42918a5a208442987f7149e4034528419f8a5a067c52e426faad21b247fe419fa01e28ea09cc203004a0494032833d02720a44356819f064a0b3419f84c50a5a09bca64433f9fee1ab461e42cd958a00949928abe833f04945084139833e049403293410d5a04e45e786ad0312486c61e4139804a4c9409c419f824a067c3568a5c833f0cf409281d3004a1c54092806526820cf419a820300da12340cf8a9d1e8228ea0cfc0d902e6194c10085dd050e01bc12483191dbe351c1668385071e1d3c76e4167aaee2d1a09cd101161d0096101812500da01940128139033e55dc0e3922502cd04e652f8bd1260a2e3a012c6ad040601940368125004a55dc0e3922514be) (ReplayFast.packedGroup 6 0x118457089b51905029e57289b5191501c6abb806700f6489427191bd038e230c5a180710312438c3c3876d014e4fc45a540a795ce26d46464071a1ce138c8de81c711860cf45468071140e40f4a6d8a31062e3a8203dd5771686019c0e388c300f61cbc71d8a1a80f7019c0e388c32aee2d0c50d8bdd2a7a2fcc9f88bec80cf55dc271833d21ba55e40538067237a489450d832500f5019e053833d21ba55e40338ff716b1029e19e90dd16b6138c19e90dd21be142c06186db014e06948d98741024a0c7c0f6897c824b18fc31d904281870cf486e8b5b014e0cf427190df0a1643740d2957716864fc409291b30c6218ec31f9043244a07944be40a7867a437450d407b9fee27bc5728c8b02aa49ec1838f2680cf29144a894c51515000e035800f0186000c50880670d56029c7fb8b671fee1aac36d81651e9a138c0a794051efe43c409392eb038e0e0403d414f9fee0c940c48535038e4e8c7bf90f12646049c31892eb017605c487d93bf28c23f9c89640a7814e2ca2091c27f119901ee29a8171030a3f9c1cf807a812b024404a4067801e01ac0618a110a6a0cf403386b30d561a84357814f16d2473c07e81231e7651ac0e68367062e04342379019022a12920a7c189064a3fdc4fa81af1775019e007806b018628440c480670d661aac0a78325130606bc580414f8d561acc19e8b6d02463cec0e69405022a0c5c75741238d561acc29a854b239e03f40918f3b2b42399ca3581cd08de4e04aaf8d2c8247002400386ab0d6614d42a591cf01fa399ca3581931a5902b6298957280cf003c03580c3000628442a586b30d421abc7fb80ad029e3fdc299818903321e2c42a871b266a1bf44c2818916922c0c17e953b02c613544668067167d02b638a8a110db60cf48e780fd1e76073418f873f062e11bc80c8eef0c1a25e4aa48af6814f1abc35086db02ca3d342a586b30a6a121c27180fd0e7e3cec87390d123e6192c1d0949504160b92001c06b0186003c00180a7024602b43558c42815b048c5888f110f2e218c359932d015a4bf45de41238246056c3558b12831b20f473d41819fee23c20adc12302b63fdc58a415b83121acc36b91cf01fa1cfc79d81c7063e22dc13f93e9291a054c7a6840f1615048e0ae83210d6652347ee81c70245029e50f80a7141d03c63df87c10fbe1e0c0c040a7814e1aac51140a7815a1acc38a829b14720bac05381c7023d029e299853502fa4ecc42b82d50f7e1f043e1850109fa1f7c3c190091e5e18740cd8719024e0274303817125360d5453c80a70bda2a22053c44b06ee451c20180db0caa0e5a001c06b0186003c001818d0d56029c58882cd01e24bf45dd40f19e221e5c4318321265a27dcaa48bbc814f0b3419f8189014e03c47fb8b7b05e22fac4d3882681e3029c7fb8b7b05e20bf40aa90af09aa3cb45f340a7a202029c178400381861aac03580c30a6a138c007833d031a03c45498b1112aa28d479d95a1039a29cc742846314fa2a0c2a28377000503c60c680c300d6003c19e8f3b039a056c16c80f082b7056c16b8a4881e325640788a9a85b30cf40e684e31d0a473c18f8a0f1446250417983450f8240247979335026228b216bc46308ea11bc16b415b85b2255c0ad8a3685b351d44a140f19472292c23a846f14f20b5426a860d01e10b5e51f8a430fc229020f6d44515f507960c490f3288a1e4c5cf87e5175d069628f85310ac643d45a1412586422f1a035c06b004a0492035c00f00d6067e19e81d282c70bf4ac388268273176c1b09040823f222444c889728ea221a038c847151901ae007833d018601ac0cf818d0272058c03881a503ca047c29385a5264a0c941a28b0105f62aaa0f2cff716c1069609c819f067a069408f852702ca062426e848703ca1e341a28b0305f62ab20f2c6db063e4f2c1738aad1d360bec67c41a5833e2d8a038c163031a01c47fb833e80e3003c061806b033e06340b18139034a079458a85271e220bac7e88c85024e201c0388559099a2e9a0f2cfdd162906965fb92fd1771058e00780c300d606340b181390db605940cf84dd067a0c5c19b811f034a3b34243833d063e0b9c4fe8a0d1d360bec18e8cf0834b280c17d8a2882c7003c0c680c300d604e40cf8163001e0694512933f1446149c16b86ff03ca476a0d2c52700de0a1c2ee824703da289496b81a5202229241758a36834b476c1a286ff0f7e1f1c6f68a4882c728cc5238a8f28ea2a4209cc19f027206940c481631fee0c944f88bb7035f055417e8fda82c74e4416c4139833e058c0d78a2328c6214c8278138835f149c4ac8a3922422a6a0b1ca3312a62a4409882fd02c606ba178c99b25fa26aa16ccbb913e6552465841398efa2502038c0710bb646bc09c419f815a1d4c87386a11fd102b619e86b30e7101ae061800f031a067c5908a11066a01ac5b3932516d101ae178806b0a4e2db419285a5068e50148fd8343167901ae35790e702ca137419e9325015a0b645a48dff1d82061459f812700d63cbc40442f186b20cfc99280ad05e24bf458a435996224bf45de932517750d0e266844700d6395440481530f065064acb4335801e030c0c6819f164228442a786d7066a2c8c593816509ba121c0568343024e565c74d82e7063e3c84a1b4343a38e1e0c58d88091d8201ac58c43359422)) (q (ReplayFast.packedGroup 6 0x7b464c41a5801e2efc17f81e4831b011c0de8011028e071c465814f1e7610940c4827f001e06341928f7f068e1e5409387c3093e05c440a83552416218417f8ba4831b003c5df8c9305fe06ba0a7c1651e76109400784d91536053c0a28171030a0d541d3891714ee492c43087e3150d053e007853509b228dc17f8121035e0b3a0a3c0111e76011c0de81c7028e053c13f818d0a66003c0be81a508ce2d246f88a40834b14cc00781a505ea292c51f86cb0dfe16e426990f6829f003c0a788991be222220c0c2f505fe289a0a7d3290301051e00780111e76109402381bd038e13640b28147028a05c40c28355009e0e9c48b924b029e09fc1048ff7185e306c0bfc0c110c205fa104c14502e20d54299800f142a21844278fd3144906962998208829f003c0d28899111e224c43087e2828f14cc00780111e76109402381bd038e13640a7817d04de3fdc5a4924b1e5a051c17f8b02828f3fdc0d78147191109be2998047038e06f4008814f02fa0a6c796826e853714cc0078b49145a1bfc17f885684df011c0e381bd0022003c0a78533141a0bfc104c1af10ae1bfc53c41afa75a003a0a7c535029e06967fb88cc829f14cc007888711320bfc4258fd309a621244479029276e45bc449413fa80e2c4a008cb270a66003c02381bd038e00440a2817106aa04fc0a4817d029e4a6c9fe8a50829f09fc00781630b72112c8e487c326160d1a09fc047002205140b8800f037a071c26c84870dd23d7c2ae91af23a2013c45c8a11163216e41cd93ff1dd900462998047038e22e4008817d1635004602380fd0a6a13642a584870286053c0d2929b06c2119c09f801107823c0c1fa41a5867a0c5c0078047037a1ba40b185b923c63bb20b1c00f285e293a0a7c047038e06f445c827f0a66003c26c84870dc63d7c5788def0f823cbc093929b06ea09fc29a86e902e256941aa8697299e0c7c1a387c10f86402430e871b0a02053c17f91af16fe013c2dc844b072d053e1a387c3102a3d548b985b90f2a293a0a4c00f116e4ca4442409585ea0bfc4674047808e2c8a048c5892719011e0238091130614cc0078f3b084a13644df8ff710be21bc13f817d13623cb492589af034a26ca048c047164e003c1858091012a09fc72381af169102568748091001e0a6c0a48f3b084a14d426c86e9067a0734ad084630226045404a873126f62b1c7fb8a02812b053c7fb8b8e8123003c18584d91d0a3cb4925809104fe4ecc0d787c30dee306a048c00f0616240c47a815f11f1011e0238981008e2d9c02382090122003c1858c1f28d20d2c71887c08123003c1858047067a082406c81cd02c602545888fcb0f8651a41a540478122260c04882090a6605f41378979001e0cf406c81cd008e267436682f527661f043e1881520f644144d7404789b2050435d80d9008d09be299817d04fe26c4007898905fe37bc3e087c31e5e205409386ef25364db204ac4d902821aec023c5350a96121c371832f02da3d340238e9b0ba1024604a8b26808f05b437185d11ee207d41db90550122011a04ac00f061608247238b1b001e0c2c104827f06961f0c10585b909b23f2c14d8149067a03640e6854b090e1ba416686bb028209bc55c8bc10dc60cbc0b685d11ee207d4a4a83b720aa0252166c4d90a96121c07e8b6f16fe460c371816d221a441c9e94209964625cc10490e9164e003c18582cd05aa06240aa94271fb50b5629984d714a228ec30682e0859b003c18586e3142206240aa8fdb16360c7c30686251db50a6e18585bb27a2082c3e1420996462c9c104897284f74c2c1a2420984de082458c426f801e0c2c94d81271e5e1f049fa420b902a1bba104c00f06161bdc3e193f483db0bfc09041e58a6a13640908b48835f003c365853306160d2c21e87c10f86402440a913d0caa1bd20d2c5b90c661dac8b7416382922bfa0afc6f70fc5056e88c957e829f28e45168717145d0526007830b05d204c42808f2f078a20e48b94147818214cc9d987bf234e215a0a0c1470411049694b8d7328220522090c0a3088a14c49d987c10f8e047e3c187dd230e0652061d0090e31029e0b686e3065e3f0c8c8851b0e2210440db407b9d0a0732038c4d9090e14e42a587090dc63d7c9ce851d0b5604841c1800b032501ae1e0929b06c211a409f801080cf1c249ce86b50d4a47ca012c3e71ddd003e5928003804a003c035854b09c6000c0338071090e14d479d86b3210e118403d86db02ca439c1d582e52aaa057c7b2407b8d563cec23086b3038e55dc053807b064a3fdc06188cb064a062408f954f17dd047e5f48adf175a09ec7ec40c38d563cec23081c709c60cf42ee833901a650046f0407b814e1cbc35786a10d563cec2128535210e1acc0e3957700f6030c08f812506460a6c7018a771416015c13d8140824b14c451f8a491402015c7e9827b23ae435208fd5770d661aac053872f018614c496b826f1445030e16a8a7e814f0494271811f01863cec29a90870d66071cabb8189014e24941998b0306423f62092cf3b0d66071c27180a71199047e0618f3b08c2071cabb948b119a2d245ee953d17e1030e79d86b309c62894053c0fd236619dc8dc407b823e1b5c07e939e80e3019c0e3957709c6230c03d91bd244a01c452a8ff7031255dc5a190e32a7a1e1c3b680a70832) (ReplayFast.packedGroup 6 0x303a038c07b038e240c038800f00860bfc26c853502425612038c07b038e240c007811b008701ec29a8081038e004402190ef015a4edc79688c709b214d40088563084a1c240c4807b090e082c5888f5f0dc60dd49a58b4e808701ec29a8081038e068400884d9090e02b4384856300e20c84021807b038e01c409188fc8643136483888fc80e3136429a80110ac61c2403d81c70342121c03883210087010c7af939d081e11f2190c07102462c44105cbdd183d048e00881a1067a2dc2038c0110e12068403d84d9090e41c4925812300e22c42091c00f0d9a3c440ae8c292a723052056c07b038e23340568b49188a0204a9e93b916a902b626c907116d10206078800f05fe136429a80ad024202040918f2d142d048e056800f05fe06bc09140ad802201ec0568145a1de1c7a056c145277202b20a2c0d900f6004419e8145037a0c841058a2500871c24021420b80f606f4105432188fa2172105c01100f60cf438f833109f22892038cf5f00e2519c9ce414589b241c4056413f8c6619b441487df20524282091c0811429046e17f81af167d03c603d8081091502b650f8081837a01ee03d86b9002101ee19e85350102568403d80ad01e2046c007830b0a6a070426c8af7024222d208dc13f015a2bfa078c96f015b020429a833d2b42003c19c853503820bfc26c80ad024222e2056c0ad0262003c19c85350102070417f807b09b24edc70a817709f60d946d780d11bb223dc13f80db108502b619c81c100f6003c29a84d905fe25e4090886881032bc419a800f024602048098a108103003c0568123066a0c2c03d813f0022136429a8003023605148ac8563067e10942318c0d0a62082c3848131001e135c185939d212e18c418f808106460d1453884a301e1082e19e833126163b520a2c00f015a048c19a81310616051426b9063041643340f9c5b914f1051603d8b490a6204c43c281450331046e19e81cc815b048c19a8131001e01ec09f811b03e602b208dc11b02460cd400784d7027e004426c85350ac6118c1998b11212e0c7c0408a58815b003c26b830b152a2d240c480ac82470704007833506160ce403d832102461b2c45c883f16310c860078339066a0c2c09f801100064564884833f064223d2091c00f0616136429a8b49024224842dc820b0f86048c6f74339827e2c8a08dc3350262003c185807b027e2cec4638c3302350cd64b78339066a011c4a04335827e00440018335130a45644d7833f801e0bfc76c433992de070403d833510d2003c17f84d90a6a06bc09089d0866b04fc4c041f3a026287a03dc1f3067a136403d41f3a1d23cb409f800f03e60c2c19a8b89035e2dfa19ac1f3078e003c26b830b22e609d442641f3801e07cc09f89b9035e26ba199c00f0d9a135c614833318290c8600784d7078e3c348b98b1104fe213209fc0110d72003c09f832086671514a984323868a3d4ca4c4321867a136429a856321ba0704838832111ee4c9c0548dae8643136429a856320e24c9ca864317a2f6245a183c4d90a6a4a5c05881771d49025604a93c885fb09a46b842fb81ee4752179c6db1c2d063e32d818e85e30854a50422586563f5207ac0f504490bae25f8f6085d30adc9af42e7a116003a170c52d09210b6600c900485af4ca400742d5a78e003a167d031001d050e26f8142859b00ac891429b88ba0f0a137c817001d000e37480028413135c1c441ed888647320f2c43922ed06a629793ec834f1b648af41a585f21bca0c6c58f2a2905fe213925482c710cc8c641498a6638aa008cb27002205240de816280230044594414982922c9a0b4c2bf25350526008814912e5058e7fb8a1082932ca4724800e828b0624512413f85fe4f9a053c4010f7900460088b26808754dc9f884d920e214d42a584871ebe4e7431f8383000a002c9c094ad27c1004600893f12a6e13648388535001e010c05381bd028a27540a390fb063e04fc0b1814909a60bd49cc4149829e28ea09fc53509b241c4a9b814513aa43ec0a440a78086004426c9071067a4374053813f160a05a4093800f12e62c6c7e580a312b905a600784d920e23cec19e90dd014e04fc58282f50a6610940b8814706aa0c7c1a287c30f8e3f2c3ee89b0828f1aec3ea413f9e7611e445c4043801e004479d93f109b241c4243813f037a051c0218149001e4ca40a7cb092a7a2c2a0a4cf3b08f20522021c0fd08f24fc419e86e31ebe4e7418b874101a618fc33d831f1bbe010c75784f527ca35320a3c0111e7611e4007813f037a4fc40698a0d002254dc79d8479001e04fc0de833d090e13640a38149030241c4374814f024e060c7978d451bb21f0406f8dee829f14d40b895a50ee61a5c154414781fa11e49f88f5f273a0c5c069863f0cf6377c0218eaf1a9a037c442413f81fa0cf486e8fc3062e05a2023c325001e0bfc78b81a90f86127c40a920a80232c8c02381bd038e14d40078011028e053c0bf827f027e09fc5fc8a9b14920bd41919057276a2a1c26993b714ed05fe007893f112e23bc80d82f5280e3fbc41b865d0ddd053e0a3800f00223cec2128047037a071c26c8165119609fc0a7818d028a05c40c28355009e0e9c48b924b02fe069c616417f992605fc656418d808e06f4008800f028e071c465814f1e7614d426c818d08ce4edc0d281a71766))))) (q (q (q (q (ReplayFast.packedGroup 6 0x353214ac4870a960e142dc80911dd90a4e94089c684ff0594ad286df0d2e0b8a13dd28113f109de26985b91c4109d60018c0884df000c579423180062cca104c003162d075e0018c04832347ac58f41298a66423a038c003166d00460018a12801f25d4001c011000605cc19e81d103ae01c409481912212000c007830b067a49aa0c8c003001e0c2c13788130f924fd459181910006003c18594ed063e2c14137880b20c6000c53d84f9163d0646001800f061609bc40987c9069609d445c93f5160a2c8c19e831904de000c007880b20c6205440488070a8629ec8bc9149164e2c7c36a8b1b0d3a11c458c8209072233f2094c26f10261f2440487830a4e0a8c001800f06160cf440793f529da0d2c18f826d025205b454e926b0d4e082c0c8861716450646001800f061605cc008833d0462061c0c8819b049e027466e4231836e075499580f719b9082e372829c8253000c59481291609075e19e8315001e560c00141af829a067e0998e1c8303481c578414fa26e2c7a001c07104de203441788090f06003c0a78973067a06bc0c482310006067c76481270fde060418f930b064a4efc5948b1904fe1c243a386b70c622c8c13b8fd6830301c4149826f10261f24a1c8b2282cf4fdc45c4003846208040d78189030201c413788090f06149c0a789730022000c19e8ec90336049c10593bf02ce067c06c806f063216640eb8d4d1dce0e8c8aa8eef24063bb20ebc003029e003c03881af067a0c6413d897304de0604118819f0416202c40a8807190a0a1c149831f1faa0ba40eb4293833e08c41438071035e25cc037826f10121e0c2938189033602744038c85284202ec921827fa8062c6a13dc33d066e4e8477141d780de0924371827b063e3f5414c81d684f716d40c484cf2875067e0a78011033d08c60078071101e2a72105c07104de201c6429429035d075e2e585d520761d1a0c0caf1035e060403882cf063e0c948c58b28835f053c508416789be059a0c0c07104de201c64281811e222dbc038814f26160b3a0c0c07104de204c3e4800f029e060413d416181822d320a7c97300e206bc007814f05ea0c2413788130f9220243c18161153a2c140509059032a11240939222835f06e445c414f84de204c3e481b9266e22e209fc0b50a764aea078c00701e101c60088b2080cf1bfca2d404387aa3bba008c0110086071c4b9404793420d5c4d140118022019c58f852d031204cc82680708087019c0c4801100860c940a788c30a5a011c13b932321e2503405d86310c662f2ca3088f8808f00440a788c30a5a019c0c481a1008e0cf447e90ef015a04fc42e88f5179623dc47c842506ae45f40cd414f80ce010c0088b1f0a5a3ef20a2c52d0a622d0a09fc46110b902b6236885c8087011c0a28709029e4e74318806703420cf442e8425027e02b4021865300222c7c2968189051e44bc13b94391d0250343e282632541053e03382d7027e22da0a2c903027f019c0238b2900222c7c2968189027e425c18f8e04827f010c13f8067291e2c12021c047027e0514384814f273a231c31880670342011c19e885d0022230c021800f21de4fc4236863f0c764ef446a88d90fea235a0a7c8fd00ce0684023833d10ba109400888c321de4fc423693c30d9206240a788ed1c9a248a0a7c52d001e13242428189029e500c05483bb0f021e1c64287db1e220f641ab88e8829f152447589131e22057493b4145920604fe09f814500ce0684023833d10ba1094384939d0dc6053c0d780b5051e09d40509409198a07342b08b4f081e3d7a0d7c42500ce1154a048b4e829f011c87793f10c7e18ec23693bd008e1c2403381890086053ca9e8af8829f2ea422b8b9c828b2da403381a1008e0cf442e846108da2d24a9e8c2e827f019c0d08047067a217421282752812523c58884611789019e50881bd00cd04ee21881238b7204fa090cef506da3722033c011163e019c4b9408182660192033c52d00ce003a023c081008e3fdc593411b89922dd2023c047164d01c600784c902664f72023c047023608c4038411b964e020406c8047067a38f42728b29023651a49f89071163a54f458d411b8242062419e80d91c7a13940b2811b163641c408f8b2282430b5c582411f8c1e4d340a4411b801e132484e81270a5a38b487187690f0a1e2c3f98855091e1c640c283cf24f903c61e091ba81030204593406782660c2c0334081808e01c40de8a1080f718641f9407185ce25ca033cffb094e42b2023c011163d010e008804305aa2c7a021c00f05fe00440218b1f099214b409d82af055a075c1498515054605341544043801e00447708b1e8023004402186b915e1010e021804701e2003c17f807b0022136429a8067028a04847968b1a80cf003c17f8067035e2c62033c00f00860bfc03d84d90a6a019c2b181bd084a294452785310146134c9058839023e2102033c4d920e22c8a021c00f05fe004403d80810312071c038811b00e2019c7968535276e13642b18425001e010c04082ff276604843df81230dc646845a04123a5fa053a033c01100e2003c03d8081038e062417f806702370a54056c31f212e4cba033c0810a6a004403884d90ac6003c02192fd0ca601ec0e3818905fe4ecc09081af0f7e1f0c6428815015a11f40338be0815b0bfc925917323f2) (ReplayFast.packedGroup 6 0x9e092827b012a05cc0988e1d029a05dc29e81db04ee009c9328d2305ab042c69242779b7a09dc14fceef04d60cfa0edc173026238740a6817722ca36f405081db05ea0b9c49a4277a70a398c12f830083b736f40ad8304832336a4728826b1d9d04960c88125012a09ec0d781db03962bf20edc17303b6236c0508dbd016a0a5413b929a852b236c0b98ba100aa3534149c01f2a41076e79d815b1cc600940bb91651b7a0284054826b04be235c7778e9708da067e2fc9144804b056c7318f3b02e200946de8d730169009605080a904d6009446b4125832209ec04a817300062e5c09281d9029a067c5ca41d982b60a7a092c1730006234c14a80a11c3a36f409980b5172a14dc092419184f6340c682809502e604c470e814d05fe0b540c881db0526076475783091cc60b4c133902f004e3bbc29d86af081601b20ecc177029a340c6828283063a102c0f18e6303b22ed4357849515d6183c0368eee852702540b9827b0262387417f829318790c76013802d060a36f20edc19101b20b5404a817304f604c470e814d0ca60a2475783091cc60b4c0ed8267205e3bbc1e4853b08e20fbc1f28eeb1dce35d42288d4c861305dc9c28f0104a656020c8c09502e609ec0988e1d05fe05dc0a691651b7a028449c81910d5e3bfc182ce6304d6097c77783019eae3a5a16ac09502e609ec0988e1d05fe05346818d05000631bc638853322ba1bfc63682d518d6183ca2d8eef10a64e1431587891cc614ec357862700da17e40c38e9704be067216ac003026238741808173029a13748de82d517b50c0656683011da10bfe0bb814d1e76056c731829f22ca0b4c6de826b04be3bbc74b86810c560f842fc9470853f136479d8e8508f2043408a8364852b05340ad8e631e76109426c8177000645946de80a106f609ac488890f1e5a41c49258eef0a6645ec482890b12120f9ca5a863306ee0a5a149cc3b22ba30fa13dc31502a20c6a13bc17722c9064649b915d1269057e961831a824715bca88409596420ce404a815f02460a4c0c892c3039214e40c481cb1e5a21ac4c680a11b7a049458f916b0a5a26540cd844b0f023bac64287df08aa3e4c4c8419184ee0644149427783920d120c8c1c903223cb40e581c90a7213640ad9071249605447318277024a36f4050826510fa21cc09d8876824b1364092427790f627a405080c11b7a542c6ef412382be072413b812309c655dc7968fc11d0a3d1413d829510fe0d1c4f5429583121bfc82f860f28b6382c436885110ee1b6c417863328861bea13dc4e31d0a55dc14a427792de1b0413b81cb016a545c0ad8dbd06a236840c6929c84ef062413b827b163d09de26c81cb20e20a547968f3b2496109413b83471c3e27aa13bc87d10fe21cc36586ff04ed0a564fa8e1f10f50a4e0e481cb2a2e02d40a88dbc832305440c8415f8392568a056c0ad13ea18544f14123839602d4a8b831b1b7902b6307861113c9025619c835b05fe025420c8123264e0cd40e380ac8247106421284e3000655dc742846708aa1aac0918b9911a62e4c0608fba82470624001812302be230c989890482bf0624001834718c24c4c62741238312000c62a931318cd025617f8095024604fe0e3800e8247048c1bd80b51b7a0dec05a8003027e241c48586110e52373a09fc37b016a075c13c943c824706240d08003024604fc0e389cb0526262a09fc0b50159048e86e8f3b038e4c9c056c37b062a36f204ac09500060c8a04ac09509b23a1204ac1a103120bfc0568003039a02541998b99173609e400184d91e5a492c5c88b930896048a04ac2ff027e06840c480ad0006242c48684d9039a0c5404a81651e5a0a5204ac003121a068404a815f10b904fe050831502b613642a58dbd282204fc385829f208d02b600190ef20e202b40e389c109b2262c98989c685ff06240d08003063a0c14184837d05fe18ac1c38343038e000c4c5814d03d2386a1a1c31d06fa071c0d08189063a0df417f862b00060e1c0ad8e61131627344e1834325660aac76742ff8006071c86e898b139a0bfc4e3437d80060e0c1c4430980060c240e3897486130c1400188f304ea55dc0c480030dfe382c6024305801e071c18e837d0d82003c2729351063a056c0a183051cc602846de83ed015e3bbc046946c860b0624001890d121e417c1848304871302d41bd862b1b720e1e1c3860f0c22317a1c3cc730c2a31721c1d57706fb02d41bd8dbc86b70d6c007437b80060284054890686cb12949c3926886b706f400843598c2a373a1a5c6151e350d1e0c480c101de1d9c3b491630f0613c49fb434582a20bd21a1c61526990ce619c8b62867f499c731433980e207244df41a983520f7495943379f9e44fa19ac4190a7206240d0800313161aacad081cd138e07a44e0846f00ca270a199c1c711a50c9600181c711e50c8e5be818900060c8c58f4295852a2412191d28116650c868808b6e84f70bfc13d430b8b72445a184c5350a6604a418f882104fe214c0939036860b267c0e388e685ff503c3a642f58d5606420d7c173035d0b9e1828ed085af0b5c450805912090b5e02a80531591057e2338455120a057c48442d585da3b420d7c1af163d0b3e09985c0853b10c426a86d105390abe0018b2e855b000c47942a988561c5a14ec63306ee13da14cce1d22f6)) (q (ReplayFast.packedGroup 6 0x377a053ceef03e23abc23380a71dda3bbc0f88eaf0cc6000c73980af04020b341209581081e03d406c8d4f1bbd090605381f1048202ba166c0a703e2091c05741f19dde02bc1668dbd03e208dc22841f1859a36f473980a71dda3bbc057834303e23bb477786611dd6194c08a828e83e33b446a68201014202a40f88eeb06ca04542474365850e0ab21a1c457059b029c77780af059a041c11b801f1e925302166ceed0af639cc10082cd00523edc6ef82f5216e19543308ef11dd600d47c542f59a9a52d41c895291dd50b367768e731cc60b3432a83891de10b360eb857b04020a1c05a83c9006a3bc42f78364814f3bbc0538eaf08ce3bbc0538eaf059a19641a18ef0859b02bc16685dd03ad0b3677780a71d5e119c0538eaf1dde02bc10083950ca619643328ef11dd616841668ee70eea08ec6a68f5b070a10ec6ef82f52b0110ee00c85811d5a1d5c3e6861106b90e567578e731dde0a946ef87752b020b6607b840e854b000c10082671cc608ec6a6825d01be3a5c14087af0e96508c7e48ef0814f3bbc05782391cc6029c11ec26b1b79029e73980af014e194c11e80f9051d08f611c8e63047a353400b8eef0b0608046ef82611d2e3f241528ef0814f027473980af047a353401c826d0006029c6ef80f905b210ec24780b50a4e0e543b78c53086e114c63142d9811203e411e8d4d04723bbc100868323aa4594995802b05b1029e0578e731dde08040eb86830cf23bac0538ef0892b02ac44244919ee6508a207c08d2469102e1ab890487570284463439f8ebe1d5216cc40b073e0eac207838d05b2392c00a448f8006242a057c0af0eea122e7578eef2b0211de1348dbd24124bfa233c2691b7911961338e62887b10f405a40af815e11946de8eef04c64b8c74b4465815e115e6de8eef08a309ac73142119b0636a41088d16880702643268fc5229e100a103c50b1ef902be05782071f923bbc778828d01f2043c6ef8eeb0132100432b841f169d10f629f8d22840f081c07c810f020e3bbc7398e971bbe3bac6a682611cc64c043018eed0af6085433094b5216d10ee0018c6a840f0a34057c43b1f9239cc7788003015e03e408782891bbe3bac04c8401083e2cb2057cfc91de23bbc04680b5246a02bc1e48e630056007c2c18ee71a9a081c1848eed0d060d7c775443ba9864c047398eed000610ec08382891a9a0cd454f443b8c063b9c9808eed1dde02d491a83c9006a47c43428d4d08d252e2024c0491c8510c66698cee884f512491d44158b5a3afc97481fb06561b8c02587410a2e17ec61044118bf61922207cdf71bd6098470d440b9d123b3c1308e50880716ac20e4205840a34cc7364205840a081c7178e50840b34ac1028d4287c345b4a7a43dd914a2b4402a896285cf256c173886887570eac772439f873e3ba21ecc75910490f1e7bc93390ad6079a0fbc1f903ee15ac00281e6878b180439f43c38c021d0a1dad40114450eae72e82611d210e7e74982611cbd095e26c8414819717fc7a380cb04ad0bc61cf82f0874f16842d486fa83c7078c35881e6874344bc7b4439f81d603946da4213842635240718d2087373c14257924a872f12dc289873e868b46ac1d28f3a85e3345c0748d52814f17bc05342b580aa2b5a109c0eb01be376a01ac035066a353495f8212806b0e24731857b006a353408392bf046e39cc3018ee7051a194c33d8eeb071642dc1a240358712398c1e480351ce60ad477581f11da10ad61e483e9040747c477341f18072167417883911032206c40f8f770f9a1d6c0f89465002a0b247738e1d1d8e0ad488c4035809e16b41158ebf03f6180c6ef80351dce52d4a3280190f9e1d7402e80d901c2080c14643959dde4c0473183899f9251b21c1c59b1a9a0f241f683ef1dd63b9ca5a865b0afa170ca32437d82321e8c19992c482331d2408c8f631d8d0d7e2c2801d040e00e41c68f0f247d0aae01b80e1018d00ee01d85830bde0f2491f87a306be3b9c15583e90cae3baa1afc7cd0b3e00741af88010f32123434882a3207d0d9618482ab87d20d9477580a71bbd0a963cc82a31da20a941558ec71ece38721b2c02b1f6d0c266a683091dcd0d1607a8dde86873f24ac042c581d60f241f792cb1dce08041c682c51dda46dc768817524ce3872162c019040208bc7688e73007201743aa87571eee1f341ae856503e20b1416491131d8d0c26a5a946528a20c2219fd1ab0d72446205bc5932a563bc405b802925964c047c58e971f6e08041158eed1dd617c46ef8e730cb6029a19ccf590c5d084e73982131da10cd61148ed086670844768422384463b42191c6671a9d0c766a68ee7296a00642be8ead250a4af2184c65525550bfe2c98d26810b021404182ff1d2d0c162c8919486033ed49658d2485ff3d646ef42f588263d1a021cee7008636f2173c8bd00b2226a14fc14d03d2387214cc25f1b790a56297913c84ef298c3068a6a83b70284054892a835f15bc2ba8626833b000c298853318bd04eea0e8c5e812b14b49bc87f90fe61e2c4278fe50339009e2999262804b0094013827b012a06bc0ec8afc804b009c092827b012a05cc0128127029a05dc8b28dbd014202a414f88db11c6235c9c286211e763cb473188dd08aa0a6446a82650d56236409d88de804b06bc01288db014236f405a929b0529) (ReplayFast.packedGroup 6 0x834001801f1bbe0904776858700323bc4a1181dd0f4e3bac3ad82f50bce35a41f682c59a5e524416942419d5e3534106801f27be1e9c3ad8301011b35346de82d32946180ca5a4019803e17cc2c381ad1f1a168432585f31e663f8c80c40159ce63534100808d00320a0c00a8eed04823bc41e38dbd01420eac16284138cb63baa1e3c01f072f0e0c05a42c59a9a007c3d080a9296a0f9c45f42419a9a023400c80151dda007c14182011ce60b147758241072b0f241c88039003e1f2c8f887a71dce1d6c1f792a51b790b16a79885b08264124a098f80802b007c7ac8e970506080473980391a0608e47688e63058a3bc4962825f0f4e36f43ad8089016a45941f783ed1c3a3b9c775838d00290b162c3952b193616841e9853f20921c247c090a3282a3fc200cc08d040235347398003003e3abc94980191dd608fe0ee80d71de10776075810c81af3abc00f914f233a3494162862e803302347398d4d048e3abc1008039003e034477894230f4e1d6c080801907da0ce200cc483070a0e94773801900ba03949938dbc81a317cc2099196811b353400f8ddf01a20a0c06b808d1dd603840ee823f1dda0d0e1c88241118a231c45e84351e662302120ceeb1a9a007ca9580b50b2236f477383b11ded07767758ddf1de2100446288c71182111c79888bc811b035c06882831ce6353400f808d1dda077412180f683bb353473980d10506035c0468eed003e090ca958593048902366ef82010072007c2c382391da2398c00b823f1de2023496283ed07ce1e8c3d38dbd1dce1e6c3ad80db0b0a077466f805a847f161ca9585a128a63e0206bc0d10506377c6a6823f1dd6038406b8eed07c245b41c8891b123231ec21a90651229035e141826d003e181c2da85e101ad08fe00f858f1da203441418ddf040239cc6a6823f1dda09149338e1d02ea0904046824387920f9c10142419dda353400f952b04820f241f38dbd1dce036c8db423f850609b400f86070b6a17841a18dbd01b6035e46288c7117a149c99040d19bbe08047398d4d0006007c757929301be035c775810d1de217cc1918eed0b42192c06885e31e6618a2068c0031a9a39cc1008eaf01be043477883231dda168400f85f3047e034431782c51ce9043632f849081af377c7398eaf1a9a037c00f92930402035c08682431de2508c3d3875b05ea4e5c6b483ed1f5a18ba17ac385074a3ab400c8ee6848710942f983d30b42178c3258f3308be406446488c5222200bc26788b7063e44a424a410d9d5e035c00f85cf0bc208fc068862f021a0d0a0fbc3ed1ce9035e7398eaf1a9a037c100801f1dda090c0878dbd0c5e1e8475183e7296903462fc8fe3246101161158f790b6215c42c981e7000e3afc02280d70c4e18b414486810d8e034206bc22b256a07dc7bc85af0b26079c06b80070c063e9c02282f5072a0a2434083c701a20ec435c816d0376190427685111d350e5607f828c871317cc2d6864906563e1a05cc5f301710c262b5830886cb163c830902c83fb169c7dc85870bce139c2f9908d243e41840fe434387da120a184c5710c59029e1cb854f2892109c05381f90a16146c2b5806c85eb1ab471a40a7814e41f2178c5ad0be619249748f812222105422c862a847b08f468b42d98a9e19cc33885ad037e48849ab873d268a07fc2c9822d000a002c006903b022e064c2448f9e859b4ef490742a59ca65192133d41103250986165897084830fb4a598591233908f669c825f1a5507c60059240836b161c2ee9490821f091c965410985e234ec6cc80e71d5503de2c7808d8c5217dc23f40359e2a02d200fc0351dde03dc00f8f6f1d5e02347e48466811b3bbc00f8035011a08bc77680f71ede3abc331822d1a9a1a1c08783530212377c057846682130c7c06f8b5d118e02ac0e28109143d043e00f8035011a08bc7768eef01ee3dbc3438eaf0cc6075a046c01f01ee00d40468eee8213433c4c0408d9ede11dc757401f9cc63bbc00f82671d5d007e731808d1dde03dc00f8fc90479007e01a82331dda080407b8eef003e0a0c0f8401f806a08cc7768eef040203dc084823d1de21954001801f013203e40878ddf1dd6107c2008c628213080414381f0811b00d407b931101ee398c7778ef1036a04240468eed0caa2aa414481f1803e08f2046c03501ee3bbc6828d0325f602347b58048811b023411e41b580062a7c084ce63021200d207bc035036a07c2057c0f7015d07c60f894c2843b012497d41f19dde3a5c13193691b790426768821d043e04220dad4c304565602084ceed25ba353207ac693268d02be02281b51cad012e00c80131b6501262d392db00960122053c6e32a8d0236119828925b600ee002951e806b02bc77780351d5e00ec2338e731dde02341008e731d5e3bb433180a71bbe03d412340a78006353c06f80e31a9a0424775408d811a3abc77780a70cb2193c77840a79d5e0a946ef82d908c900eeac08035814e3bbc057803b1dda00d474b81f10caa4b0477841f184020a0c00f8dbd050a0eaa00fc57b1f9202d47a48ef1079200ac00f8308806b39cc14181f10caa3bc401a82631b7900d601a80b483e315ec141820104c2098c7318dbd046e00a417a91d5216e377a01dc0a7015e0a0c7398eef040208e473182611d2e08f47778fc9016a10f4778932b0076))) (q (q (ReplayFast.packedGroup 6 0x1d6c3b182f51f5a007c74b862f010e0fb40f74013803e17cc12885a1003e17cc757862f1a4a0b3464d40019a9a007c00a800100260a2433a8681050a19fc7788eeb1dda0e44025802d1eb2011474b8e6304be0e5c6de402d9de2377c07084010059012e000801f002619fc77683351a9900b645190b3114d004e0008015003e020c7d68e9700260114731828d01f20a62009c0011a9a007c6ef808d003e3eb474b80131a9a00b419a8eec805b020c00a8d051a06007c2c3821c8027353400a80010106377c0588ef1005a3bb401b80131dd60e440c783d90481004e04180011a9a00546ef80b11de200b4776801f01f636f400980af0152029c5568aa915461164552402d806e007c2c3951d070a3eb474b8087005a3bac2008241073e0aaa016c087070a007c2c3803701f60e946de804b29461d5c12f8e630232079c0168e1c8163020c0008015003e0bc414640838002007c0418f591d2e00541158e6304663bb4141820101623bc41e382988163020c00a8001003e3e1c05c91112a59020e0008d4d003e377c041808d81c2036c77580fb1b79020e6a68015000208ac731801704663bb4141820101063bc404680af9a9a377c01b801f01ee0f241f38ee7296a0a92046c413118d020e000801504663bb41158e630506353400f80b907423a5c01883431dd500c600f801981f60a62000c0151a9a007c7578019000200c410c82271cc63bb496585a70ce219f46de8ef11dd6042404183391bbd020e96585930ca600dc0418401018e1d943f6862f015206d422783850bd100c600080191d5e00546a6801f0062377c0158ebf10f21a34080889a8063000400c86531d5e3534001801f01be00c477882810f5e1eb43ac875f015e3bb418e94810c06398c00b8ead018a0232057c037003e161c33e8eeb080209040638385071a020c7738dbd07de4652018c0df006e194c001801f0ce619c47758eed072202c4120402b81b203940758dbd29ae3baa000c00100323abc00a801f015e4882000c2010032194c75780151a9a000c00f8ddf01be00ac77680011de21a3418e83e70502043c3d787590062398c00b82651d5a36f4062c385060900c62fc859107ce00c48d5925f0d7218b2000cddf1d5e037c0158eed0402194c001801f0ce63bac1c880011d2e3ed46de94a301631d6c3d882808003377c75780df00563bb400f86731dd60e4401b82010ca6000c04382810f5e1eb440e87590ebe1714a518ead0002031c06284d7025e0ffc8ee865105b2231200cceaf002a353400f80191dda089c05880d701763afc778865d15d2077445680e501d636f40818eea83bb06fc0e28a0912d20554268913a835b3db400f40b19d5e353400c8eed002a007c06b81ad1de202c4775839101d619742cd822700060a045ae8b3b0f5e1eb41d8881d0eb2200c95e80010ace18e489b8429163e0d845a240b1803e005406b81ad1de23abc6a680191dda089c0ee80d901ca36f40448383016200a412441dd9d5e007c0d68ef10cba040446341ad87120d4a06bceaf1a9a006477682270006377c06f80d71de2166c32e831d05021ebc3d6881d100606b47758391080234d495e41ad803e16441f38f6d021f3abc993862e81af3abc6a68ddf01be00647768015003e17cc2d680490c963bac3338391118e2cec08b8d5f076101262d6801f0be619241d08eaf003e18bc0fb8d2480333abc6a68223002a006402480d71d5e005400f8353015f02bc19c40d79d5e3bc4775865f003e161c2d38ddf080200ac5718f310bcd012600f85870056043c1f692cb0c5217e4692402b803e08bc6928fb505a500666828d03003e0064117835307a60cac7b48d248033161c02481fc802b353400f8e73002a006414486750d020a1433f8ef11dd63bb410a80d71bbe3d6474b8203005636f206bc0e11135006600a86531ce63534001801f1d5e083400c8eed01ae3bc434694231eee1eb414080e51b7a040e1c1932681af39cc6a680151d5e0064776820d0ca6000c00f86731dd603ac6a780d71bbd00661068003003e19c433e8ef103ba3baa00ace73002a00640d681031dd9080e12f8e630152180c10141039a9a0b140818eeb042a0e545548aa708822a8a162cd4d042a00e46ef80851dd603841c882412a4e1d52042c01f01f636f40428d4d01b6085401c801f0f961e843d38385296a1d8c1f381ef818e0ffc23d41ad803200546a68e730072007c2c381ef1eb23a5c0d68ef102063bac0158dbd010a004c12f8e6303ce00b41be8e1c8057007c07c92cb1f6e02d4731802b07920d7c773410382060a320d6c01f0b0e06b41e9906f242907be00f8587003200547398d4d1bbe07bc77882c51dd60ccc20080e10072007c96287a70eb61d8c12080c7071a021c0428ee71d2e52ec6de42c58666007c07d8dbd01b6021401c92c50f4e1d6c3b194a3018e0e141ff8115090107be00f8587003200547c681ef1e6654aa0f7c5a11f0103ee1f68f8a81a3007c3aa87571eee1f340f7856506ba0f24a954019802a39cc6a68003003e3abc106801901a23bc4a1181dd0f523bac40282c51dda03ec2bc8591296a4af2162c01f0b0e03ee00f80fb021f0b1400f40d19ce6005400c8d4d1d5e007c06880d7a29e3494087862e81a3007c2c380d101ae3baa120c01f254a01746de80172596398a00ccd4d1d5e) (ReplayFast.packedGroup 6 0x21e1a8834d010d01a613d8209163e014c18981c3137a01a4042c94f1c3e27b2034cf2d0a5a26f40348f45128e0304044814880d33cb42368351010a10cc4a380c102921e043c592af234e21549e2405380a623240298209038605445b5866b14b60554a41853329c1014e1048053038614dc79680d71e7611b41a88151069a01a405880e901fa1d043a191250dc21b7478c91fd09f645ec07a824925e22044441947d113903a679d846d118e031c79d842509b23cb441c87d1117a16e415f91168163054446540698412035c058806902a20d4479d846d018a2d3a034c0b10412035c0a883511e7611b40e18f2d00d2031605082790c1e3684936929080d3287c0348c14816308240a88b530412035c1a6815106a23cec2368425090e135c02981c30a6e3cb42a580b101fa1d043a191250dba18c49c491fd024e05dc8bd94ad0a3a0ee43bf934726f629dc5498a491416055c3eb40b182a20d4479d846d1e5a02c40628127014235cc69f82bd26f609c413c8aec81af082402981c3163e035c074802f063e175c44540e98412014c06b8b1f038620d4aac889681af2c7c06b80e79dc24b0a06bc0d7163e20d461640c5814206543c287870c3a1db406240d7963e070c7968351069a021c09980a1032a1e143c3861d0fe61db487c80c5988610e46be80ef018229da043c5371e5a41c423684b101ad014e1048151010e08240298cab195224c437f80c51e7611b40e18ca3150a062470540c5810e014c4988f2d190e01541048b1f016e070c54240b7831205540624053810e082479680b71e7611b447f81c301ce19ac0298a9902923f349b2405380a63102073cc91152e32cc65a818902aa079205bc08711fe08240438b1f038619ac71b8781190a4d9451040878412054405b88f9016e082407381c31e7611b42128f2d185a303c6148a530b72021a073cb1f185a04cc296811b185d02de45c82091e5a039407380690866070c5918e411afa2a6c3e8861d0f0620b405b40e781ca3cb40738c151e76109460c8c1b0c661bfc70840e781ca3cb458f8c1b18321fc460a40e5a0e2136458f80df8266037c3c284f281bf1fcc31e406986ee10cc2a284d702aa0304034816310b21bacab340d78e821d1428b870f0c7e18641b840d1a32255eca5785d0808301041724037912e2a2c53b8a7f150e13240528036819b132c09995530329032629981330d662d0c0be88c2818f183c06140c5899638dc09995528173000c53340918006298203cc003120900fe7f3848700fe01e48cd803f012102de0a481f30cdd014e47f806710a220bc42987890292014c54240b180fe152c24384d90d76050403c803f271a0af48cd40af8c1e36b2053c9cf139a270c15489c4812b06244298789033204cc3598c00811b18dc4d440898f021e2c8d3949c810f05249e7866e810b21cc041c9df1c3e252a02dcb0700b5017669b90f880b74b5451e40598a6605f447940538c6610e439040518c1a0a52025c5710ae61c4a024cb35008b04cc01840378a520d02018c4c9005b14ac5ba402b81c603a4685401f81ce356200cc1330129005e00b805300ae276a00bc91d00b221f200acad512d5004e00a801300020a2a00ac01300023534001801f002a036400b8ddf003200ac7758c5301ce0ec46de83ef255900ae009801f002a03ec02840199a9a004c00a80171bbe0364000800300323bac62980e71b7a07540e981b1011245947a140198472398c6a680171bbe007c7ac80191d2d005e046801e802b00540098001274d005600980011a9a000c6ef80151ce608cc776802b1de2005c775865b0722100462a8f3118c5005e0158013002a39cc1198eed0456398c6a6801704020454057402b8026005473982331dda08ac7318d4d002e377c01b8201003e17cc2d680b90c960ffc1d08e97010e00ac775839100ba4bcc3aa402b8062004a00ac201002a3bb46ef80131a9a00ac77583910b3a00dc00f8c950f420e543d38dbd016e1d6c731801700b900ae6ef8085002500566a68ddf006e080400980010472398c00b802b1dd600547788401248e1e9c3ad876300b603240b986a2802b377c00f801500563bac6a680130472398c00b801f0b0e00dc100825f1b7a54ac1f78ee7071a034402e402b802608e4731801f01f636f412f80159f5a3a5a009c0131d5e00046a68003002a3bb41138a9e802b004c00f8587002a340c682821c802b35347578e73041a00040018a9f00273abc6a6801f0056004c00f8f59005a00547758eaf1dda199c00080031a9a0e4462a83b1121631ac009801f008a318c2148c5d07de18ba022ceeb1d5e3bb433380030722315406684e922fe29a2016c013003e00b41178f591a4900b600f8587002a3bac00982011d5e3534001823f1ce50056009800102020ab2009ceaf00023534001801f1bbe037c0098eed002a3bac333839118d6242c62a811707620fbc10d8c5d06f24d3a00ac0131dda3abc6a68ddf01be0804001801f002a3bc432e831d050216441f387ad0f5606b474b85f1010e093200ac04900263bb47578d4d1bbe037c1008003003e39cc9498d4f064619747758ef104864672009c2011d5e000400180131de20054117802d1dd6197c598402d803e34942fc858705a60fb431440159d5e377c778801f1a9a037c01b80031ce6491c08687a71dd6)) (q (ReplayFast.packedGroup 6 0x18e05280630146036401e801b001e138c02981c901660624a9e954f21c61e1c3b680b101922c7c79d85350d660c5c1838461134a46f412b89651a1a383a064d0e30f0a1fcc41840b3801e0724018894701630294031801b059e01c2052c27b001e072403180a3007a006c3598b1f206a26ba031c063012b006c038800f0392014c4d880658062014c02a80b714a1018e01e800f00a6018c0e489d080c7016401e8053190214cc0188a6f0036409458f8f3b0d6611845ce8c7902623ac202cc151001d00f601e8065001e072c02981c902a2049201ec03d001e054403181cb0036014c2a980591202014401280c910a61e249844059807a019400781cb11f900f6007806300ca072c00d84e300a6028c02c93b71e6a541c1bc845b0a6a02ec04a8e3f163e04cc0ca87850f0e1fcc3b682e106aa4eac1d6804f007a178407692d1079e35b202cc0630a6201640be8063001e05440188a5d2a7a30b202cc0630146003c0a8853100ca00c400d80a501620624a9e805923f6039c571842d176102c6018806514b101c60388b1e814b3294a9e8a92812b163c99e407983120cda031c01b00c601c6359827a80c7003c58f805b8396014c06f88f680af014c5a440318386003a008c0ad1b9d003e00d800f0d5a09ea007c07104f600c40e3801b001e00c40de801100a6067405280b300ae016c02cc18903361e043c58c8510aa3c2c0584057800629ac446817d14d100463598053038e1ed402c80570022016c37f8189090a151c00180950da20574193954f1e1601e43c78791098e1c9403184a912120ee41ba81aa812b000c4738bd3014654f41ab843f17ae1184090405b8312000c487954f17bd015e2428547033a000c4838c4d18be2f5453184c70dfe1b44785815d03120c9c06a878f080a0dd43fe829118b500c600780030036014c02b803100b627344a4899f13862724839805080b7006c00780570006016c3598094814b000c53181890275025605c8c6922022f6202dc00f00ae000c02d80e88063000c271805321be4374284809508f21ed401889cd1292267c4e189c1138e1bfc0c48f0b098e121496c878f01aa18c4392837508362712018c003006202e46288bd902aa3c2c26a80a50f222b2c83182f7271d00c60018133020600c40ab923d012215a417b80a5140900c60018a3d00622f4a081c00317aa48f45314095a1ba000c0298059012a25244cf88712aae270a02cc0030172230c5a1955717b1015e02b81c1000626b40298059003502ce00180a311e502c60288b1080af014c0ce80030036138c0e086b300ca02c44e089c710e2270c1ab84c7014610fc02b85dd0d621bec8f389c508c2069a02bc9c1138621c421f89c7098e0d5c03f896100ae400c4e284611a360db46a840b18d660704157809580a618f43fc878b02660dec0ca400f8036138c36d86fb05660afc007816521f60b9411a8992801f000c4ba800f00a6067404a8003099655640998b7514d5025600d86b30172000c6348053033a02547e9400f8382006c159800300a602c4007805981661acc001810318d201646334103906a09d2059c6b30006317c41a8b4281631b6c0b682e509c61bec2da86b30a964924ab5807f1fc24b6c28380b30ac6118434180b105ae162c4e089c300c22712058ccb7285a32ea052c4790bba0a1c9029568810f02941ac40658f6a006a024c0a90695006e02481cb0036040c47f4049803608c2018c18900c9006e2a9802500360c4c08180530062021c02480a78d722c7a024c5391f2a071c0018975015204cc0018ec317f500c618982ac8037006c0e580710036072c00d8553004a01240188003163e3cec15e847508f2044c08a821726f62ada043c003165500c60188133027d0126365801b0006014c62f804918d23cec23a847908c607040e38c5718e6029c058810d010d012600d81c7000601244e6401b8206240c0298553004a043c05a81030232230c1a68bcb00350466081810f023200c408dc1330235049631580b5015a545c6e7411b839221ba08cc1031195043e0018103117504360aa82dc8207040c13d41098146006e159853500a60af415184d91e7612346d38dbf1b5e35fc16382bf0d7605c46b7836f003604f40ba8d1c8207082415e83510142014c06c80b51afe368412c929d1f66364a080d13f01763cd207cc18313a903de2a9802481eb000c595805380a607240e382ad0006014c272924b03922ffc02981c90a6e13948388563084a075c1a3800300a606f40e48a1281af5564526405381ae014a074c5d71425035e0e582088163000c6324087800629aa029c53700a6138cabb856304120d440a880b1010e21a2058c05304120d3490981510aa602c40928f2d2aee14dc27181c302a223d42b18425249623f406b80e78d66556458f40d79132224c44b86330dfe0ddc299860f053a0a5c82288888163014c104834d242605442a981250162015429b84e302a20d440e185632aee039c06b80c514b9039e02a8a5901af02dc0b740b182a2070c7968553024a02263598b1f2ab2293a029c20900a6492c2578f4b0a6e11540e18f3b077a3cb4034d33905f646ea029c053137601a4029886880d3014c104806902a20d4479d846d010f260c06289b880d3082458f806901ce1b02034c20900d2070c0298313137a021c4a3811f1371) (ReplayFast.packedGroup 6 0xfb402b8059089a3ad202cc00f16bd015e00788351d523ad458f82f9089611340b48be305664622029c27919ed00c600d803111fa3104299803f00934fac404878327ee14047f5403f801e30e201ecdaf1d5209a476d403186a200f4018886e807b00f43078351006223fc76d805d163e05a41498d5502ea0afc713403d8c1e0d341a88eb91b9e096c02b8e988037308c00d8c1e80430be48c290e48037003c0e783510c5602d4008860f1b1224a443a937711d50046a24898f2311003e10480112196003a008c2090396004200cc5bd00c1004610481510412072400782090386006c029854b0022121c79d84d90a6a0d3400c80fd0e821d0c25d86dd23fa05dc010840d295a1472010c177090e11f41b1851d023a00847c791e10d7d006600d801100a602d400c803d11fa08241a68108807b006405480190c22014c05a801b0c56373a00cc053041202d400d862b002214d415e835109b23cec0e1854b007a006422d803f26f617ac0248c9d18fe2b74a89895f0b7a372a024c01b00a631f402c89e310ea01244f2405980a6082405a801b0c560af41a88059124e24ac452830d015d016602980b50036016456d80a1061a36aa02cc053041202d41a8804903b609e46ce404984120d4479d801b018900f6315889114fe29f4018c60f00b1006600d8053041218ac00883511e761094018801913c621d40568058806324a464e8347192d0066007801b04120d341598053016a14d479d847d0066006431582bd06a200c4493892b11d60be405740318036014c60f820906a23cec212801b00a603141a38c988033512489286e305c60b7c28b851b1e4a4b04a57809a80231b0458f8053007a00c4008804900310046029801b016a0042024c14500c604cc03c80bb1e6a20d459e4031807a014c10480b5003618ac0e180310032255c04388648033006c10481c3163e296401e8053016a18ac1a8937d0152225c00c8894806300f400d80530c562c7c018805b009226ea02dc053003611f40c480b5163e38dc3c287f307a20b82018c03d00a602d400d862b0062004631580a9002100c6270818900a602d458f800f0bae04cc05b8e37063e013c3c087850fe60b841aa805b0e821d0c25b84bb075e157c104854b258e0d440bd80a9057600c202dc1890a922c7c2428053028a1bf428183cb079a373a01ec209163e014c0e18a51031226c405b8e37009e1e143f982e106aa00f49d58070807b082458f80530036070c01e8a511362062471b87850fe60b841aa80b7009e0514099807900ca016c212892f01c20ec4494892b11d616d40d24071831204cc71b878520c61fcc17080711266424c494407182aa41b459c40658412003c892850b0656014c00d81c3163e00f452880b50c56019423e892f0ac60d449ba805b056235ea032c4e10ac6109402d8875068e278202dc1891c6e1e143f9805b125243e4495405b83120d1c0508c991e7e325a01ec9e3106a327a01bc003129229a405c8a6507ae0242018cc311ac5006e018815100360c6a018c315003701c400d8031006e016c00793f11376071c5a8953d11fd006e03880370036070c52d4031807a2c7caac8071006e006c01e8b1f0386016c3358031010229d201bc01b007a2c7c189805b001e014c0188037039202a49f8897702fe25ea024c0a9137a019443b89d3087e0122032c17f2a7a21ca01bc0370312018c8498b3c807b006c189803d001d00de0e193f1039612340b986e90152006401b401b86321ae458f8319001e43bc032805b015214c49f8800306b606840c4801b09ca071c875842503361e1c3ed8bff2a7a102c3f3406580b6000c0078173063243bc00d86b903822c7c4798003059e2fea02dc0f500ca2c7c02d8053039226c2032c0f5001e019438a803d80a63cec15e932706a20d3401e40718ef2003a032c0f500a60c4c5a3405984f23ae201bc957112e29dc54b8055006d015e96083c2807b00f43a183c31e3a1c44316817a807b19cc960817a8063421c285800f08e613841a8834d0e821f5425d85d32749006e29c90df096243b2007c27b0062003c0e581c9007a006c02986b3163e4a1c02b8f511d85015e018800f0396072401e805313ce01944964031801e072c0e4803d00b200c400d805700e2022404a8903031214c4051953d21c61e043c3878b190a1f6c42a80a50162111430691ca816327dc6478101194d02964fd8c93020232b204ac531039607244ac889915362a5451c80a3088a183409881a8811314c427187b514f2277c4908ba7031254f42168c8915b211843ff407180ae003c1a881cb039200f402c80310036014c05a80710c560224622937d01ce2202044c899153618541ef8a9480e31ed460d405780ae00f601e827a80c70624040403d801e006c3598b1f007a01c403180310392072c054808903120254040886e812b039c4394089911e09f4432407180a6018c00781cb11ed018e13d8089012a062487187870fb601c421f80a300c6016400d800f00a61acc58f8357059e0f6c0e480ac812b0224038806304f6003c1a881c901b20164018801b00a61acc05a862b163e4df4167895481130254038c063007a0164018801b001e072403880a50312438c3c588550162022413d40b193ba01444ec40a58a6229cc0be8a7680e300f4018801b00a629bc4e8902500e1)))) (q (q (q (ReplayFast.packedGroup 6 0x474c4ce405d937e1bfc2938f391362402c26e94851e2610dc4d78139136500ce0198af080b706fc10440558efa20243c18827188500ce0198208807f4b8c6974033806600fc0558285019100fe018855300aa06fc196803f00b61df4405906300ba025407785d91b2e2aca077cbcd2a962b0a02ec89f29be239202dced100023b8c96f82611ce5015602a89730efa202c8319131153a552c5824055806625cc2a980550efa202c40a84d1164a2a7459486cb061a1bc202ac031249206fc08c403380662c8a01fc32d0ba2546cabd4033806644c4226832d005e381c405881320c61dc402e805b007e028413c80f300aa03bc05080d9179e306417c907f163e1a749c140ef90261dc407780bb2af5016e019913100b60cb40178c47007e44c202ec32d005e017202dc32d00621b5c359927f06a62c7c28d826d098a016c05d81b709660bac90a86fa823301fc00040f989be03e2087c08b04cd043601481e282130e4c81140a784d2029a081c0311f3504060189330811b524c04640f58a6a095a076c03102bd03a6018827a81cf003c0ec40d5868a1dca068c03126ad0336018818c819300c41a940c7806248ca062c6b90495030e018959a8173003c8b540b380620c6a058c0311d4d02be0188d04815b0a8c704406b828601aa053ce7d05f901e636c90d080230044161404d80621eca01cc0390f3900ce591807912e606fc8818b29009a1ba4019404d8efa202c8318b0520fe029a019c0ab0efa204c3b888090f06149c0b68b250d96513445c8a9d014209e42268f0901e602ec02a81b7163214340c3804d29ee0edc0198b1e814b17841f04079837e01e204ac6b3029d01e603c8981188613449b1807080f301e4593877d1012402401f8067120501e6434805d807e26f202dc52701421134ab64031800600441898b1680232c9c0078b210006004402e8b37002201e402e8a5f00b606240188c4900c20202018c01100f2017452f818900621acc61b809512060d44050930f086e10942248c2f18360a6c1b29026812b071402d4091800629b202dc05d00f200444df8a5f00b60cf48bf405b80ba004403c8a5f012231249f588090f0614940188c0b012a240c14481890336027415e805a81230174008807901ce297a02ec09100f2029418c805d0dfe071470f8feb11fd029637f8feb14b61acc58f84c500e1026e0c4806081231bfc0488972812b00c400880950092312204ac0a10a4a02545e8815702de02840f680cd184a013c02a81971835025692486b3183630dc966882280f301e40088b2880f3000c58b81bb00f21bfc048c4d100e101e602e86ff1fd626ea02ec6b31a0e2c7a02dc0571f5a4a747468e6480af124c2a687ea806300c402b4059800631da018cb27164600c403c805a8063000c02d805d0dfe14940188059007e021e0e288fe80bb1bfc292805900ba26ea02dc05b0022311202dc0030022016a00dc01b010d016e02d8b37007e020202dc9bf00b61df203cc6ff0d6601e458f40878a4a311452f803f1206021c044c1c5137d006e622860f007e240c0dc801b137d021e0c4928f10121e0c71b816e81030714481405d8efa3cdc0334031980a00442928b370dfe183c0188b328023000c0078b21162e01740088847162e01743598b271646183c38c9001163d01e6290860f28be2dda038c525075101969608e0c8023015c18c80110d66018e58f913712e50176593805d164900fe299803e80bb004402e8063037e2842031c00f0376222c0248a5680c314cc96493ea80bb004402e81c50ca60624299800f00c2018c40b88090f06059a031c18911f62f240a4815d0f02321488a81a323f20c7c05d81612332309a030c2b30449017600881c5031214cc02e881710121e0c80493f727e623f202ec00f11f6047c61c405b818e2022008c01112e501663078031a8be4faa008cb270022015c0188835163e0d340a34031964a0d440df803127d6202480493f314b100c69f5880920121e0c299818903361c6404e860704d60af47324011802200c44dd4011802200c462388c90152003c5af84431e0e20243c187d921c613fc7bd4031802200c4480800f11f6014e9f586d5101100c6593861500ae110c722401180ba21bc02e8011136226ec018800f06a20d340e7805b00b226f429393eb100e20243ef878327ee26bc4d984ff28ae4c7405d805280bb004402e834d12021f5441a86bb163d017600880571636003c1a8834d039e016459285270142012460c84491e260154404880b10261e0c8318771230249e40b68bce80b7190c4c3921c80b3368c3ea4057801e2c82024c533009100fe70388090f0640246c84031801e26da010c17520ea3f7a00dc0570ef9004600781cf069a006c0188021002226f44808607014209e401f852709a21134ab68c47017634a4029c63107d500fe0078b60804300c46214011937a240400781cf06a2028413c80110a4e1344226956d0aae311c05d880b2af6205475c8021179d004613c800f039e0d4465780111d520be45fa944901a23f0c2e8957b1f06105c285920106d24752008c00f0022363c17c8bf48063006c018805311fa2d943038533007e4fac4048783201252ac9fb4053801e073c1a8805310de09e41a8800f018a3ad4226897e80a7014c47f8607001e23149f5805781862022029c27900a6) (ReplayFast.packedGroup 6 0x449403186af294a1a841a6802703163b4409387a4804f47cc5c14021964e028c03184dd025e0624024801b0a4e008403880c100ba5554013809b00d6306a04dc4cd02ad01c61908b8e8043028c03184dd025e0624024801b01b214ec2a99249237a1a841b3809b0182009c4df8ac702860084000934929b9009e0c485270dfe518c01380711092214c24f8c85209e51cc0d140a3964e026c097801b00c6031c051929b024e471c797878b1012215470394631889028e0c485270146311460d8bd1089a381c266815d1012202c89d87832012187405f80bd238e066c09381370256036c986835500e21c641ce87010e06182c2db40a38dfe44040518bc0818f04bc03180c701924a6c0938fa303160c7c80340c996521bfc0518b18818f04bc0c4809b00360304024852700aa26fc70386ff2015026e0248af0810f01ec6038a2880932c9c00d808701360122043c0630d662c92024c06300f61acc0248a5a80cf26fc880899c8043059436d91bd069a401c9b38fa32692061200dc139164e25cc00d8021240e019c578812f219e0c7c0318147219e01ec945837317a101ce1868a9c80cf006c4b9818112e6006c010812f1172433c18f8031102e201c642913f017605544059063099e018c144810901a22c645948189102e20248048783100e40a48ad8631244e11c42938b1d085e0322010cb2700e6062400d8817101620540438973240e008402a88d1018e2dbc09293af00cd031e0c4805501fa205c4038c85227e02ec867831f1016187440487830a4e101c08c80c700cd04663748f3327a900864b980730036205c405881500c6008408c88fd11ca1a749d788f48233205c405861d10121e0c293812502324a2c0638b10824b205c4038c85227e02ec0aa880b20c620243c184cf00c61a7494d846b1622049c8f48179108a02740278a9d0506045a08cd28b1781008603989730036205c405861d10121e0c293802111fa046406388f48233018ca0c929a8043433c18f81550036205c4059063099e018c01081091631008640b880b0c3a20243c191c70a4e00845914073803601ec40b880b102a021c0318a59128e222c52e807314761a749d78a4e80e701ec9038a2914b2018c195811909b64a6c1b0846b024e0ae442290a500e6280a08cc07b14b2205c405861d0a4e293c0108817101240243c181408213136c94d836108d6049c08c40c7a38e008622385b921c2133c0104087803601ec2938817100e202440590292012205404381091202310c4de8c4b1bfa433c0aa8ac5063e48e40638b8c8213149c03d801b102e201c81488092012202c40a8087117204240c090ab137d04262a9803112e6433c18f813e810f133c52f8a5923fe297200dc063003604240ac808700f6018c00d810902b219ac62389bb14b6433c060831f028e2e2a084c01b02122c9208cc1790572013c88e41098272018c35991cf063e03f48928527011206248678055133a44540c58c85024e201c94d8555135d022603d89471452470451d401b8036022459240c9833644f41348eaa811302240408089027606246258903137e0a2486780c1063e03245c7408980c613740449555038a240437f806b014623d2044c06309ba02240798901137a11c40aa87ff158a1acc7098b8c81e7062429386ff20be3fd418f80f3051222e2079c0c901e62dbc060899c81e70324924806701471334038408980c601ec52e89470d665654514401b80362c92033c0f316fd006e033813b0312312c481801b171e03040444067813e028c033806280ab26e402a8b8881e726bc60c80c1a0ce1df2033c07b018225cc591806716324a6c0938fa303160c7c803837280cf149c2aa88092012019c59340c18efa2bc4098941e8147018c03d85271116297452c806710a6413c3be8555128e3b04527409f8d66018e0318b1f02c204f2031c12f00c6062458f84c5029203cc0b1406380c605248888b2880c7149c58f84c500c615640a4809f023200c4409877110162054403902901b204bc0c480c11636110c0519447163a02d458d8dc908ba477c7d08b1881831b2c81181090dfa2c748a6843701820c7c37886ed26aa488454e411982c22c9204fcb1f02c204f40318b1f098a04bc55e8b23163e018c0a4812f031203cc0a78161013e2ca2079d111005e0c7c0af409f825a049c26285270ab220243c18189013e204c3b8880b102a201c151872f2036055c59281650d9611340b985270006028413c812501e602fc05e804f0e923d0c3dd8b1902320c3c83c414f963e131429380630ab204bc0a7897282c32c7c80f816082c7149c0ab400d801a1a220b0ce3302932c9c0a4812e82bf486c5824157a03a2ca20a4cb1f00c61314293855910121e0c0a4414f9016418c4048783100e32140c4813302aa44fca7594f6828b07144454141a186516a09fc3530222004a09ecb251e3e2bc2031c13900c504ee03d8a248273071445c412f80f62842092c44d1be9047629381b280f7000c0198b1680d711a429d836100d61a8403d407580ea004a08cc52708920d244114033837600ca02dc4b10dba3ea2019c05b12e600cc08c811d02621df440581250efa20243c1813109e50496831881522ea23fa090cd251a460b4a08fc15124410476355814e82332c9c019959512e503bea8b8dbc8157172402840959376)) (q (ReplayFast.packedGroup 6 0x24402481cb159e14cc06281c114d9031618684d70a6e55d484c8127163e4a6c26c839918b101260488003018601a403a846d122222cc73f81c3061a0122048c003018601a403a846d001e02444888e7f03860a145c288988123030c03a81cb038202440c490932a7e2c7a061c0c50006030a062c06900ea14dcabb846d00ba003c0e581c920e2421c73f888110fe21f426188730a561bfc36590f7025216fc18f922110cd030e034832512e901a62368f3b00d2070c0de8003163e037c4ba408599ca339c12e8d0081070bbc91a8e3880d3036429b846d01060ef479690711e7612bc0348f4a81070174041808501b2034c29b846d16a6421c6f184331679021606c83b48107036429b846d0ac6139479680d300ea039404f8de3010a10cc0414075800601d204fd3bb128101d62368f3b163e01d406f807508da3cec58f80b311e6070caac888a80eb02cc83884e510d241c4272897520e213940e1894120e213949f893bb27e202cc0e1907101a60284272846d1e7614dc843800f1ab60a4c8e1821300ea0a146ea4075a0e2139429b90870166027c258846d1e76003c0619411282e01d430f91f7018901d61f9807507821d0491a834f0ee90316965810081873cec29b800f01e20fdc1fa85170e820d3c06240b3a0e213940e581c108da3cec0018b1f01ae25d2051cf032469027eabb805d2a7e1b02015c461013233641c080cf2582107a00fc01f1aa600ac06e8d1e803f038400f40558842107c257922c805700ac95c8d52807b02cc01e950f000e00c474180ed24ce1ca47b1824f013d00f602a8607007a00c474180ed24ce165c7b180a280ab543c0038635007a00c4741926701da030c134805481873a7c07640559b4e0a9c6b7403d80623a0c02a803c80574ae40154055a4ce00c488c80c32a1e008c002952500aa0422061c729006203e431581af261a375a02ac0c30e5200c4066810302460c2498a8dd700aa07fa084c0310e52499ca8785972232042400380ed1eae4bd207cc0310e524dc4a5e40eb918624141ab890681bb038c06e8d1081c3038407c401f9aba03ac00f4119a0aa1472084c69700f903b6076803104dd0036371854f02ca522c2759161237218ec8169211001a3f8207cd2b91aba036c6cd40f38026349c75740c98cce3bb2063cce519ce096466d40c181520f7205ec59725ee054400081510b2e4bfc6de815124ce165c97b80c1018e07246a68ed11d2e38740e5826302ea0a3405e8eee818f165c0f3800702a2032429c80c681a334746e08d8723e23732064c1510b2e4bdc00040c79eae1b9a060c1510b2e079c00392ff018203167ab8d2e818305442454015802e005205fc1cb051902f631095168173000c531401d8b0a007410f838b0f3e15fa056c22b25fd02aea0986270be605aa053c2991cc5028e05180ab054e029c6f940ab8e56362a051cc3104ba098c1538d94813f337405182a7013d028e74e8da504b63a1a04fcc311bf5026e0a880b2812b15ac95340758a164a32031c4eb1f563af201fc3ed26a100ce6008bfb06ae2ff200dc01b007e00cc0318283038a05441a9831f12e6433c50840638aa600cc0e7801b02a2006c03180c50a7a01d41a7812080eb006c03181650aa600fc355811f041601d435286b90a7a004c35a91d901f2020678a872c807f00cc04a80810036018c2a9853d00020444082803f024102060408553039d020604a806309be006c35c853d18560594243855301022a7204ac15100350226a3c88c8810f098c74040818002341491794dc80e312947a48e3880d7180cac840678b9e091a030c373137d0176a9f80b880b702b4578405180a2233202ac4dd2379014e2ca86fa80a34dbc4424049a1322262012c07b0049009e031802480430ad4458401b964e008400d8b1b00a62c92010cb270042018c35980fd224a1b5c8e784dd0036121c03d802714a228ec0438d3d294a05647f685f514b20cec3068edb1d960b2473b402780c600840ac806300421acc07e91b30c62473c18f91250036009c69e85b5038a2c6c02d8441223634c4a424027831241a402a899d004e110481c911480432c9c00d807b0042027c024805114a204740a240518036008404f804900a2062403d85270dfe0dcc7fa40498112062403880c100cd008603184dd0aa61b6c04f802102ca012492491bd2aaa0714006900705ca3efc1a68000801b3e8c7b2800d03090126010801b025e0124028cc25023a0202024c6db00c6137400d8b1b00920714569948510124024028805b823a23f2024c1650312018c24381c5220e012421485230776521447e9163100d012608e88f88043027c097806309ba01248de805b137e2e3c0108ac680b70124097807b0aa603cc06c81ce8093027c0978189009226fc0608b8e8093006c0978189013e009c02a84410155009e5c080c11361008626888a880372c9c031853b004e012407e8021025e006c02e912515e22c9440b8feb23a6201c4048f2f28aa2f14093805b23890176010812f0312012400d806315e2030402e809509be018440b91d31012202c7978b11102a1874093844d25360c2c5e0406180422c9202ec049004e0084031853b065625cc13f8fa30449009e5938021025e006c013818900c23122013c02121562c92010c01b025e012401080fd236618c424d91cf063e) (ReplayFast.packedGroup 6 0xd3c3a087450e1e415498181cb0b5a0a341498244806f0d3c3a04023801e072c05a8bcb1b790036011800d069e484a00cd4b715e100360068019051e008a00fc55f003d008e01182088067003c0194023801a485c011858f0155008e27180650386006436b800f0a9e1dd417780850106165c08680b5021e023c37d85cf0a6e046200cc02303960062011c6b301cd00660e084e3001a3a1401c85f500461b5c00792130032071c23185630a12142c8d986470c8a410c19885cd20560c0c2e680cb1f2e453c08b841d097a010200cc1c724260c7c271800d1d0a008c2a7800300c6142c289871101fa158cad083312086044c16d807900ce054c00c803700be47ba01bc0370171018e00184e3001a3a1401c85f50046003c8d98311012a1b1403180b9129229a45328b1f04ee00dc1dd842b0266132c89a84751c46027416084a480c7000c909831f12ea49ec02fd0a9165d00e62718e85001a003c29c86a9236a46749ac402389c63a1400680230bea045420c4023801e008c019c53926b1008e00681150396044401180a50515008e36b81151e76138c74291df0ac6142c8d9810b0222072c0e380d9001a003c72d86fb074e54746018e8f0c9e06445608003070e39c470d8d4b1cc23b942c280388033260458f89611386270400c89c4801b005c0078779239e003400d81cb00ca02d41a782ee801b05643bc8af10046005c007805f23be00cc461800d037a21a40a681351c32000c075403382b2005c02f91df0ef2003c0e3814d15e2000c0f480331c3100363bc91cf066200340e64023800605640078023038606f43bc80628047138c84880d927e2008c97280d3001e377a011d1cf002e003c00d80650046025a031c29f15e1017e36b902c8063121c58f8d03016200c2023c10b051d00c624380470a0e144c018872d2055011e74580319a1200c411595251a0500c693395230a22141c243805f0e9e018c1fd94bf096e12e4172848700be1d3c04d803101da53540238cf3199232fc6688cf507aa0e3c09a89d0808f011c17680a9014e331a054c2a70592333a053c48700be1d3c6758cbd19da0f541c789d0808f121c02f874f014e02a409a82a7008e33aa054c48700be1d3c66a8cd719720f541c78be0814f121c02f874f199a330c09a8046813752fc25b84b905ca338c6748cef059210c4243805f0e9e268c02380a91999018e93380292a1e4c04243805f0e9e12dc25c8cef19f633a467f859712ce02b4a5f8cc108620b94671838f0592268202fc06300be340a03fcccb294e339a031c063182e12ac25a83b30b1a1224243906b0bc21b0a031c0311a05006e00d80cf1f5a035c1a8805703962f2a02bc00105fe1a6a00dc09b0036033c03f401b819e015c00d8351069e0a2414280d5017a079c002806302460bfc34080c5256a0ba40088f3b0001018e18481fb0cfe180c17f86810762031495a8063056e0b7c0538d811b0a343c1148a9c814f0b9c68c82d11a25006e02b80d50c56026c314919d017a006c19f80d704da0bfc141823922e21ab48b681eb000a001c07981c3083249d4211401b81363eb4067801b069e34ba00dc0570c5602f404d80cf005e006c0e581c303920cfc1a9957f04562c7c5d182df1b7e01441b98985204a289200dc62b005e2c8c06a86290bee015c05e919d0136033c05380dd01ae0bfc1158283067e37446e68b230cb636fc6d78d871b920b2c23f919f01a2006c05d83fd29522c3a06ecdb70cba36ea06bc0cf1f5a026c69740a79ad2015c2f2807b81360d4a00dc8c5003601ec02840579f5a033c05380cf1f5a015a06ac5931f5a033c02b85931f5a033c053c351014d033e06781050169033e04d80b503960002066c10f1f3903162c990c88187152c243853500e9030622b8f97298502de00785390f6d02ce48f86151225025e7478e39051202d2048c5f90b2618b2039c539095a43aa02ec6e900e6017400781cb002e02d403fcfad1a5d017600781cb002e02d41778c110396005c05a800f094a0354abf858d05de01fc2af825100ba4daa03fd2c10d1501ce048828500e64b8c03980970396005c05a800f08ae17e47d84073812e0d3c14281cb002e02d40e181c90dd2003c039807f0166165c17480f50d7a1f548a9812326fe36c41b98a9d03f24a1c1084097850a072c00b81c9001e43bc05e80970165029e0538d92816701fc05a8221047a03046de40978a72003c3fd4091850a072c00b80b5001e19fc0488539017a1cb43008e8e81231a0c79d82850dd25514039c0170dd2421c039853502464d6a039c4730396005c05a800f012201cc777409185de1294345868f0bfe177c2e98c3480e7072c00b80b5001e0a140398da904c609ac74492e31ca101ce0e58017016a072400780ef050a01ca03ac0990c02025a015d49708c2034a011c1c902b6053488c80d9002e02d41a781c305de00ac2cb92652aba001c011801f04a6157c2ba805d00f901ae6929581241e34ba034cd23094901762b885751a8101661078322809301acab040458d2e15da00bc003018605cc03485372aee11b400780b3008a24348438e7f038622542eb80b7063e005c91088ae808b11b4061804900b2011473f4059816601a402e89008093000c03480752aee0164024893d039631d202cc06900ea017449f81cb00b1012600180c300ea))) (q (q (ReplayFast.packedGroup 6 0xb432a8de4808f000429b800b1646152c0368053009610441cd83b51aee379a021c0a100a100ee0298b22806b03a4697402f81d236c2016c0e91bb900a60748dbc803b03a46ef400d81d201fa000c0e9001a0004ac08f9700cd0006006801d005203a40198967000100a6074801d1a2a09b497181e1050a03ca00ec0e9018200367d680e9003a340c68280010546006c0358057020e431417f83f1001a022c7818f7501fa4dca00ec02f00523eb4074801b079200046828d0300ae041c86282ff07de0fb41f8808b1cc63b9c01d8f751da20074776867f20a500a67d680e9006a006c6978d25259600a41f682fb00023abc6ef8eed1dd608b4016403581d2010c01a8d24808703a47da82d3006b4be4000402d81d20cf4016402f81d200bc00d853f024202f431180471f5a34bc1f68b2301d200040798eeb04760322017c0e904da006c311804701e6006c010cfad002303a434d8011008202bc29f8021005e50440808723009e4b3a017c0e905a9008607482d50042010431080110d4e00d401780af009e033201ac0e9065206fc1fc816d006a082c146402f8e460102012c64d0b6500860748d2501d20084085869a804303a4010828f1a49008607486212985004e1de837e802303a400682d50d3500360748021001a530c310828e801b03a4692869b00821884007800d004a341468180110e460332006c00d005e0d3c010400d804203a4a20828f01d20034a20801181d20124009400d81d2010ca20800d00220a3c0e3808d256d0166074869a8087010c0378e8500b21c247e181d080df03a40218ec5095e010c0378f1501d21c24a20811101fe03a43718fc30e8251ac0098f4b062101be07484b300de0164a20828b0086082c0fa832f022207441228f2d22b101be07494410516010c29f93592a02186c37c8fe303ea0124122405981d251041458043038e01bc009404381d25104147402d9ce6038c02c4003805a000c039402d802e01e415680b50036003c03e87b50d661ac41b588c301d2006c03880b3098e00b4021892a805b006c00580710c2a24b408d802c80fb03a405a89291276544ca664079800601e2039c01700e601e602e88ba80e722ec074800f0d5a544c3f4407181d23bba034c091002e48c202dc0e91da1013e0748d02807703a4775402181d2349200ac0b501d2008400b8f2d164600ec00a85eb2b1500ee074804f03923cb400b8b230042003c08686ad09c6081401d803f0442016c03c92ec8043072400780b5002e3cb45918069002a1ab42718021007e014a034c0e91e5a005c37485eb1dda4d0c13c828d1d5d016e074804f00a6008411090770409014e0749458802b02d40e48f2d00290116074958080570264049914f0055010607494c2804300844b6403d81d2353201cc0e908ad00ce0748d64804f00f475c80871b41008e0118efb1df2196475b40239dfa3ae432a86631d7500667138e290caa3892006c00d01ed003e0e480190a6a1364013802321d6010400d83e7093205dc019815b001e3d5c34d40278032056c0078017006600e2011c01902b6009c00780330046010600c815b00fa00ce00c81c90396504402080b48033009c00c81eb03920534007800900b5008e0118626803301a40e181cb003202d402280330e4603ec1f2810f00e500ce00c8045039602d429b800f0e5a1c340194045839602d429b94110386009c2a586c50d82102434a914104e63c0c0c940398036115a00cc00f0032006c74780b72a32094200cc0192512003c128869a8033005c29b81c9029a009c005800f09c63f0401c80530b9e193400c80270d2e0114a3d8f150e1a0efc05b860480a7005c05f80688073014c37d869f0db200e2034c00f05a601a40078dd280d3072c0078071094a38e400380b50a6e01a4a8c8252804f002c040815b004d02062c7856d001e00cc03ec00f08ad01e627182f280cf00f475740659ace35ac1688d6080c737146e186551b8d017e01880a28093041c34d40478c42006a01ec26d253a011c01e8dbc808f09b4134803d1ddd01067cc8d7280731f4c040403384aa530a011c5f90d350046023800b801a003c00584b10dba1b843718023003600fc9a883e71f5a1a6c2c785372226499cabf8f15002201f2011c1cb001612c437186e1097612dc25f81c3001a003c2a78023016a00ec08781c9002e14dc796935103fe0a4c78c83e30e761a641a98597048a0a32011c00d00161b7401c8033039612c400782ef1d1e008c29a8049069e488402f4039801e02dc7cb80c300474dac35e82510b2e3a3a005c00b0ada09440118597001e530a011c58f0017072c0058017016a070c9f880d3001a01740448017001e544c6ad400b8046420c1a7800a806f027c434400b804614e4006800f26b2006c7969159039641f47d6911103921c240e1854f001600dc91a8d2e806f49c406380cc8017002c0f89127048e02f406394d91a5d008e007854f0082008c0e58353065607243ba803725821cf41778085010602d429b8f02806f0034007873f078a142c38780fd05de020c05a9411054201945608010804700e40118537001a00dc3878063241a1af4032c4d91e760fa4ac8406380460104007820708de017e6de83ab00be0284465405f801e516201ccfaf0082003c01c8e8e8083189c7c487110e7d00e60118f2d0392) (ReplayFast.packedGroup 4 0x79c00281fb05be0062003c001001a002c00180bd0b26079c004800728263e1400d854b0386138c29b8f2d19c212dc0c98f74801b002c001810d0065002e00180010392002c03b80150079002e00080030c0655fc00680bd0016004c1d180268017000400186032afe003405e8069051a02f42cb936b03ce001c005401380060a34006c001002e0174a8980b50051002e129802680070004001854b001e078491a80b5011e022c29b8017001600fc255801c8017000c005840f0089000e009834f0005002e1a780128007002c00080031f5a00d2005c00b0001000e0138099001a152c05b80750abe070c0018b230806008c97c8025003e00ec46540258126525a001c0270d1e000c01592f9003d007628e872300d9004e000854b001e01ec0f081df006208e411b828504562c8c009801d26564b047d680c300ea014c05b85370abe076c8d5805500c60ec4497401d802600040e1801d01a64ccc012801b0065009629b924b08aa0ef426c91ba803b004c00e803d0052036c45c40198002002c021806502660182009c07b006200040e181c90016003c2a582fb2822043c05a853700be011c35c87d3029600641f6803f0026009200cc001001e1ae458f8f2d00162c8c0e181c91e46193400c805b005a355c6f38175006d00b65918133006e)) (q (ReplayFast.packedGroup 2 0x72c003800300823e5c00280078036002400080170016067c003400b8036000c01040098002006c0018fb500220fb41f8800f0392450479d804d2822505a003c00300b1001601c8003800a000c97140058006002c30180bd021a001c000957f0392070c00b84e3163e006caaa8027069e165c933902b005e) (ReplayFast.packedGroup 0 0x2090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28635 : (runProg 6 (evenMask 217) (s28635,get4 s28635 0) p28635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h29 h30 h64 h78 h80 h86 h87 h92 h93 h122 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u122 Z2946 122)
  have u17 := (R (R (R (R Z4377 u23 23) u29 29) u87 87) u93 93)
  have u81 := (R (R (R (R Z4378 u23 23) u29 29) u87 87) u93 93)
  have u33 := (R (R (R (R Z4379 u23 23) u29 29) u87 87) u93 93)
  have u97 := (R (R (R (R Z4380 u23 23) u29 29) u87 87) u93 93)
  have u14 := (R (R (R (R (R Z5104 u23 23) u29 29) u78 78) u87 87) u93 93)
  have u22 := (R (R (R (R (R Z5420 u23 23) u29 29) u86 86) u87 87) u93 93)
  have good : Claims4 f s28635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z989,Z5196,Z989,Z989⟩,⟨Z2006,(R (R Z5711 u29 29) u93 93),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z7229 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z193,Z4750,Z193,Z193⟩,⟨(R Z1226 u23 23),Z5291,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2100,Z5794,Z2100,Z2100⟩,⟨Z2882,(R (R Z7577 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4857 u29 29) u93 93),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1427,(R (R Z5519 u23 23) u87 87),Z1427,Z1427⟩,⟨(R u45 Z2311 45),(R Z6586 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u80 Z592 80),(R (R Z4975 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u107 Z1828 107),(R (R Z5600 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z6949 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1005,(R (R Z5232 u23 23) u87 87),Z1005,Z1005⟩,⟨Z2047,(R (R Z5729 u29 29) u93 93),Z2047,Z2047⟩,⟨Z2774,(R (R Z7271 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z4789,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5331 u23 23) u87 87),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u43 Z2221 43),Z5835,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u122 Z2975 122),(R (R Z7643 u30 30) u92 92),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R u65 Z443 65),Z4875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1578,(R (R (R (R Z5537 u23 23) u29 29) u87 87) u93 93),Z1578,Z1578⟩,⟨(R u45 Z2330 45),(R Z6739 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z724,Z4993,Z724,Z724⟩,⟨Z1869,Z5620,Z1869,Z1869⟩,⟨(R u113 Z2602 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3863,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1037 u92 92),Z5250,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2063,(R (R Z5747 u29 29) u93 93),Z2063,Z2063⟩,⟨Z2819,(R Z7424 u92 92),Z2819,Z2819⟩⟩,⟨⟨Z309,(R (R Z4819 u23 23) u87 87),Z309,Z309⟩,⟨(R u122 Z1353 122),(R (R Z5369 u29 29) u93 93),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u107 Z2241 107),(R Z5994 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u122 Z2995 122),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z495,(R (R Z4923 u23 23) u87 87),Z495,Z495⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5559 u23 23) u87 87),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2381 u78 78),Z6831,(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u80 Z812 80),Z5012,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u109 Z1925 109),(R (R Z5654 u29 29) u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2650,(R (R Z7021 u64 64) u128 128),Z2650,Z2650⟩,Z3615⟩⟩,⟨⟨⟨Z166,Z3885,Z166,Z166⟩,⟨(R u22 Z1102 22),Z5268,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2083,Z5768,Z2083,Z2083⟩,⟨Z2852,(R Z7457 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z360,Z4836,Z360,Z360⟩,⟨(R Z1408 u92 92),Z5397,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2273 107),Z6358,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u107 Z3042 107),(R Z7772 u30 30),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u107 Z545 107),Z4942,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1768,(R (R Z5579 u23 23) u87 87),Z1768,Z1768⟩,⟨(R u80 Z2479 80),Z6903,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3384⟩,⟨⟨Z924,Z5029,Z924,Z924⟩,⟨Z1972,Z5672,Z1972,Z1972⟩,⟨Z2674,(R (R Z7151 u64 64) u128 128),Z2674,Z2674⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z993,Z5204,Z993,Z993⟩,⟨Z2021,(R (R Z5715 u29 29) u93 93),Z2021,Z2021⟩,⟨Z2742,Z7240,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z221 65),Z4772,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1247,Z5297,Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5801,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2889,(R (R Z7588 u30 30) u92 92),Z2889,Z2889⟩⟩,⟨⟨Z392,Z4861,Z392,Z392⟩,⟨Z1431,(R (R Z5524 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2315 109),(R (R Z6698 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4980 u29 29) u93 93),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1847,(R (R Z5604 u29 29) u93 93),Z1847,Z1847⟩,⟨(R u122 (R u113 Z2550 113) 122),Z6959,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1009,(R (R Z5236 u29 29) u93 93),Z1009,Z1009⟩,⟨Z2051,(R (R Z5734 u29 29) u93 93),Z2051,Z2051⟩,⟨(R Z2783 u86 86),(R (R Z7291 u64 64) u128 128),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),Z4793,(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,⟨Z1315,(R (R Z5336 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u43 Z2225 43),Z5850,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u122 Z2983 122),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨(R u14 Z460 14),Z4880,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1604,(R (R (R (R Z5541 u23 23) u29 29) u87 87) u93 93),Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z6781,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u122 Z3202 122)⟩,⟨⟨(R Z749 u16 16),Z4999,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1879,Z5625,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1041 u92 92),Z5256,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2067,(R (R Z5751 u29 29) u93 93),Z2067,Z2067⟩,⟨(R Z2835 u87 87),(R (R Z7433 u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z4823 u23 23) u87 87),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1362,Z5373,Z1362,Z1362⟩,⟨(R u43 Z2245 43),(R Z6062 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2999,Z7708,Z2999,Z2999⟩⟩,⟨⟨(R Z506 u78 78),Z4927,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5565 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3319⟩,⟨⟨(R u80 Z822 80),Z5017,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1943,(R (R Z5658 u29 29) u93 93),Z1943,Z1943⟩,⟨Z2659,(R (R Z7026 u64 64) u128 128),Z2659,Z2659⟩,Z3619⟩⟩,⟨⟨⟨Z176,(R (R Z4737 u23 23) u87 87),Z176,Z176⟩,⟨(R u22 Z1111 22),Z5273,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2087,Z5777,Z2087,Z2087⟩,⟨(R Z2861 u64 64),(R Z7503 u30 30),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z369,Z4840,Z369,Z369⟩,⟨Z1412,Z5408,Z1412,Z1412⟩,⟨(R u107 Z2277 107),(R Z6498 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3052,(R Z7783 u30 30),Z3052,Z3052⟩⟩,⟨⟨(R u107 Z554 107),Z4948,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1776,(R (R Z5583 u23 23) u87 87),Z1776,Z1776⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z6908 u30 30),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3393⟩,⟨⟨(R Z933 u81 81),Z5038,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1982,Z5685,Z1982,Z1982⟩,⟨Z2678,Z7190,Z2678,Z2678⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3763,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z997,(R (R (R (R Z5224 u23 23) u29 29) u87 87) u93 93),Z997,Z997⟩,⟨Z2029,(R (R Z5719 u29 29) u93 93),Z2029,Z2029⟩,⟨(R u22 Z2750 22),(R Z7249 u92 92),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z231 65),Z4776,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1252 u87 87),Z5306,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2177,Z5814,Z2177,Z2177⟩,⟨Z2893,(R Z7598 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z396 80),Z4867,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1437,(R (R Z5528 u23 23) u87 87),Z1437,Z1437⟩,⟨(R u109 Z2322 109),Z6719,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z659 109),Z4984,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1856,Z5608,Z1856,Z1856⟩,⟨(R u113 Z2554 113),Z6967,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1021,Z5241,Z1021,Z1021⟩,⟨Z2055,(R (R Z5738 u29 29) u93 93),Z2055,Z2055⟩,⟨Z2787,Z7406,Z2787,Z2787⟩⟩,⟨⟨(R Z295 u78 78),Z4797,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1338,Z5347,Z1338,Z1338⟩,⟨(R u107 Z2229 107),Z5868,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u122 Z2987 122),Z7663,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨(R u14 Z471 14),Z4886,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5547 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6794,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 Z755 80),(R (R Z5004 u29 29) u93 93),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1886,Z5634,Z1886,Z1886⟩,⟨(R u113 Z2617 113),(R Z7001 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3550⟩⟩,⟨⟨⟨Z150,Z3877,Z150,Z150⟩,⟨(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R Z5260 u29 29) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1090 u81 81) u86 86) u87 87) u93 93)⟩,⟨Z2075,Z5755,Z2075,Z2075⟩,⟨(R Z2839 u87 87),(R (R Z7444 u30 30) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4827 u29 29) u93 93),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1371,Z5382,Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z6194 u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 Z3018 43),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z511 u78 78),Z4931,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u80 Z1665 80),(R (R Z5569 u23 23) u87 87),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6863,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3337⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5021,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1956,(R (R Z5662 u29 29) u93 93),Z1956,Z1956⟩,⟨Z2665,(R (R Z7035 u64 64) u128 128),Z2665,Z2665⟩,Z3653⟩⟩,⟨⟨⟨Z185,Z4741,Z185,Z185⟩,⟨(R u22 Z1213 22),Z5278,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨Z2091,Z5782,Z2091,Z2091⟩,⟨Z2867,(R Z7535 u30 30),Z2867,Z2867⟩⟩,⟨⟨(R Z378 u16 16),Z4848,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1418,(R (R (R (R Z5510 u23 23) u29 29) u87 87) u93 93),Z1418,Z1418⟩,⟨(R u45 Z2299 45),(R (R Z6536 u30 30) u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3075 u58 58) u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z559,(R (R Z4967 u23 23) u87 87),Z559,Z559⟩,⟨(R Z1781 u97 97),Z5588,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2511 113),Z6933,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3399⟩,⟨⟨(R Z960 u17 17),Z5049,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1989,Z5692,Z1989,Z1989⟩,⟨(R u49 Z2694 49),Z7207,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1001,(R (R Z5228 u23 23) u87 87),Z1001,Z1001⟩,⟨Z2041,(R (R Z5723 u29 29) u93 93),Z2041,Z2041⟩,⟨Z2763,(R Z7258 u30 30),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z239 65),Z4783,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1284,Z5311,Z1284,Z1284⟩,⟨Z2203,Z5821,Z2203,Z2203⟩,⟨(R u113 Z2930 113),(R (R Z7629 u64 64) u128 128),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4871,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R (R Z5533 u23 23) u29 29) u87 87) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2326 109),Z6723,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z4989,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1861,Z5613,Z1861,Z1861⟩,⟨(R u113 Z2558 113),(R Z6973 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3859,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1028,Z5246,Z1028,Z1028⟩,⟨Z2059,(R (R Z5743 u29 29) u93 93),Z2059,Z2059⟩,⟨(R Z2810 u23 23),(R Z7414 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R (R (R Z4815 u23 23) u29 29) u87 87) u93 93),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u122 Z1343 122),(R (R Z5364 u29 29) u93 93),(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R u107 Z2234 107),Z5962,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u122 Z2991 122),(R (R Z7684 u64 64) u128 128),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R u14 Z477 14),Z4897,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1623 u87 87),(R (R Z5551 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2358 109),(R Z6809 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3237⟩,⟨⟨(R u80 Z808 80),(R (R Z5008 u29 29) u93 93),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1890,Z5646,Z1890,Z1890⟩,⟨Z2645,(R Z7005 u30 30),Z2645,Z2645⟩,Z3572⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨(R u22 Z1096 22),(R (R Z5264 u29 29) u93 93),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2079,Z5760,Z2079,Z2079⟩,⟨Z2844,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2844,Z2844⟩⟩,⟨⟨Z353,Z4831,Z353,Z353⟩,⟨Z1385,Z5389,Z1385,Z1385⟩,⟨(R u107 Z2269 107),Z6300,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3033 107),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4936,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1745,(R (R Z5575 u23 23) u87 87),Z1745,Z1745⟩,⟨(R (R Z2458 u16 16) u64 64),Z6889,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3353⟩,⟨⟨(R u22 Z894 22),Z5025,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1965,Z5666,Z1965,Z1965⟩,⟨Z2669,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2669,Z2669⟩,Z3672⟩⟩,⟨⟨⟨Z189,Z4745,Z189,Z189⟩,⟨(R u22 Z1217 22),Z5284,(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2095,Z5789,Z2095,Z2095⟩,⟨Z2873,Z7567,Z2873,Z2873⟩⟩,⟨⟨Z382,(R (R Z4852 u29 29) u93 93),Z382,Z382⟩,⟨Z1423,(R (R Z5514 u23 23) u87 87),Z1423,Z1423⟩,⟨(R u45 Z2307 45),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u122 Z3092 122),(R (R Z7845 u64 64) u128 128),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4971 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u107 Z1815 107),Z5596,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,(R Z6937 u30 30),Z2522,Z2522⟩,Z3434⟩,⟨⟨(R (R Z984 u81 81) u87 87),Z5054,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1993,Z5707,Z1993,Z1993⟩,⟨(R u113 Z2714 113),Z7219,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3735,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z990,(R (R Z5197 u29 29) u93 93),Z990,Z990⟩,⟨Z2017,(R (R Z5712 u29 29) u93 93),Z2017,Z2017⟩,⟨(R u113 Z2726 113),Z7230,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4768,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1244,Z5294,Z1244,Z1244⟩,⟨Z2101,Z5796,Z2101,Z2101⟩,⟨Z2885,(R Z7578 u92 92),Z2885,Z2885⟩⟩,⟨⟨Z389,(R (R Z4858 u29 29) u93 93),Z389,Z389⟩,⟨Z1428,(R (R Z5520 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u45 Z2312 45),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 Z602 80),(R (R Z4977 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1833 u97 97),(R (R Z5601 u29 29) u93 93),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2529 49),(R Z6950 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3818,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1006,(R (R Z5233 u23 23) u87 87),Z1006,Z1006⟩,⟨Z2048,(R (R Z5730 u29 29) u93 93),Z2048,Z2048⟩,⟨Z2777,Z7279,Z2777,Z2777⟩⟩,⟨⟨(R u14 Z262 14),Z4790,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1307,(R (R Z5332 u23 23) u87 87),Z1307,Z1307⟩,⟨(R u43 Z2222 43),Z5847,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u122 Z2976 122),(R Z7644 u92 92),(R u122 Z2976 122),(R u122 Z2976 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1579,(R (R (R (R Z5538 u23 23) u29 29) u87 87) u93 93),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z6749,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u122 Z3189 122)⟩,⟨⟨(R Z746 u16 16),Z4994,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1870,Z5622,Z1870,Z1870⟩,⟨(R u113 Z2603 113),Z6984,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,Z5251,Z1038,Z1038⟩,⟨Z2064,(R (R Z5748 u29 29) u93 93),Z2064,Z2064⟩,⟨Z2821,(R Z7425 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z315,(R (R Z4820 u23 23) u87 87),Z315,Z315⟩,⟨(R Z1354 u92 92),(R (R Z5370 u29 29) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2242,Z6034,Z2242,Z2242⟩,⟨(R u122 Z2996 122),(R Z7697 u30 30),(R u122 Z2996 122),(R u122 Z2996 122)⟩⟩,⟨⟨Z500,Z4924,Z500,Z500⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5560 u23 23) u87 87),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6839 u30 30) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u80 Z813 80),Z5013,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u109 Z1930 109),(R (R Z5655 u29 29) u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2651,Z7022,Z2651,Z2651⟩,Z3616⟩⟩,⟨⟨⟨Z167,Z3886,Z167,Z167⟩,⟨(R u22 Z1105 22),Z5269,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2084,Z5770,Z2084,Z2084⟩,⟨Z2853,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z363,Z4837,Z363,Z363⟩,⟨(R Z1409 u92 92),Z5399,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2274 107),(R Z6366 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3044 107),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u107 Z547 107),Z4944,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1770,(R (R Z5580 u23 23) u87 87),Z1770,Z1770⟩,⟨(R Z2482 u128 128),Z6904,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3388⟩,⟨⟨(R (R Z930 u81 81) u86 86),Z5032,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1973,Z5675,Z1973,Z1973⟩,⟨Z2675,(R (R Z7162 u64 64) u128 128),Z2675,Z2675⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z994,Z5206,Z994,Z994⟩,⟨Z2022,(R (R Z5716 u29 29) u93 93),Z2022,Z2022⟩,⟨Z2745,Z7242,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4773 u29 29) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5301,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5805,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2890 u128 128),(R Z7593 u92 92),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u80 Z393 80),Z4864,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1432,(R (R Z5525 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u109 Z2316 109),Z6713,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4981,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1849,(R (R Z5605 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2551 113),Z6960,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z5238,Z1016,Z1016⟩,⟨Z2052,(R (R Z5735 u29 29) u93 93),Z2052,Z2052⟩,⟨(R Z2784 u86 86),Z7399,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨Z277,Z4794,Z277,Z277⟩,⟨Z1321,(R (R Z5338 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u107 Z2226 107),Z5851,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u122 Z2984 122),(R Z7654 u30 30),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R u14 Z465 14),Z4881,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1605,(R (R Z5543 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u45 Z2335 45),(R Z6784 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3204⟩,⟨⟨Z750,Z5001,Z750,Z750⟩,⟨Z1880,Z5627,Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R Z6996 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5257,Z1042,Z1042⟩,⟨Z2068,(R (R Z5752 u29 29) u93 93),Z2068,Z2068⟩,⟨(R Z2836 u87 87),Z7438,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z330,(R (R Z4824 u23 23) u87 87),Z330,Z330⟩,⟨Z1365,Z5376,Z1365,Z1365⟩,⟨(R u43 Z2246 43),(R Z6066 u30 30),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3005 43),(R (R Z7729 u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z507 u78 78),Z4928,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5566 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6852 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩,⟨⟨(R u80 Z823 80),Z5018,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1949,(R (R Z5659 u29 29) u93 93),Z1949,Z1949⟩,⟨Z2661,Z7027,Z2661,Z2661⟩,Z3620⟩⟩,⟨⟨⟨Z177,Z4738,Z177,Z177⟩,⟨(R u22 Z1114 22),Z5275,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2088,Z5779,Z2088,Z2088⟩,⟨(R Z2864 u64 64),Z7507,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z372,Z4841,Z372,Z372⟩,⟨Z1414,Z5410,Z1414,Z1414⟩,⟨(R u107 Z2278 107),Z6506,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3061,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R u107 Z556 107),Z4949,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1778 u97 97),(R (R Z5584 u23 23) u87 87),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u113 Z2506 113),Z6909,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3394⟩,⟨⟨(R (R Z934 u81 81) u86 86),Z5040,(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1984,Z5686,Z1984,Z1984⟩,⟨Z2679,(R Z7193 u30 30),Z2679,Z2679⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z998,(R (R Z5225 u23 23) u87 87),Z998,Z998⟩,⟨Z2032,(R (R Z5720 u29 29) u93 93),Z2032,Z2032⟩,⟨Z2751,(R Z7251 u92 92),Z2751,Z2751⟩⟩,⟨⟨(R u65 Z232 65),Z4777,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1254,Z5308,Z1254,Z1254⟩,⟨(R Z2178 u58 58),Z5816,(R Z2178 u58 58),(R Z2178 u58 58)⟩,⟨(R u122 (R u113 Z2921 113) 122),(R Z7599 u30 30),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u80 Z397 80),Z4868,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1558,(R (R Z5530 u23 23) u87 87),Z1558,Z1558⟩,⟨(R u109 Z2323 109),Z6720,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4986,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1858,Z5610,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3464⟩⟩,⟨⟨⟨Z87,Z3831,Z87,Z87⟩,⟨Z1022,Z5242,Z1022,Z1022⟩,⟨Z2056,(R (R Z5739 u29 29) u93 93),Z2056,Z2056⟩,⟨Z2795,Z7411,Z2795,Z2795⟩⟩,⟨⟨(R Z296 u86 86),Z4798,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u122 Z1340 122),(R (R Z5352 u29 29) u93 93),(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R u107 Z2230 107),Z5869,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u122 Z2988 122),Z7667,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R u14 Z472 14),Z4892,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5548 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z6797 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z756 80),(R (R Z5005 u29 29) u93 93),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1887,Z5636,Z1887,Z1887⟩,⟨Z2626,(R Z7002 u30 30),Z2626,Z2626⟩,Z3555⟩⟩,⟨⟨⟨Z158,Z3878,Z158,Z158⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R Z5261 u29 29) u93 93),(R (R (R Z1091 u81 81) u86 86) u87 87),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨Z2840,(R Z7447 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R Z350 u87 87),Z4828,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1372,Z5384,Z1372,Z1372⟩,⟨(R u43 Z2250 43),(R Z6198 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3019 43),(R Z7741 u92 92),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z512,Z4932,Z512,Z512⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5570 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨Z2435,(R (R Z6873 u64 64) u128 128),Z2435,Z2435⟩,Z3339⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5022,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1959,Z5663,Z1959,Z1959⟩,⟨Z2666,Z7040,Z2666,Z2666⟩,Z3654⟩⟩,⟨⟨⟨Z186,Z4742,Z186,Z186⟩,⟨(R u22 Z1214 22),Z5281,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2092,Z5784,Z2092,Z2092⟩,⟨Z2869,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4849 u29 29) u93 93),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1419,(R (R Z5511 u23 23) u87 87),Z1419,Z1419⟩,⟨(R u45 Z2300 45),(R Z6542 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3076 u58 58),(R (R Z7811 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z565,(R (R (R (R Z4968 u23 23) u29 29) u87 87) u93 93),Z565,Z565⟩,⟨(R Z1782 u97 97),Z5590,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2512 113),Z6934,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3418⟩,⟨⟨Z970,Z5050,Z970,Z970⟩,⟨Z1990,Z5697,Z1990,Z1990⟩,⟨(R u113 Z2708 113),Z7215,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1002,(R (R Z5229 u23 23) u87 87),Z1002,Z1002⟩,⟨Z2043,(R (R Z5724 u29 29) u93 93),Z2043,Z2043⟩,⟨Z2768,(R Z7261 u30 30),Z2768,Z2768⟩⟩,⟨⟨Z244,(R (R Z4785 u23 23) u87 87),Z244,Z244⟩,⟨(R (R Z1301 u81 81) u93 93),Z5312,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u43 Z2212 43),Z5830,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R Z7633 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4872,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R (R Z5534 u23 23) u29 29) u87 87) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2327 109),Z6725,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z4990,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1862,Z5614,Z1862,Z1862⟩,⟨(R u49 Z2576 49),Z6976,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1031,(R (R Z5247 u29 29) u93 93),Z1031,Z1031⟩,⟨Z2060,(R (R Z5744 u29 29) u93 93),Z2060,Z2060⟩,⟨Z2815,Z7419,Z2815,Z2815⟩⟩,⟨⟨Z300,(R (R Z4816 u23 23) u87 87),Z300,Z300⟩,⟨Z1350,(R (R Z5365 u29 29) u93 93),Z1350,Z1350⟩,⟨(R u107 Z2238 107),Z5982,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u122 Z2992 122),(R (R Z7686 u64 64) u128 128),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u14 Z478 14),Z4901,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5555 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2360 109),(R Z6820 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3250⟩,⟨⟨(R u80 Z809 80),(R (R Z5009 u29 29) u93 93),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u45 Z1892 45),Z5648,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,(R Z7006 u30 30),Z2646,Z2646⟩,Z3582⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨(R u22 Z1098 22),(R (R Z5265 u29 29) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2080,Z5761,Z2080,Z2080⟩,⟨Z2846,(R Z7453 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z354,Z4833,Z354,Z354⟩,⟨Z1403,Z5393,Z1403,Z1403⟩,⟨(R u107 Z2270 107),(R Z6314 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4938 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1746,(R (R Z5576 u23 23) u87 87),Z1746,Z1746⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6892 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3357⟩,⟨⟨(R u22 Z901 22),Z5026,(R u22 Z901 22),(R u22 Z901 22)⟩,⟨Z1966,Z5667,Z1966,Z1966⟩,⟨Z2671,(R Z7139 u30 30),Z2671,Z2671⟩,Z3675⟩⟩,⟨⟨⟨Z190,Z4747,Z190,Z190⟩,⟨Z1218,Z5285,Z1218,Z1218⟩,⟨Z2096,Z5791,Z2096,Z2096⟩,⟨Z2876,(R Z7568 u92 92),Z2876,Z2876⟩⟩,⟨⟨Z383,(R (R Z4854 u29 29) u93 93),Z383,Z383⟩,⟨Z1424,(R (R Z5515 u23 23) u87 87),Z1424,Z1424⟩,⟨(R u45 Z2308 45),(R Z6574 u30 30),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7847 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4972 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u107 Z1818 107),Z5597,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z6940,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3436⟩,⟨⟨(R (R Z985 u81 81) u87 87),Z5056,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1994,(R (R Z5708 u29 29) u93 93),Z1994,Z1994⟩,⟨(R u113 Z2718 113),Z7223,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z991,Z5198,Z991,Z991⟩,⟨Z2018,(R (R Z5713 u29 29) u93 93),Z2018,Z2018⟩,⟨Z2731,Z7234,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4770 u23 23) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1245,Z5295,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5798,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2887 u128 128),Z7580,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z390 80),Z4859,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1429,(R (R (R (R Z5521 u23 23) u29 29) u87 87) u93 93),Z1429,Z1429⟩,⟨(R u109 Z2313 109),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z615 u92 92),(R (R Z4978 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1837,(R (R Z5602 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2532 49),Z6954,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3821,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1007,(R (R Z5234 u23 23) u87 87),Z1007,Z1007⟩,⟨Z2049,(R (R Z5731 u29 29) u93 93),Z2049,Z2049⟩,⟨Z2781,(R (R Z7286 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u22 Z263 22),Z4791,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1309,(R (R Z5333 u23 23) u87 87),Z1309,Z1309⟩,⟨(R u43 Z2223 43),Z5848,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u122 Z2978 122),(R Z7647 u92 92),(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1582,(R (R (R (R Z5539 u23 23) u29 29) u87 87) u93 93),Z1582,Z1582⟩,⟨(R u45 Z2332 45),Z6751,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u122 Z3191 122)⟩,⟨⟨(R Z747 u16 16),Z4995,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1875,Z5623,Z1875,Z1875⟩,⟨(R u113 Z2604 113),Z6988,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1039 u92 92),Z5252,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2065,(R (R Z5749 u29 29) u93 93),Z2065,Z2065⟩,⟨Z2827,Z7429,Z2827,Z2827⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4821 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1360,(R (R Z5371 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u43 Z2243 43),Z6054,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u122 Z2997 122),(R Z7699 u30 30),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z501,Z4925,Z501,Z501⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5562 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u80 Z820 80),Z5014,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u109 Z1931 109),(R (R Z5656 u29 29) u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2653,Z7023,Z2653,Z2653⟩,Z3617⟩⟩,⟨⟨⟨Z172,Z4734,Z172,Z172⟩,⟨(R u22 Z1107 22),Z5270,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2085,Z5772,Z2085,Z2085⟩,⟨Z2856,(R (R Z7485 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z365,(R (R Z4838 u29 29) u93 93),Z365,Z365⟩,⟨(R Z1410 u92 92),Z5406,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2275 107),(R (R Z6446 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3045 107),(R Z7778 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4945,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1772,(R (R Z5581 u23 23) u87 87),Z1772,Z1772⟩,⟨(R u49 Z2490 49),Z6905,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3390⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z5034,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1979,Z5678,Z1979,Z1979⟩,⟨Z2676,(R (R Z7169 u64 64) u128 128),Z2676,Z2676⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3761,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z995,(R (R Z5222 u23 23) u87 87),Z995,Z995⟩,⟨Z2025,(R (R Z5717 u29 29) u93 93),Z2025,Z2025⟩,⟨Z2748,(R (R Z7247 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),Z4774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1250 u86 86) u87 87),Z5302,(R (R Z1250 u86 86) u87 87),(R (R Z1250 u86 86) u87 87)⟩,⟨Z2155,Z5806,Z2155,Z2155⟩,⟨(R Z2891 u128 128),(R (R (R Z7596 u64 64) u92 92) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 Z394 80),Z4865,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1433,(R (R Z5526 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u109 Z2317 109),Z6716,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4982,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1850,(R (R Z5606 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z6961 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1018,Z5239,Z1018,Z1018⟩,⟨Z2053,(R (R Z5736 u29 29) u93 93),Z2053,Z2053⟩,⟨(R Z2785 u86 86),(R Z7401 u92 92),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z286,Z4795,Z286,Z286⟩,⟨(R (R Z1330 u30 30) u58 58),(R (R Z5339 u23 23) u87 87),(R (R Z1330 u30 30) u58 58),(R (R Z1330 u30 30) u58 58)⟩,⟨(R u107 Z2227 107),Z5852,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u122 Z2985 122),(R Z7656 u30 30),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R u14 Z466 14),Z4882,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1608,(R (R Z5544 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6788,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z5002 u29 29) u93 93),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1884,Z5630,Z1884,Z1884⟩,⟨(R u113 Z2614 113),(R Z6997 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R Z5258 u29 29) u93 93),(R (R (R Z1068 u17 17) u23 23) u29 29),(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨Z2069,Z5753,Z2069,Z2069⟩,⟨(R Z2837 u87 87),Z7440,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z335,(R (R Z4825 u23 23) u87 87),Z335,Z335⟩,⟨Z1366,Z5377,Z1366,Z1366⟩,⟨(R u43 Z2247 43),Z6074,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3009 43),(R (R Z7733 u30 30) u92 92),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z508 u78 78),Z4929,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u80 Z1654 80),(R (R Z5567 u23 23) u87 87),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5019,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1950,(R (R Z5660 u29 29) u93 93),Z1950,Z1950⟩,⟨Z2662,(R (R Z7030 u64 64) u128 128),Z2662,Z2662⟩,Z3633⟩⟩,⟨⟨⟨Z178,Z4739,Z178,Z178⟩,⟨Z1201,Z5276,Z1201,Z1201⟩,⟨Z2089,Z5780,Z2089,Z2089⟩,⟨(R Z2865 u64 64),(R (R Z7522 u30 30) u92 92),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4842,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1416,Z5413,Z1416,Z1416⟩,⟨Z2294,Z6514,Z2294,Z2294⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4950,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1779 u97 97),(R (R Z5586 u23 23) u87 87),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2507 113),Z6913,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3395⟩,⟨⟨Z936,Z5041,Z936,Z936⟩,⟨Z1985,Z5687,Z1985,Z1985⟩,⟨Z2680,Z7196,Z2680,Z2680⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3767,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R (R Z5226 u23 23) u87 87),Z999,Z999⟩,⟨Z2035,(R (R Z5721 u29 29) u93 93),Z2035,Z2035⟩,⟨(R u22 Z2754 22),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z233 65),Z4781,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1275 u17 17) u29 29),Z5309,(R (R Z1275 u17 17) u29 29),(R (R Z1275 u17 17) u29 29)⟩,⟨(R u122 Z2200 122),Z5819,(R u122 Z2200 122),(R u122 Z2200 122)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R Z7601 u30 30),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u80 Z399 80),Z4869,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R Z5531 u23 23) u87 87),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2324 109),(R Z6721 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3158⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4987,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1859,Z5611,Z1859,Z1859⟩,⟨(R u122 (R u113 Z2556 113) 122),Z6971,(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z1025,Z5243,Z1025,Z1025⟩,⟨Z2057,(R (R Z5740 u29 29) u93 93),Z2057,Z2057⟩,⟨Z2801,Z7412,Z2801,Z2801⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4813 u23 23) u87 87),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1341,Z5362,Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z5872,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u122 Z2989 122),(R (R Z7677 u64 64) u128 128),(R u122 Z2989 122),(R u122 Z2989 122)⟩⟩,⟨⟨Z475,Z4895,Z475,Z475⟩,⟨(R Z1621 u93 93),(R (R Z5549 u23 23) u87 87),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2356 109),Z6798,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R Z5006 u29 29) u93 93),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1888,Z5643,Z1888,Z1888⟩,⟨Z2628,(R Z7003 u30 30),Z2628,Z2628⟩,Z3560⟩⟩,⟨⟨⟨Z159,Z3879,Z159,Z159⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5262 u29 29) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z2077,Z5757,Z2077,Z2077⟩,⟨Z2841,(R Z7448 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z351 u87 87),Z4829,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1374,Z5387,Z1374,Z1374⟩,⟨(R u43 Z2251 43),Z6206,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3028 107),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u43 Z519 43),Z4933,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,(R (R Z5571 u23 23) u87 87),Z1731,Z1731⟩,⟨(R Z2456 u64 64),(R (R Z6880 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3351⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z5023,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1962,Z5664,Z1962,Z1962⟩,⟨Z2667,(R Z7109 u30 30),Z2667,Z2667⟩,Z3656⟩⟩,⟨⟨⟨Z187,Z4743,Z187,Z187⟩,⟨(R u22 Z1215 22),Z5282,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨Z2093,Z5787,Z2093,Z2093⟩,⟨Z2870,(R (R Z7560 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z380,(R (R Z4850 u29 29) u93 93),Z380,Z380⟩,⟨Z1420,(R (R Z5512 u23 23) u87 87),Z1420,Z1420⟩,⟨(R u45 Z2301 45),(R Z6550 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3077 u64 64),(R (R Z7822 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z579,(R (R Z4969 u23 23) u87 87),Z579,Z579⟩,⟨Z1784,Z5591,Z1784,Z1784⟩,⟨(R u113 Z2515 113),Z6935,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3432⟩,⟨⟨Z971,Z5052,Z971,Z971⟩,⟨Z1991,Z5700,Z1991,Z1991⟩,⟨(R u113 Z2712 113),(R Z7217 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,(R (R Z5230 u23 23) u87 87),Z1003,Z1003⟩,⟨Z2044,(R (R Z5727 u29 29) u93 93),Z2044,Z2044⟩,⟨Z2771,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨Z247,Z4786,Z247,Z247⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (R (R Z5329 u23 23) u29 29) u87 87) u93 93),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u43 Z2213 43),Z5832,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7639,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1571 u78 78) u86 86),(R (R (R (R Z5535 u23 23) u29 29) u87 87) u93 93),(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2328 109),(R (R Z6730 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4991 u29 29) u93 93),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨Z1863,Z5617,Z1863,Z1863⟩,⟨(R u49 Z2579 49),Z6977,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1034,Z5248,Z1034,Z1034⟩,⟨Z2061,(R (R Z5745 u29 29) u93 93),Z2061,Z2061⟩,⟨Z2816,(R (R Z7422 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z302,(R (R Z4817 u23 23) u87 87),Z302,Z302⟩,⟨(R u122 Z1351 122),(R (R Z5367 u29 29) u93 93),(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u107 Z2239 107),Z5986,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u122 Z2993 122),(R Z7691 u92 92),(R u122 Z2993 122),(R u122 Z2993 122)⟩⟩,⟨⟨Z483,Z4902,Z483,Z483⟩,⟨Z1625,(R (R Z5557 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z6824,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3252⟩,⟨⟨(R u80 Z810 80),(R (R Z5010 u29 29) u93 93),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u109 Z1918 109),Z5649,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2647,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2647,Z2647⟩,Z3613⟩⟩,⟨⟨⟨Z164,Z3883,Z164,Z164⟩,⟨(R u22 Z1099 22),(R (R Z5266 u29 29) u93 93),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2081,Z5764,Z2081,Z2081⟩,⟨Z2847,(R Z7454 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z357,Z4834,Z357,Z357⟩,⟨Z1404,Z5394,Z1404,Z1404⟩,⟨(R u107 Z2271 107),(R (R Z6346 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3037 107),(R Z7769 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z531 43),Z4940,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1754 u33 33),(R (R Z5577 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6895,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3359⟩,⟨⟨(R Z907 u17 17),Z5027,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1967,Z5669,Z1967,Z1967⟩,⟨Z2672,(R Z7140 u30 30),Z2672,Z2672⟩,Z3677⟩⟩,⟨⟨⟨Z191,Z4748,Z191,Z191⟩,⟨Z1219,Z5288,Z1219,Z1219⟩,⟨Z2098,Z5792,Z2098,Z2098⟩,⟨Z2878,(R Z7569 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4855 u29 29) u93 93),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1425,(R (R Z5516 u23 23) u87 87),Z1425,Z1425⟩,⟨(R u45 Z2309 45),(R Z6577 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3105,(R (R Z7850 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4973 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1819 107),(R (R Z5598 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),Z6942,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3437⟩,⟨⟨(R Z986 u81 81),(R (R Z5194 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1995,(R (R Z5709 u29 29) u93 93),Z1995,Z1995⟩,⟨(R u113 Z2719 113),Z7227,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z992,Z5202,Z992,Z992⟩,⟨Z2020,(R (R Z5714 u29 29) u93 93),Z2020,Z2020⟩,⟨Z2734,(R (R Z7237 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z206 1),Z4771,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1246,Z5296,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5799,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2888 u128 128),Z7584,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z391,Z4860,Z391,Z391⟩,⟨Z1430,(R (R Z5522 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2314 109),(R (R Z6628 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z618,Z4979,Z618,Z618⟩,⟨Z1840,(R (R Z5603 u29 29) u93 93),Z1840,Z1840⟩,⟨(R u113 Z2549 113),(R (R Z6958 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3825,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1008,Z5235,Z1008,Z1008⟩,⟨Z2050,(R (R Z5733 u29 29) u93 93),Z2050,Z2050⟩,⟨(R Z2782 u86 86),(R (R Z7289 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u14 Z265 14),Z4792,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1310,(R (R Z5335 u23 23) u87 87),Z1310,Z1310⟩,⟨(R u43 Z2224 43),Z5849,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u122 Z2979 122),(R Z7648 u92 92),(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z459,Z4879,Z459,Z459⟩,⟨Z1591,(R (R (R (R Z5540 u23 23) u29 29) u87 87) u93 93),Z1591,Z1591⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6779,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3193⟩,⟨⟨(R Z748 u16 16),Z4997,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1876,Z5624,Z1876,Z1876⟩,⟨(R u113 Z2605 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1040 u92 92),Z5253,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2066,(R (R Z5750 u29 29) u93 93),Z2066,Z2066⟩,⟨Z2830,Z7430,Z2830,Z2830⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4822 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1361,(R (R Z5372 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u43 Z2244 43),Z6058,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u122 Z2998 122),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨Z505,(R (R Z4926 u29 29) u93 93),Z505,Z505⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5564 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6848 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3263⟩,⟨⟨(R u80 Z821 80),Z5015,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R Z1939 u97 97),(R (R Z5657 u29 29) u93 93),(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2654,Z7024,Z2654,Z2654⟩,Z3618⟩⟩,⟨⟨⟨Z174,Z4735,Z174,Z174⟩,⟨(R u22 Z1108 22),Z5271,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2086,Z5775,Z2086,Z2086⟩,⟨Z2859,(R Z7502 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z366,Z4839,Z366,Z366⟩,⟨(R Z1411 u92 92),Z5407,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6458 u30 30),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3047,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3047,Z3047⟩⟩,⟨⟨(R u107 Z551 107),Z4946,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1775,(R (R Z5582 u23 23) u87 87),Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6906,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3392⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z5035,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1981,Z5679,Z1981,Z1981⟩,⟨Z2677,(R (R Z7171 u64 64) u128 128),Z2677,Z2677⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z996,(R (R Z5223 u23 23) u87 87),Z996,Z996⟩,⟨Z2028,(R (R Z5718 u29 29) u93 93),Z2028,Z2028⟩,⟨(R u22 Z2749 22),(R (R Z7248 u30 30) u92 92),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z227 65),Z4775,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1251 u86 86) u87 87),Z5305,(R (R Z1251 u86 86) u87 87),(R (R Z1251 u86 86) u87 87)⟩,⟨(R Z2176 u58 58),Z5813,(R Z2176 u58 58),(R Z2176 u58 58)⟩,⟨(R Z2892 u128 128),(R Z7597 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z395,Z4866,Z395,Z395⟩,⟨Z1434,(R (R Z5527 u23 23) u87 87),Z1434,Z1434⟩,⟨(R u109 Z2320 109),Z6717,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z657 109),Z4983,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1853,(R (R Z5607 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z6962 u30 30),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1019,Z5240,Z1019,Z1019⟩,⟨Z2054,(R (R Z5737 u29 29) u93 93),Z2054,Z2054⟩,⟨(R Z2786 u86 86),(R Z7402 u30 30),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4796,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1333 u30 30) u58 58),(R (R Z5341 u29 29) u93 93),(R (R Z1333 u30 30) u58 58),(R (R Z1333 u30 30) u58 58)⟩,⟨(R u107 Z2228 107),Z5866,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u122 Z2986 122),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u122 Z2986 122),(R u122 Z2986 122)⟩⟩,⟨⟨(R u14 Z470 14),Z4885,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1617,(R (R Z5545 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3211⟩,⟨⟨(R u80 Z753 80),(R (R Z5003 u29 29) u93 93),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1885,Z5632,Z1885,Z1885⟩,⟨(R u113 Z2616 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3547⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R Z5259 u29 29) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93),(R (R (R (R Z1089 u81 81) u86 86) u87 87) u93 93)⟩,⟨Z2072,Z5754,Z2072,Z2072⟩,⟨(R Z2838 u87 87),(R (R Z7443 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z347 u87 87),Z4826,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1367,Z5381,Z1367,Z1367⟩,⟨(R u43 Z2248 43),Z6178,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3015 43),(R (R Z7737 u30 30) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z510 u78 78),Z4930,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u80 Z1659 80),(R (R Z5568 u23 23) u87 87),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6862 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3326⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5020,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1955,(R (R Z5661 u29 29) u93 93),Z1955,Z1955⟩,⟨Z2663,(R (R Z7033 u64 64) u128 128),Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨Z184,(R (R Z4740 u29 29) u93 93),Z184,Z184⟩,⟨(R u22 Z1212 22),Z5277,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2090,Z5781,Z2090,Z2090⟩,⟨(R Z2866 u64 64),(R Z7526 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4847,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1417,(R (R Z5509 u23 23) u87 87),Z1417,Z1417⟩,⟨(R u45 Z2298 45),(R (R Z6534 u30 30) u92 92),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4966 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1780 u97 97),(R (R Z5587 u29 29) u93 93),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2508 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3397⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z5045,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1988,Z5691,Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1000,(R (R Z5227 u23 23) u87 87),Z1000,Z1000⟩,⟨Z2038,(R (R Z5722 u29 29) u93 93),Z2038,Z2038⟩,⟨Z2762,(R Z7257 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u65 Z237 65),Z4782,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1279 u17 17) u29 29),Z5310,(R (R Z1279 u17 17) u29 29),(R (R Z1279 u17 17) u29 29)⟩,⟨(R u122 Z2201 122),Z5820,(R u122 Z2201 122),(R u122 Z2201 122)⟩,⟨(R u122 (R u113 Z2928 113) 122),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨Z402,Z4870,Z402,Z402⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (R (R Z5532 u23 23) u29 29) u87 87) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2325 109),(R Z6722 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4988,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1860,Z5612,Z1860,Z1860⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6972 u92 92),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z5245,Z1027,Z1027⟩,⟨Z2058,(R (R Z5742 u29 29) u93 93),Z2058,Z2058⟩,⟨Z2804,(R Z7413 u92 92),Z2804,Z2804⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4814 u23 23) u87 87),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u122 Z1342 122),(R (R Z5363 u29 29) u93 93),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R u107 Z2233 107),Z5954,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u122 Z2990 122),(R (R Z7681 u64 64) u128 128),(R u122 Z2990 122),(R u122 Z2990 122)⟩⟩,⟨⟨(R u14 Z476 14),Z4896,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5550 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2357 109),Z6801,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z776,(R (R Z5007 u29 29) u93 93),Z776,Z776⟩,⟨Z1889,Z5645,Z1889,Z1889⟩,⟨Z2634,(R Z7004 u30 30),Z2634,Z2634⟩,Z3570⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z5263 u29 29) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z2078,Z5759,Z2078,Z2078⟩,⟨Z2843,(R Z7449 u92 92),Z2843,Z2843⟩⟩,⟨⟨(R Z352 u87 87),Z4830,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1383,Z5388,Z1383,Z1383⟩,⟨(R u43 Z2252 43),Z6214,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3031 107),(R Z7748 u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u43 Z522 43),Z4935,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1742,(R (R Z5572 u23 23) u87 87),Z1742,Z1742⟩,⟨(R Z2457 u16 16),(R (R Z6882 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3352⟩,⟨⟨Z883,Z5024,Z883,Z883⟩,⟨Z1964,Z5665,Z1964,Z1964⟩,⟨Z2668,Z7112,Z2668,Z2668⟩,Z3660⟩⟩,⟨⟨⟨Z188,Z4744,Z188,Z188⟩,⟨(R u22 Z1216 22),Z5283,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2094,Z5788,Z2094,Z2094⟩,⟨Z2872,(R (R Z7563 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4851 u29 29) u93 93),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1421,(R (R Z5513 u23 23) u87 87),Z1421,Z1421⟩,⟨(R u45 Z2306 45),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7839 u64 64) u128 128),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4970 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u43 Z1789 43),Z5595,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6936 u92 92),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3433⟩,⟨⟨(R (R Z983 u81 81) u87 87),Z5053,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1992,Z5701,Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R Z7218 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R (R Z5231 u23 23) u87 87),Z1004,Z1004⟩,⟨Z2046,(R (R Z5728 u29 29) u93 93),Z2046,Z2046⟩,⟨Z2772,Z7268,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4788 u29 29) u93 93),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5330 u23 23) u87 87),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R u43 Z2214 43),Z5833,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u122 Z2973 122),(R (R Z7642 u64 64) u128 128),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,(R (R (R (R Z5536 u23 23) u29 29) u87 87) u93 93),Z1572,Z1572⟩,⟨Z2329,Z6736,Z2329,Z2329⟩,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z4992,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1867,Z5619,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6978,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3862,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1036 u92 92),Z5249,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2062,(R (R Z5746 u29 29) u93 93),Z2062,Z2062⟩,⟨Z2818,Z7423,Z2818,Z2818⟩⟩,⟨⟨Z305,(R (R Z4818 u23 23) u87 87),Z305,Z305⟩,⟨(R u122 Z1352 122),(R (R Z5368 u29 29) u93 93),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u107 Z2240 107),(R Z5990 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u122 Z2994 122),(R Z7693 u92 92),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z489,Z4903,Z489,Z489⟩,⟨Z1630,(R (R Z5558 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u109 Z2363 109),(R (R Z6828 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u80 Z811 80),(R (R Z5011 u29 29) u93 93),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u109 Z1924 109),Z5652,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2648,(R (R Z7015 u64 64) u128 128),Z2648,Z2648⟩,Z3614⟩⟩,⟨⟨⟨Z165,Z3884,Z165,Z165⟩,⟨(R u22 Z1101 22),(R (R Z5267 u29 29) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2082,Z5766,Z2082,Z2082⟩,⟨Z2850,(R Z7455 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z359,Z4835,Z359,Z359⟩,⟨(R Z1407 u92 92),Z5395,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z6348 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3041 107),(R Z7771 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4941 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1756 u33 33),(R (R Z5578 u23 23) u87 87),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u80 Z2476 80),Z6902,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3382⟩,⟨⟨Z923,Z5028,Z923,Z923⟩,⟨Z1969,Z5670,Z1969,Z1969⟩,⟨Z2673,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2673,Z2673⟩,Z3680⟩⟩,⟨⟨⟨Z192,Z4749,Z192,Z192⟩,⟨Z1221,Z5290,Z1221,Z1221⟩,⟨Z2099,Z5793,Z2099,Z2099⟩,⟨Z2879,Z7574,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z387 80),(R (R Z4856 u29 29) u93 93),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1426,(R (R Z5517 u23 23) u87 87),Z1426,Z1426⟩,⟨(R u45 Z2310 45),(R Z6582 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z591 u16 16),(R (R Z4974 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1827 107),(R (R Z5599 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3439⟩,⟨⟨(R (R Z988 u81 81) u87 87),Z5195,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1996,(R (R Z5710 u29 29) u93 93),Z1996,Z1996⟩,⟨(R u113 Z2720 113),(R Z7228 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28635 ok28635)
