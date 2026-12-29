import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s18668 : Store4 := (N (N (N (N (N (L 4650039322884967428 6345027946043422 4650039322884967428 4650039322884967428) (lf 23081) (lf 38427) (lf 207209)) (N (L 22027 33868019756 22027 22027) (lf 25817606296) (lf 64869095) (lf 15415736567336)) (N (L 14592728181394 8880231464079424 14592728181394 14592728181394) (lf 102985) (lf 16807930421) (lf 21244165136)) (N (L 24337795717 22860551206 24337795717 24337795717) (lf 10891858449) (lf 214297) (lf 8881050729097240))) (N (N (L 5509637 6768202486936606 5509637 5509637) (lf 32662973107) (lf 32815701) (lf 213919)) (N (L 21378702983 7894517671821364 21378702983 21378702983) (lf 17071675) (lf 28628523) (lf 51211318)) (N (L 41758343 27702369356 41758343 41758343) (lf 31327621769) (lf 64874167) (lf 25807585296)) (N (L 10767881 27968708676 10767881 10767881) (lf 30253882001) (lf 207155) (lf 12804386476060))) (N (N (L 43848327 8878853853308968 43848327 43848327) (lf 64318131) (lf 47270115408) (lf 14594741413912)) (N (L 41489 7049680686969910 41489 41489) (lf 98881) (lf 62245549) (lf 15420594372684)) (N (L 8140307 8174062599686152 8140307 8140307) (lf 8247326714725514) (lf 65922747) (lf 5921852599843864)) (N (L 31590275755 31988440106 31590275755 31590275755) (lf 45639) (lf 222127) (lf 12806265531420))) (N (N (L 20573393543 27692932136 20573393543 20573393543) (lf 50163367) (lf 8530729332999330) (lf 33874049052)) (N (L 11416121877 7473267544726582 11416121877 11416121877) (lf 28642216581) (lf 32005804240) (lf 66143868)) (N (L 25543128214 72718 25543128214 25543128214) (lf 11757088458443790) (lf 66175168) (lf 6767926803721240)) (N (L 45438116 8389849811308612 45438116 45438116) (lf 25473609) (lf 214359) (lf 17344184225820)))) (N (N (N (L 83589 6415946446563358 83589 83589) (lf 21009) (lf 128733) (lf 218023)) (N (L 44906123 7190143030029364 44906123 44906123) (lf 95803) (lf 62770855) (lf 51206188)) (N (L 6565395 7895481355115584 6565395 6565395) (lf 10890807817) (lf 34021427925) (lf 23123220496)) (N (L 8033879178167428 31987391526 8033879178167428 8033879178167428) (lf 54894285) (lf 211229) (lf 11566088993820))) (N (N (L 18098693 7472302250819614 18098693 18098693) (lf 32664022707) (lf 32815645) (lf 211867)) (N (L 27824823943 26890768436 27824823943 27824823943) (lf 17071647) (lf 62772907) (lf 14044585826368)) (N (L 9857674860046344 28508203086 9857674860046344 9857674860046344) (lf 8177095005538440) (lf 50496858216) (lf 28491950096)) (N (L 27546149 32811051116 27546149 27546149) (lf 54891153) (lf 213303) (lf 44060700))) (N (N (L 52240007 8878991292263464 52240007 52240007) (lf 64318117) (lf 118501) (lf 39880216)) (N (L 27955371144 25012237366 27955371144 27955371144) (lf 35395) (lf 34019330733) (lf 53516355)) (N (L 41760395 26342361096 41760395 41760395) (lf 28615245) (lf 16809519725) (lf 8877339877325848)) (N (L 8245948021818506 27963990066 8245948021818506 8245948021818506) (lf 36375) (lf 214345) (lf 17341768297500))) (N (N (L 22720877189 33866971176 22720877189 22720877189) (lf 8668436843023510) (lf 30726757) (lf 11566096076830)) (N (L 11422415381 30112530486 11422415381 11422415381) (lf 8036632260609156) (lf 64349875) (lf 6554757911556112)) (N (L 18979 32786409486 18979 18979) (lf 14321487285390) (lf 206083) (lf 24467500056)) (L 31720821924 23368217 207763 15421642156060))) (N (N (N (L 83591 24200636446 83591 83591) (lf 91699) (lf 128667) (lf 215971)) (N (L 20199953 8878992902876212 20199953 20199953) (lf 13081846043802) (lf 119401) (lf 47212579)) (N (L 8138247 8881056097806400 8138247 8138247) (lf 5911824443228325896) (lf 17350255036596) (lf 6556819495873552)) (N (L 14438951 91186 14438951 14438951) (lf 28105872017) (lf 210207) (lf 13765120637980))) (N (N (L 43330181 26885001246 43330181 43330181) (lf 92725) (lf 58043085) (lf 13421542128656)) (N (L 14177456430730 27696077876 14177456430730 14177456430730) (lf 16543263) (lf 121453) (lf 15419385626688)) (N (L 40185481 33878505556 40185481 40185481) (lf 104011) (lf 50496327768) (lf 12389920552984)) (N (L 44386953 31718430756 44386953 44386953) (lf 11970670340647492) (lf 212283) (lf 45111324))) (N (N (L 70153 8879266170172456 70153 70153) (lf 93751) (lf 120551) (lf 24172840476)) (N (L 13380115 7894517940256822 13380115 13380115) (lf 104131) (lf 62770895) (lf 55617571)) (N (L 12803069781130 6909211901459464 12803069781130 12803069781130) (lf 8318658068976836) (lf 26130210412636) (lf 22588444696)) (N (L 28596779 31995255876 28596779 28596779) (lf 126681) (lf 210255) (lf 14181197181980))) (N (N (L 27017945737 7471616935095340 27017945737 27017945737) (lf 50687657) (lf 64346853) (lf 14594742986782)) (N (L 24333593235 26892341306 24333593235 24333593235) (lf 5876288089845695494) (lf 32828019) (lf 12801165244432)) (N (L 85667 75796 85667 85667) (lf 107089) (lf 198921) (lf 7894513913724952)) (L 22031 56994457 217441 66123804))) (N (N (N (L 83603 7471615056047134 83603 83603) (lf 5514450355327091730) (lf 25475661) (lf 199555)) (N (L 10611335695 7050092735397940 10611335695 10611335695) (lf 17205014647962) (lf 12673603213496360) (lf 13218609922102)) (N (L 40185479 27432884296 40185479 40185479) (lf 31325523593) (lf 126583) (lf 8879262948946960)) (N (L 15828072088710 118888 15828072088710 15828072088710) (lf 30253882057) (lf 218399) (lf 17338547059740))) (N (N (L 18616839 30106239006 18616839 18616839) (lf 21172725499924) (lf 115297) (lf 51191824)) (N (L 8719 8881879120920628 8719 8719) (lf 25684700831) (lf 62248653) (lf 51216448)) (N (L 79387 69640 79387 79387) (lf 61709003) (lf 32298555) (lf 14588952197144)) (N (L 87595 26350225446 87595 87595) (lf 15147331848340) (lf 213313) (lf 14592710305820))) (N (N (L 9804456457 8879678487035944 9804456457 9804456457) (lf 10915271640894486) (lf 124651) (lf 26222821404)) (N (L 3898878483 26891292726 3898878483 3898878483) (lf 28642218693) (lf 122577) (lf 58769443)) (N (L 19662099985430 7331836686534664 19662099985430 19662099985430) (lf 16247378252996) (lf 17419646130396) (lf 7471476811786264)) (N (L 28596773 7331843934292030 28596773 28596773) (lf 25473621) (lf 212309) (lf 14594320924700))) (N (N (L 7047339141565572 26888671276 7047339141565572 7047339141565572) (lf 50686617) (lf 64342693) (lf 13216730873896)) (N (L 28628560517 30113579066 28628560517 28628560517) (lf 60661447) (lf 32827989) (lf 6414432739015696)) (N (L 7125357093 31714236436 7125357093 7125357093) (lf 13040393801) (lf 205077) (lf 26883428376)) (L 32271 47691 197987 6766965536346142)))) (N (N (N (N (L 69253 6415396690745374 69253 69253) (lf 33325) (lf 63003) (lf 199021)) (N (L 19682827 6556824327711796 19682827 19682827) (lf 24474898584) (lf 61198023) (lf 51204136)) (N (L 14592727393412 26893914176 14592727393412 14592727393412) (lf 9816541705) (lf 34021435093) (lf 7892863572529168)) (N (L 24338844293 85030 24338844293 24338844293) (lf 13040392721) (lf 217369) (lf 28494047256))) (N (N (L 18092549 25005945886 18092549 18092549) (lf 25146254995) (lf 24422941) (lf 215421)) (N (L 27821153927 8879680097648692 27821153927 27821153927) (lf 8740697631) (lf 65919723) (lf 48842298)) (N (L 48053911 28507678796 48053911 48053911) (lf 31329718921) (lf 64868023) (lf 26881331216)) (N (L 27546151 32800565316 27546151 27546151) (lf 54893201) (lf 208179) (lf 13216704909340))) (N (N (L 52236935 24203257896 52236935 52236935) (lf 32930883237) (lf 47270113360) (lf 17343520503832)) (N (L 21242377 7190418176373814 21242377 21242377) (lf 83919422) (lf 66443981) (lf 17344739735628)) (N (L 8140299 22315813896 8140299 8140299) (lf 105037) (lf 65918651) (lf 6414433812757528)) (N (L 12804953031818 8598066337709098 12804953031818 12804953031818) (lf 61017) (lf 200005) (lf 13218583964700))) (N (N (L 22720877191 28498241576 22720877191 22720877191) (lf 64847543) (lf 28627557) (lf 83484)) (N (L 11415071237 8881054755629110 11415071237 11415071237) (lf 8036632798268098) (lf 30729779) (lf 66160252)) (N (L 25543128206 25538624526 25543128206 25543128206) (lf 11759150178274318) (lf 197891) (lf 7049401782529048)) (L 31720821924 49753 210267 52465692))) (N (N (N (L 99973 7049265148880926 99973 99973) (lf 33297) (lf 113307) (lf 211321)) (N (L 53302923 7260511774731316 53302923 53302923) (lf 8471209515) (lf 64868007) (lf 12531118139427)) (N (L 8139287 8880643780942912 8139287 8139287) (lf 14112033289) (lf 34021419701) (lf 7893688206256144)) (N (L 8034428933981316 87082 8034428933981316 8034428933981316) (lf 28105874065) (lf 212253) (lf 12390725860380))) (N (N (L 39129733 7894514719031326 39129733 39129733) (lf 8527149196461202) (lf 59095765) (lf 99875)) (N (L 10877042234502 8880504731375668 10877042234502 10877042234502) (lf 16545335) (lf 65918635) (lf 14044996081728)) (N (L 19253271211028 33876932686 19253271211028 19253271211028) (lf 8177644761352328) (lf 50496858200) (lf 30102568976)) (N (L 27546121 8174203796737060 27546121 27546121) (lf 59089553) (lf 214327) (lf 12392604915740))) (N (N (L 43855495 24471694376 43855495 43855495) (lf 64318101) (lf 124645) (lf 51195928)) (N (L 54600334 7050093003833398 54600334 54600334) (lf 38467) (lf 34019318445) (lf 53577292)) (N (L 49102491 27952979976 49102491 49102491) (lf 5984586550283113540) (lf 13378667733375068) (lf 21246262296)) (N (L 16105366963338 31188373566 16105366963338 16105366963338) (lf 60951) (lf 216393) (lf 47737884))) (N (N (L 27015844485 6415948325611564 27015844485 27015844485) (lf 50687669) (lf 26511909) (lf 13426109218846)) (N (L 4973805503337735172 33870641206 4973805503337735172 4973805503337735172) (lf 8036632797480068) (lf 65922739) (lf 8876926486720528)) (N (L 20003 22854259726 20003 20003) (lf 16383207117966) (lf 207763) (lf 6768201681630232)) (L 61954724 45593 211297 17345794844700))) (N (N (N (L 99975 6767927609027614 99975 99975) (lf 7933291059) (lf 33612207258) (lf 217465)) (N (L 20208157 24474840116 20208157 20208157) (lf 17205419664554) (lf 27577929) (lf 47269428)) (N (L 14433815 28504533056 14433815 14433815) (lf 5912387942937561096) (lf 17350255028404) (lf 7471613176998928)) (N (L 31052354215 97342 31052354215 31052354215) (lf 59089615) (lf 213279) (lf 14039999593500))) (N (N (L 51718789 27421874206 51718789 51718789) (lf 7126927893) (lf 66435797) (lf 13216054804496)) (N (L 14177456430726 7895892061366324 14177456430726 14177456430726) (lf 25954186935) (lf 16805844557) (lf 17343120734272)) (N (L 40184457 33881651296 40184457 40184457) (lf 20748875) (lf 128635) (lf 12527360030744)) (N (L 61166245 7331840444631076 61166245 61166245) (lf 11969020535539732) (lf 215355) (lf 12531118139420))) (N (N (L 3359904263 25008567336 3359904263 3359904263) (lf 10911423350197270) (lf 124647) (lf 24201947164)) (N (L 47000211 8879680366084150 47000211 47000211) (lf 100933) (lf 32139496654) (lf 55658068)) (N (L 19528687039508 7331424369671176 19528687039508 19528687039508) (lf 15146256012484) (lf 26130208839772) (lf 7189452077160472)) (N (L 11818533 31193092176 11818533 11818533) (lf 111255) (lf 213327) (lf 15418152481820))) (N (N (L 27022140041 24472742956 27022140041 27022140041) (lf 50687641) (lf 62245573) (lf 17339227109406)) (N (L 28628560531 27429214266 28628560531 28628560531) (lf 54366919) (lf 30729813) (lf 17336668010512)) (N (L 87715 32787982356 87715 87715) (lf 10892384841) (lf 200969) (lf 25809682456)) (L 56875 59093705 218465 6344753068134430))) (N (N (N (L 99987 7893827524258846 99987 99987) (lf 5516420680164066322) (lf 32817757) (lf 201607)) (N (L 20718095 7190830224801844 20718095 20718095) (lf 8809174868251802) (lf 61182633) (lf 14594749278262)) (N (L 48050839 28506630216 48050839 48050839) (lf 28104297097) (lf 61043) (lf 25002275856)) (N (L 15829951136902 120940 15829951136902 15829951136902) (lf 54893257) (lf 220447) (lf 41434140))) (N (N (L 18619911 33864349726 18619911 18619911) (lf 21181182003220) (lf 24202299093072) (lf 13422886408216)) (N (L 4464137 30112006196 4464137 4464137) (lf 25819968694) (lf 62248621) (lf 14045667956808)) (N (L 8141339 31174217736 8141339 8141339) (lf 53843595) (lf 66451187) (lf 15413589063704)) (N (L 15489579 31182082086 15489579 15489579) (lf 16797136956052) (lf 215361) (lf 15417347172380))) (N (N (L 9808650761 25813876776 9808650761 9808650761) (lf 10915272581729302) (lf 120515) (lf 27431573532)) (N (L 11416119827 7473130105772086 11416119827 11416119827) (lf 30791799493) (lf 121577) (lf 58803808)) (N (L 19662099985422 8176261622958088 19662099985422 19662099985422) (lf 16247379040964) (lf 129761) (lf 7893689279997976)) (N (L 55853 8176268870715454 55853 55853) (lf 23374409) (lf 214357) (lf 15418957791260))) (N (N (L 7048438653193348 27425544236 7048438653193348 7048438653193348) (lf 47534745) (lf 60132005) (lf 14044989790248)) (N (L 28635902613 33871689786 28635902613 28635902613) (lf 54365831) (lf 32827957) (lf 6555170228419600)) (N (L 5263725831013024772 32787982356 5263725831013024772 5263725831013024772) (lf 10892382737) (lf 206101) (lf 27420301336)) (L 56895 63069 207203 7892865451577374)))) (N (N (N (N (L 71301 7189452882466846 71301 71301) (lf 23057) (lf 23793337668634) (lf 209261)) (N (L 44899979 6767930561817652 44899979 44899979) (lf 25817600152) (lf 61197991) (lf 14594746656812)) (N (L 14592728181380 7473131447949376 14592728181380 14592728181380) (lf 14112034313) (lf 34021435061) (lf 22586347536)) (N (L 6345029317903492 25544916006 6345029317903492 6345029317903492) (lf 13040390673) (lf 218393) (lf 30104666136))) (N (N (L 10757 7190827272011806 10757 10757) (lf 32662447763) (lf 32815693) (lf 219517)) (N (L 27824824975 25817022516 27824824975 27824824975) (lf 17071671) (lf 62248651) (lf 51213370)) (N (L 78361 30118297676 78361 78361) (lf 8177645701663940) (lf 33215335606) (lf 27418204176)) (N (L 14103629321 32803711056 14103629321 14103629321) (lf 59089609) (lf 212277) (lf 15415736553500))) (N (N (L 39657095 6767928951204904 39657095 39657095) (lf 32930883221) (lf 30256771280) (lf 39863832)) (N (L 38083720 7471893155181622 38083720 38083720) (lf 99007) (lf 66443949) (lf 53516323)) (N (L 15482395 8174200038640648 15482395 15482395) (lf 28613195) (lf 17351060346042) (lf 6766277536267288)) (N (L 16105367230114 8601364872617002 16105367230114 16105367230114) (lf 45591) (lf 206151) (lf 14592978742300))) (N (N (L 27017941639 8881877510307880 27017941639 27017941639) (lf 48058007) (lf 30724709) (lf 99868)) (N (L 11422413333 28501911606 11422413333 11422413333) (lf 7473132551373956) (lf 64875251) (lf 6062176698642448)) (N (L 25543126158 27954552846 25543126158 25543126158) (lf 11759150042745870) (lf 199939) (lf 7471614250740760)) (L 31720821924 25473561 212315 53516316))) (N (N (N (L 71303 7471477617092638 71303 71303) (lf 17060369) (lf 128715) (lf 213369)) (N (L 20199947 7471618008837172 20199947 20199947) (lf 11056284949046298) (lf 60657319) (lf 12531121548340)) (N (L 6565383 27699223616 6565383 6565383) (lf 14114132489) (lf 32943483573) (lf 8878850632083472)) (N (L 8034429470852228 31720003626 8034429470852228 8034429470852228) (lf 30253883081) (lf 215325) (lf 12528165338140))) (N (N (L 43324037 8879677144858654 43324037 43324037) (lf 8527424074368146) (lf 59095757) (lf 13420736819216)) (N (L 7258857692533894 27427641396 7258857692533894 7258857692533894) (lf 8471211551) (lf 61707947) (lf 14182024780864)) (N (L 19253271211016 8881883415887956 19253271211016 19253271211016) (lf 8177645701663880) (lf 25854391406680) (lf 33860679696)) (N (L 44388005 22860026916 44388005 44388005) (lf 7895689420968080) (lf 219447) (lf 12804923349020))) (N (N (L 52252295 6768203829113896 52252295 52252295) (lf 32930876053) (lf 117443) (lf 26213891100)) (N (L 27955371144 7190830493237302 27955371144 27955371144) (lf 101059) (lf 8882779749193900) (lf 54101582)) (N (L 49100435 31174217736 49100435 49100435) (lf 31863445189) (lf 26130210416748) (lf 7892864646271000)) (N (L 88621 27968708676 88621 88621) (lf 23517921840150) (lf 221513) (lf 13219120837660))) (N (N (L 22722974341 7190004517333036 22722974341 22722974341) (lf 48065193) (lf 61196997) (lf 14039999596062)) (N (L 4974933052512019460 7894518477127738 4974933052512019460 4974933052512019460) (lf 101959) (lf 17212950832818) (lf 20438855696)) (N (L 26147 27954552846 26147 26147) (lf 16383207115918) (lf 209815) (lf 7049676660438040)) (L 22055 59093717 213345 55617564))) (N (N (N (L 75403 7049402587835422 75403 75403) (lf 7933290003) (lf 113245) (lf 219513)) (N (L 73231 7190417907938356 73231 73231) (lf 17205419664538) (lf 27576905) (lf 47220276)) (N (L 40185491 30115151936 40185491 40185491) (lf 5912387943877872648) (lf 16868812368052) (lf 8878988071037968)) (N (L 12529537205382 100420 12529537205382 12529537205382) (lf 30253883025) (lf 215327) (lf 14177439071260))) (N (N (L 51726981 8881051534403614 51726981 51726981) (lf 15717393957) (lf 66435789) (lf 13426105548816)) (N (L 14177456166022 8881054487193652 14177456166022 14177456166022) (lf 25954186911) (lf 12815647313020972) (lf 17343530989632)) (N (L 56963721 19094576136 56963721 56963721) (lf 28088907) (lf 32831083) (lf 12802238986264)) (N (L 31317117577 8177090014781476 31317117577 31317117577) (lf 11970670340647444) (lf 220475) (lf 13768073439260))) (N (N (L 3359904261 7261197358891048 3359904261 3359904261) (lf 10915272581735462) (lf 118467) (lf 24176781340)) (N (L 12252775786643 25817546806 12252775786643 12252775786643) (lf 11428729413) (lf 122605) (lf 55617603)) (N (L 81439 8175849306094600 81439 81439) (lf 16245767640260) (lf 66448109) (lf 23125317656)) (N (L 28596779 32803711056 28596779 28596779) (lf 102039) (lf 215375) (lf 48788508))) (N (N (L 27022144137 25009615916 27022144137 27022144137) (lf 48059033) (lf 62245541) (lf 17343522076702)) (N (L 28635900563 27697650746 28635900563 28635900563) (lf 60658375) (lf 30729781) (lf 37763088)) (N (L 91811 22050523156 91811 91811) (lf 13040393805) (lf 206089) (lf 7472851201331224)) (L 32295 59093657 220075 6415121812836382))) (N (N (N (L 6836920372497540 8878989950086174 6836920372497540 6836920372497540) (lf 25146780339) (lf 25475613) (lf 211325)) (N (L 20725263 7261198969503796 20725263 20725263) (lf 97855) (lf 16042568028328) (lf 17343528368182)) (N (L 41758355 30117249096 41758355 41758355) (lf 31325522569) (lf 61031) (lf 7190825392963600)) (N (L 86569 121966 86569 86569) (lf 28105347729) (lf 199973) (lf 12392068042780))) (N (N (L 37556871 23129511976 37556871 37556871) (lf 47539877) (lf 24202299093072) (lf 13424765463576)) (N (L 21242383 33870116916 21242383 21242383) (lf 25819968670) (lf 34019333805) (lf 52528712)) (N (L 7616011 5851894024521736 7616011 7616011) (lf 61710027) (lf 66451179) (lf 17337741752344)) (N (L 15488523 8176265649489958 15488523 15488523) (lf 16796599290004) (lf 219457) (lf 17341499861020))) (N (N (L 9808654857 26887622696 9808654857 9808654857) (lf 50163379) (lf 120483) (lf 28505319452)) (N (L 3898878469 8880504999811126 3898878469 3898878469) (lf 28641168005) (lf 121553) (lf 58769475)) (N (L 19662099983374 22317386766 19662099983374 19662099983374) (lf 106063) (lf 129729) (lf 8878851705825304)) (N (L 28596773 8177093504442430 28596773 28596773) (lf 45653) (lf 218453) (lf 50364444))) (N (N (L 7048439726935172 28499290156 7048439726935172 7048439726935172) (lf 50680473) (lf 29151847) (lf 14594745608232)) (N (L 28635900549 7261750335934528 28635900549 28635900549) (lf 60657287) (lf 30722613) (lf 6766276462525456)) (N (L 24338846373 84004 24338846373 24338846373) (lf 13040393745) (lf 211225) (lf 27688737816)) (L 56847 47643 199017 8878027877404702)))) (N (N (N (N (L 75397 23126890526 75397 75397) (lf 33321) (lf 113355) (lf 205711)) (N (L 53288587 7049405540625460 53288587 53288587) (lf 25817075864) (lf 62770887) (lf 45172268)) (N (L 77335 27430787136 77335 77335) (lf 14114132549) (lf 32947153589) (lf 6345026066995216)) (N (L 8034429471640226 31182082086 8034429471640226 8034429471640226) (lf 30253883085) (lf 220441) (lf 33862776856))) (N (N (L 18949 7261196016713758 18949 18949) (lf 25146779283) (lf 24418845) (lf 221565)) (N (L 27824823947 8880229853466676 27824823947 27824823947) (lf 8740695583) (lf 62248619) (lf 13769707917376)) (N (L 19244814706696 33876408396 19244814706696 19244814706696) (lf 7614145052117128) (lf 25854391406680) (lf 27686640656)) (N (L 10766857 32810002536 10766857 10766857) (lf 30253879953) (lf 210231) (lf 17339889242140))) (N (N (L 43851399 7471616398224424 43851399 43851399) (lf 47532693) (lf 6381115388755739682) (lf 42807320)) (N (L 27955371144 8879268049220662 27955371144 27955371144) (lf 99907) (lf 62233261) (lf 53560908)) (N (L 41760403 25537051656 41760403 41760403) (lf 14651005509) (lf 129661) (lf 7188490004479000)) (N (L 16103487915146 25548061746 16103487915146 16103487915146) (lf 60999) (lf 211273) (lf 15417615608860))) (N (N (L 20573393541 30108860456 20573393541 20573393541) (lf 64843431) (lf 27576901) (lf 11566088996382)) (N (L 11416119813 8881879389356086 11416119813 11416119813) (lf 8036082504795268) (lf 65923827) (lf 6414020422152208)) (N (L 13078081645710 31981100046 13078081645710 13078081645710) (lf 16383207118022) (lf 204035) (lf 8878989144779800)) (L 61954730 45641 218459 54041628))) (N (N (N (L 75399 8878852511131678 75399 75399) (lf 20899322417168) (lf 104091) (lf 214393)) (N (L 11811345 7893830477048884 11811345 11811345) (lf 11056284949042202) (lf 8671741968485542) (lf 13218341486644)) (N (L 14430743 7895893671979072 14430743 14430743) (lf 5912387943877872708) (lf 17350255036628) (lf 24196966416)) (N (L 85543 31988440106 85543 85543) (lf 54894281) (lf 218397) (lf 13215362726940))) (N (N (L 51712645 25811255326 51712645 51712645) (lf 8527424342803602) (lf 66437853) (lf 26210220048)) (N (L 14175577117830 8880642170330164 14175577117830 14175577117830) (lf 16545311) (lf 8812479994762410) (lf 14594751899712)) (N (L 19253271209992 30120394836 19253271209992 19253271209992) (lf 8177645701662856) (lf 50496852056) (lf 11565283686424)) (N (L 22726658697 25544391716 22726658697 22726658697) (lf 109141) (lf 210235) (lf 13766999693340))) (N (N (L 6977933276680327 7894103744345128 6977933276680327 6977933276680327) (lf 16791892478100) (lf 117411) (lf 26216517660)) (N (L 54600328 7472305472045110 54600328 54600328) (lf 102083) (lf 62772943) (lf 17345813477460)) (N (L 49100427 31979527176 49100427 49100427) (lf 31867640517) (lf 26130210416732) (lf 8878027072098328)) (N (L 23083 31189946436 23083 23083) (lf 111303) (lf 212301) (lf 13768878748700))) (N (N (L 22722978441 24204306476 22722978441 22722978441) (lf 48065177) (lf 61196965) (lf 14044987168798)) (N (L 4974933053048890372 25818595386 4974933053048890372 4974933053048890372) (lf 20746823) (lf 125557) (lf 12388846811152)) (N (L 84643 31981100046 84643 84643) (lf 16383071587470) (lf 222127) (lf 25004373016)) (L 32299 56994505 215393 58769436))) (N (N (N (L 99979 7190140077239326 99979 99979) (lf 15450533427) (lf 25475669) (lf 221561)) (N (L 8135183 25011713076 8135183 8135183) (lf 17205419660442) (lf 27562537) (lf 51210292)) (N (L 41759383 33873262656 41759383 41759383) (lf 28104298121) (lf 17350251358388) (lf 24465402896)) (N (L 15829951401634 106576 15829951401634 15829951401634) (lf 54894225) (lf 217375) (lf 15414394371100))) (N (N (L 10228231 28495620126 10228231 10228231) (lf 15717393941) (lf 17347430951116) (lf 15419373043728)) (N (L 74257 28501387316 74257 74257) (lf 25954184863) (lf 12814616116631596) (lf 50415168)) (N (L 14863981684872 22047377416 14863981684872 14863981684872) (lf 54368971) (lf 32831035) (lf 14039194286104)) (N (L 15965644998792 25544916006 15965644998792 15965644998792) (lf 16797136956100) (lf 211265) (lf 14042952394780))) (N (N (L 5509489161 7894516061208616 5509489161 5509489161) (lf 10915272581735446) (lf 118435) (lf 26220194844)) (N (L 76309 8880230121902134 76309 76309) (lf 5840188786643076100) (lf 122601) (lf 55674452)) (N (L 19657937923086 8598061774306312 19657937923086 19657937923086) (lf 16247379040970) (lf 66443997) (lf 6415945641256984)) (N (L 23077 32004693096 23077 23077) (lf 33074285718) (lf 216399) (lf 14044563013660))) (N (N (L 5921439234722948 25814925356 5921439234722948 5921439234722948) (lf 50686633) (lf 64342725) (lf 51199006)) (N (L 24333593221 28502960186 24333593221 24333593221) (lf 52792967) (lf 32828005) (lf 6344063994313744)) (N (L 84517 25540197396 84517 84517) (lf 10892384785) (lf 198933) (lf 7895063669542936)) (L 56871 56988313 221537 6555859302240286))) (N (N (N (L 4613 24469072926 4613 4613) (lf 24609384083) (lf 24422989) (lf 212349)) (N (L 21378702987 7472305203609652 21378702987 21378702987) (lf 8740697655) (lf 29153899) (lf 47793718)) (N (L 48049811 33875359816 48049811 48049811) (lf 29180138121) (lf 60983) (lf 7261194137665552)) (N (L 10767909 125044 10767909 10767909) (lf 59089613) (lf 201009) (lf 12529507520540))) (N (N (L 39654023 6767791512250408 39654023 39654023) (lf 47539861) (lf 47270115416) (lf 14044985595928)) (N (L 8713 6768205708162102 8713 8713) (lf 25819966622) (lf 62245581) (lf 14595960645708)) (N (L 15481371 6907425195051016 15481371 15481371) (lf 54367883) (lf 66451131) (lf 39860248)) (N (L 28079659 31720003626 28079659 28079659) (lf 16797136160916) (lf 220481) (lf 47212572))) (N (N (L 4758337232222555140 27424495656 4758337232222555140 4758337232222555140) (lf 48064167) (lf 124611) (lf 30115938332)) (N (L 7121154581 27428165686 7121154581 7121154581) (lf 30791801541) (lf 119505) (lf 58820192)) (N (L 21381065870 22854259726 21381065870 21381065870) (lf 11759150178276422) (lf 115393) (lf 24199063576)) (N (L 31855040165 8601367556971582 31855040165 31855040165) (lf 23374361) (lf 210263) (lf 15420031537180))) (N (N (L 71179 30109909036 71179 71179) (lf 25817606312) (lf 27577895) (lf 15415736553507)) (N (L 12389946041476 7895069038252096 12389946041476 12389946041476) (lf 8106588688450694) (lf 30714421) (lf 8877338803584016)) (N (L 23264053893 31181557796 23264053893 23264053893) (lf 13040392777) (lf 213273) (lf 7895888303269912)) (L 29120039 63051 201065 22590017566)))))
set_option maxRecDepth 524288 in
private def p18668 : Prog := (q (q (q (q (packedGroup 6 0x30987961e3825a2c18b0a3048bea2e58c2a1898a625a3c5a6277876d296d576296568b04f814200e55b71f5885256d56531f580ba24b96515a1c85258b568309d954559fc752038826e1ea865959eca3e295567729b9485309c7d624b967629787923098c2a3048bea2e58b0a189824e16981ae1dc56771f580ba24b825a5198a5d30fcc4230f8a9d59cc8722b0566f08582b159ac84607094e9548c2de548566706b8775598c7ce2e8c92e2974adf2b78ba1597ca7a29d88c1596c8162088ab12e4cc222e4540b07094ea5028765595d50a0934b9b2c08c222dd85852c3cb0e1888b822e654e321181c209394e253a565358d8259593c22e592c0e209b54fb51f8a5d1c8c5e61c894f9591ca3e29755eb1f895e92e3d60a2e3564306f884658fc9fe523563b070948d58dc79629756332c58b712d5cb2a3088b56578548b211948958bc1d2522562b11b82a5589cb422b4c0022f48ad1588c83a09d951957aca1657a543f0b9943d587c216095556b2199569586c752066561702b8259584c0e2067560f1ea826d2eecbea2ee560b3148ba12bdca7e534425f0b98af5093c25e1e2824d581c8061fd82a5580c7361aa55ff5418b7557ec7ba07489fe211876957dd4be54f55f3087950d57bc5b61db469f2198a161a755531ef955157ac86654b55e741e840e43b55e30c884b50d2c21e12c834a09655df0859501576c1c20a955d708595d31549501573ca56563d58e30f55cb161958a571d4a62dc55c321481be54994e209555931f5959156fc76a56ed57629555b7070958107ac1fa07a803956cc24656bc2960b355ab27d9485569c27e54955a32198ab1567c66e209559b20786b1565c1e600e54831f193ca27f9481564c2565198a55563cc423064b1f2c78bea312558b29b952b27d8a9d293d52a2935587204881614a558327c876955fc542161557b26186b1531c81653155775038c1955cc0ce0308039521c7c620d948555bc4ae1468b522d8cc422d84b4f3148b4d528cc1a2954bbf3148bbe1e654771539476528556b1f88775559c9de2954b7f2e08b7d2ebcc122eb556326187461ab555f07089f2523555b02c8259555c54a161554b09d9549554c1c2095554f09d87c6552c83a21f8b232f58c522c8954715893c5550c9f629553db28f93d954fc7c654ec83a21f553714f858554cc75650e552f07d877554ac78e18a552706f82a54d0c5aa4d05523237830d4f7c56a4f7551f20e94b1536cb6e2de8c522fa8b222f994da0ac551b52c82162cdcbee0ac8b822cd5517216874222255133088b55543c83a1f294b2095950b2f795073088b01540d4760ac54ff2db8b7a3148bea2c88be60ac87fa21f54cf5338b2153ec14a1b454f7218877553cc5b21db54a308994a153bcbea2f954eb09f82a5539c2a6538cb162bf547309d821651c82b14fbd3ee09554df04b82b9536c78a21f54d729b8a9d534c43a14a54cf3148bd5532c56e531c2460b054c30a4813e0af548f1ef948d52fc58652ecbe62fa8b79526c1d252654b715c82464f754b31f2887d52bca6e0898426156851a2d88c422c982b152ac5e619654a73108c3d528c5460a282b1527cc461da8bb73088bb5526c846525c7b2524c76a50493c9523c76a0958bb32ec8c422bf548b1da8bb63088b1a0a954872a7887e500d40230f4b332fa8b312c5cc422c55483295947f2f98bea30a547b15393e251dc5862c88c522db54730a98b132c88c522c4546f08b93dd246c86216c8771245c7d609644cf24689161eb409b0b884fe13387ae246809951ac8ba22880820cc546730a8b3f2fa8b092cecb3e2ce54630448825517c94e0e2448b0ba8489511c8ee288448b069848a511545b2158775026c09a0cc5457042838d514c2ea12089d211545ef17b8039513c9762304c070a7829a00e4adf3148c152b1cac60004acb2b280011a7c7de1dd469b1a7869a209496b0968ade2c3493f20686ad23ec93e23e896a2238c0630c8bf1175c59a175544b02687ad302c08e0cc4b3f30d8b3d006c32a0cb801a22883952b6cada302494b0b7806a23d8315251c94625288252bdc94e0e3443306884312b5c59a01a88f617346b7166806a23d85d1076c1da2b58af51aac6b620386a9511c9d211654430b7806a23d831150fc9520e3543b21587da22241673148b21058c162006816550dc10a253839550ccc1e3088b7550bcc263048b9550ac7e61d38889509c02600188ee17452830d1833e4a054231c3941f19b86d1506c9560e354172a18a82230465f0a48039194c65e1e78651504cbda503cc422ec540b2ed8c222c654072c594033108bd94ffc5e61b653fb29f8ab14fdc9520e553f309693ef2c88c522be53eb29188c14f9c27e14645272568825148c52620885214f8c2764f4497b25e899223053df0a582c14f6c42612b465703a86554f5c7d629553d315393c54f3c26e03784fd4f2c7b220b887d4f1c2260ac48771f288750bdc1a611542d30b482f5013c04e00f927d) (packedGroup 6 0x39958330399831619d3224b884664be585f2ae84fa2af89065c08c02138985e27d883621f8bde2f18a5628f8f89618ca3e573585f3008fd5616c28e08e82c12f4ca022f4549320b9491615c75206756b30a396b152bc28a52b57033008abe13e8e763008abe1388fd25c0821e3e357035fd970160fc2165f14c0360f8c0213884fa2af8f0624189fe21181d25fe95bd300c1be4b84aeb24c80be2ba8c01614c21e5f1559327795915c1c7ba5c153db4f68b325cd56cb09096c9613c0b20934eeb1ee87ce3ba584b28f8f9556ec9f256e584729b8aa1610c7d602c96ed56ed5ba1d853db08993d92cccb322d6583f13e84ee080583b27d96754f6c55a4f6583720d95cd60cc9361d4865160bca3e47555cf27d95cd60ac9f627c9165609c98a0f558230eb839e4d6581f018981b23c8319605c5621559045241c7c624153ef08593ee59b49071ee87d63bf490324189021eb446b11a933d604ca3e38b580f0878255602c9fe20f95bd601c5aa1d9580328f91c95ffca5651f88795feca3e3b457f728f91d15fcc7d62f195062978796095541b14a941a148446b4c8846a4be57ef0e088c15fac7ba27c884256f57e70879591573d5ce56257e305f92691c7c5e61c786595ecc54e08994ff53f85852d1c83a54f94065d74adb5ec864925bcb462b6896d5f7c1be09554df08994dd504d41257e57db02b824d082c86a26186a1080c20a00382015f5c1c254357d327c8a552a7c9f22a757cf1d181915f2d67e5298b255f1c1be54357c304280392cec1c22ce57bf4f28bda50395b55eed40654757b72d38af95ecc05e17557af16888255eac13a0ab57a751797a351f93c95e7c5a61a9579b27c96f9537c562537579725681160e3579315782b52bdc2962bd578f0a2855e59b569702b96955e2c8e617357875b08c195e0c2760ac577f1cf94395dec5fe1eb4a5b29687615ddc85a1cf88895dcd73a0ab576f04b82b55dac8a62884b6b1468b6a31357672738a215d8c1324b256c32c594a65b0575f09d82a55d6c6662e246bf17786bd5d5c5d223986ad5d4c08e0cd574f24b96455d2c1361b0571f5c78ab1293c0b624b8a4d5d1d4ce21e574311489d95cfc20e0ab548328f94812f8cbae2f8573b1e486c15cdc55a0a293c55ccc21e5544c3716c8c352ead5062ea572f1e596915cacb92188572727787615c8c8420728a021da56f71f489de1df85a65bd86215c7c81a1ac571b01780f15c5cbae2cb5713095970f1e58a555c2cbb2093570757e89fe56e44432908442276570327f81ca56456ff0a5843a56c852a1488a86515569f00a81fd10fc23e10f543f042943d2eacb2a2ea969d5bed6ee51996a55bdc79209656f31e48621599c9de59956ef08782595bac5de1b045cb01785c95b9c0e606756e308582760ab56df0598bd621f56db50487615b5c83a21f82762f581660ab56d32d393d95adc82e27f96b55b3cbda21e56cb08e80395b1c2be0a585755b0d6062a7443f10f81a95afc8ee17354a355d876128bc66e1b34a2728b88962894b3b1ef89f221086071da948e5038796528441f28f87be27c88425a98c163068bbe50386061d842d30b48b3a10756bb19986c15adc87a50487695acc23a06a4ae721381c255485aa2b94ad32b48bc15abc60a2ef56375418bc61f59636554567f21494d558bc7d607095b6094cbb2094549704a8191517c9f25a9528301a88f60c64c530598bd622146bf19986bd310c0661734ae72ec87652b2c0be2b28ae530dc5e61924c33542951d308c1ae53d4057015805e1dc4c1f2778c0f06b87792fdc0621de4bf3211962d2fac7ee59f4bd320b94952f3c852549401b0b980192f2c2e65174b830d0928110cc2da10c44370b6843516bc59216b4b6b2e08b69202cbea2024acb30d8ac92e1cc362e1479b30887992f1cc223074acf3108acd2e7cc422e74b4b3108b492e2cc522e24b5f3148b5d178cbd21784aeb2f48ae92bccc0e2bc488f30c888d2b1cc322b1488f2fc888d2f0cbf6223480b2f388092e2cbc62024acf2f288091e6cbc21e645e32e285e1000cace00054f31f7886253c56ab08b82c15a9ca3e4f555ef21995ed593c7ee59354570b99455302c2e230254370b99435506c2e650653f70b993f50c6c2de0c643170b78315171c59a17145d316685d10c3c2de0c343130b783110c2c2de0c243370b883350e1c2e60e143330b883310cbc2e20cb432b0b883291a0c5a21a045cb16685c9173c59a17345ff16785fd0e5c2e60e5438b0b983890e4c2e60e4438f0b9838d116c2ea116445f0ba845d115c2ea11542f70ba82f51ccc7e61cc55b315c95b15a8c22a09b45eb17a87ad5a7c2ae5a6c8021b0569708796931f2825a54288755a1c66e1ab496b25a8bed58fc21e12d55ef28495ed527c1ca58f4b0724b8b05309c9621aa4b0b2808b091ccc85a1cc8889304c85253a4be728096852c2c8522c24b972ee8c492c2ca9e074949d2c0d4b22f98bde2fa8c2230a8b025944b0702e87d6)) (q (packedGroup 6 0x62ac9620f358a723c8315628c55e47c589f24b883e16a94a1626c7c620c89fe5b6589750094d5624c7c621f8bde2f195065c456db1bf85aa5b68879623c8f228856f308596f1114d766288845214a588b27f8769621c376147588320c94b161fc05609b587b563878561dc54e1519191236c8da411587316195022dc880652995295f7d5c61fd549f5f7879652754ab1f9871a52a586f5c586c161ac422127549f20f949d607c7d6297522328f91a9451d14627d89f244f514745189fe488580b16787ad5a8c7e207996a1528c7ba5285807111972308a81a9583c79e58348db1519721196c65a19388da1754a531d288891e1ca521e18a61528d4a22984ce73398cea00e57e721285aa56e57df1f581ca60257bb1d4985d5d7c72a222879e1e986d220782bd5cbc83e601572314f903d5bec21e5f756f31f596155bbc7d65be56b71f196b52b8c79e2b856cf1f596455a4c7d65bb568b20e975d3bac7d63ba566704283852bdc5722bd563b1ef972157bc22e4f74a9b1f68a9955ec49a607555f1f795ed545c3720f34be7214955d28ec6da1b585f628e4b0b2f988062c254fb0a58a7e21a8825517c2960af53f71f688561db538b16685a221687421a8535716688be22687e21dc876e07d8a214a2cb961fd4b832a288251c7c7524e243bb0ee8b824d5834e4a2420b1d182090f1c71e0f146571fb859a167893619553bf29f8825082c59a16882094e2c59a16780e21fb864d465c59a168886a55e4aa73658d7a16a8dad2a6c8561dc47f72a687f62a9508b422892e46553870ba82e614c537f130857d4d6c3520eb907949ec28a59b5123237836a447c05a0c451172628ab1244c9120cb511302383290ccc0820cc510f02083293dbc08224283313dacffe158909534acab22b04d1b157905d32ac5523ff4ca705b8161328c10a4fd44ab12a93be0f9938512ac3de0fd9389129c4aa1e584a5314caba2664c371fa9515307c1321be8c520ad4bfb17786f21b04b372748455268c9a217c86cd2bbc86219b871225f85be1a8463b18e88da01785d12b8c7aa18c826d2b1c7c21bc887923ec7c222148c723188f928ac7821e48b3621e4967091856e0b249331f880ce07c826d232c83a52f887d1c7c3d60e243bb0d483460d592790eac8f21248a290e9c3a60ea83b90e9d3620e9937d0c3c8f20c343bb0ee935919ac1c614145e301c850516bd7460ab41df2c596cd054d7ba56940ff15583224c240ab23a830d01cc4fa13b80723af40a71fc8879022c9361c7407323285a616681522af866a1f285ae071875e13b84e20ce80723c58ca632a8ca23778f663488a3e0878ae23da8bd62f68bde1f782da16e8b4e2f195062468f6e5a996465bb8256205882a219870602a80a63de89e217884b212d81a214e81de61682c60b08aee0228ac603f8039232c1522af866a1f281c613b84e2232816e3d98d220878ae23da8bde1f78bc654196a63078255232c152346488f20c8879054c07213b888e387414f054814e00e488f2af866a223821e1f2951e2f7950605f8259223cabe19a81c613b84e2232888e0489111223d51e2f795062e48bc620e87ca22348cb1b887061c286fa444910e30d9115223c862232888e06b8eb6093879602c8a5644389de53c48cb1f285a616c910e02c96f25a4488f1f287721df87de277910e29580b25cb45e32e788ca23f85e224c86962fe89662234d231f2870a02c888654296ed346c4ee01c8ddd2b8c7ca547887e2218dde20c870a3db82da3da479b018877d182c06201a8771046d4fa21e40bf2778c0101cc4ee138912628f821e2af866a1f281c613b833a3df950e54781b206e8bde2f19506297825a1e68d2234a816e01c860a45480be0b68ae2456811a2b14d1716c9831246cbc65418d190b6c7de53c891a27781ae34542d70b582da12c45af2af866a07184fa13b84e24498ebe2ae917a0898a3e1f1883621f8bd62f781662f19506591825a24880a23df82760ab812a4478e1e06687461d4915a16b9151447c0a202c813245491621f7871d30dc9361f78c353ddcb2a17787993adc7d60954d1b1f596a65998255345ca3e5f94bff2388a212f0c8621df4b87204881614b4a97133833529ac98e0f34a3b19f803928dc7de24648cf0f6851d19ac4ee45d465f616968a181d85a0b282c6090865d071c6062af84ee0718eb645984e24478aba45c884227c821e58e8f75178c66619a8bbe2f0807217841c713b8606071916d16bc6fe20d87ca5ab9691071ceb61f284ee18184e20ce882e4f28bda2f7940e5298bc644889f25178a561d8876a2988d16346879628d8a3a07185ae18386165a445af23389322fe8bfe2238b8629a85ae2598a95448ceb62ae860613b84e2448821e5f58f79617c0e60664eb713b8aba1818abe13e84e23ad8eb23ab8eba2418a3e27c97a229557030a582c5300d6a651f951d051c5f605186d1181d70213e8abe241985e30089fe20b81ca1814c035c0985e13e8c021389482) (q (packedGroup 6 0x10c00201d85ca51e804227c84de46488525714043000947a01d85ca13780520a0873e010428350e868d010d47a01d85ca1c98042075c1d646d40531d5943a472404321487ea092846221581f62a6877623b89de28385ce5a8845e5718041000c07609285ca118828210780021378f95000c9f221087ba28f854e089967a56e97ea305859201481662d38bbe4f482ba0b58001107c0761fa977617280761fa82821ee89f209d948a06b84de51e884210791be10c86930488e2d10cc4de13d909662791b22fa80e22488ae219385a6528441f137875613d8e2e10690950a0c2823f680761fa9776107428350e873e0a0441f0a08076172947a13791c90a0c51201d87ea09285ca118943a21581f61378a9a1dd88ee17396a2514804254c8a523f18f9637a87263dd8fcd010d47a4c892724b884320688042076c1da2d0407701d873e1cc943a3ba8a6208582821a38be63f1841e3e5468f472947a3f6428308585ca1a389f22f98fc61a480ba24b82811a3c2161a38fd9298c5ca01d873e1cc943a3ba8f063bc8e7e51e8ed2298892e1368ea1298c9f221094a229885a630694a630987f50a1d4960ae407701d8ef6085828650e95321b887261d2970d0a1d2462f98fc901dc5ca01d828645a8a921d28f7a4d2c41637a4f7b5b98bb71038f512a4cfda27c8fc63de989e1a4c4da3d4468f09d95d10a1ce7e0a1874a3c18e7e09d89f21ee884a154932e1a395010a1cf0627c87ba21298be1d88bb631187f6048869237687564cb407750e95321b887261d28a9201d8dea3f382863f14a9339f812237646bf1b986bd01dd43a1b8855209d95021618b6e2dc8b7652980762f1934e2a49349172d35217291795cac7c651955832109581172d352172841638745cb1608ac217293524568c365df8ebe45b82162f98f7d4d4c5824d48ac15aec92e1e153535ae977e4d4570f39292320a192414d4d3524988bf23f856bb4d485ca49356a721094d5592c1ae2d155d75ca8bdd539d7e659e48e3289881a204976616f88e21a8546720d887d516c836511c7c65ff4f7704c87ce28f854e0898f760ae428708582854d4c55227d85862dd8bc64d398721fe95014d3c78a5c3518b46295014d2c84a2e2868a2a853471dc94461dd4e170d49331264c41638545cb17289923df812238745cb16085ca2c2d5322b040772e794a62c280761fd52e715482b52c2c84a2a887fe1a549932c2855227d8992161918b2dd91731e2946539cc55257d4b0b46285ca4998fe254c81223964ae709d85520ac45cb46285ca45b8a2639c85ca2c28fda51e89f64728ae60808f063aec1be4b94ae748d84ea431892e2b9934e26d86924d44b0b17292612b9d34a26f934d172ce7228985ca08087ba2b989f24b98eba2c2985d3aed1723df4ae71ee8fe25a9914e3ae82162b94f7b1ee8f965168fc5172c7ba39c8a265ae89f23de82762c2947a52281ae5ec87ea1a1915244985aa08d9346172826d3ded6ba39c8f7e27c979a3e58fc613a989e3d44bf31ee89fe2fc4e735928f7a39c8f723ac916b09d95d539cd64a3de916a0808a2627d92e639c81be3c14e732128e7215498e145acf0245a8fd608581be09d884e527d4e63ad4f7b59282023de89f228992e652798db3df985f0708ebd527c7ba2c291735278e7d3dec5825a98f7a45c8eba07082760858eb62be850e05982ae048812a386874e61756a71ee949e27f8bf239e564b592916e5a98a2627d933d5a9d262592d6ba5a9964a3df947a449564b08d89f21ee87ee3df8276522841606b964a38756a75ae8a265ec89f21d2934a15489f220f87ba264868f5a987961a395b95ecc5822b056bb5ae89fe45e56bb45e87ba3f88bf309d8bf1470c6ea5ae518b1609671389c7c65ec41d747191c238981d6462582b16a87ba20f87615f9cc2e2df8585022c0ea022525b496982a45c45eb29185e9171c8e6171579b1538226264525b118982a27f9259296c7ba29655c715194d657185855a3d41620941d704c8666212828a1518a6e07582b5519cbc65c3545b28f97e5107c41e5e64bab1f694592b6c2fa14245ef16785ed1c6c9f663645e71c685e61f98ada52a4af32f18b92298968e187428702c81321778baa2454283298946624541d72b38b2501dc5a627793f5000c0760a082860008af207558eb15391d15f7c2fa60956a75f78585264c84a61c446f28489922ac425728f87d62db8b762d38bc654184ae5a9846e09558e702e82595dac8925da58e308598712dacb6a53558df26e819d288c89a22f8a21602c8aa22f8a4a6024b8322f88b61688b81636c9f245b55bf1ee95bd1b7c6de26c86d1615c0e261558d712398d30188315116c06262b41a70698459272cad64fd46372728a222248a49025c32a0cb809613345cf18d805617341170458395633c2de0b983c1632c2fa0f558c7069847e11555831ee9581630c1321b058bf3c185aa3bc588f274988d62ec9f662458b7028819962cc6ea22358af23a8319) (packedGroup 6 0x1dc89de16f8ba321a956116fc5a61f3866e16f862624b8f4642a883a2dec6f25758ac5189c7ce1e1942e18945bf19c866e16685da1778d5a16f42af1878f7a30d80520ab92292c8cb2221e42af1878f7a1d18be6296861e261874652887ce21a80522de827620e887e2f58bde059960a2f1818e1ab812a198866e0ab8bfa1e58ba242a45bf08d87e216f87ae29093e905ad4a21f38f7a1878c360148fae05a80de53f91a242b8a3e24b92e105ac0523de861e30d922a3eb8a5a3de861e57a94a2180886a01482aa1d1898606386aa1ab866e19d816a50993fa5368b793ebc4de3de4fa317c87ad187ca5a014861e1e3cab648a461f014878e1878fa23eb919a52092093ebcfa2187878e52880521bf8832626919e1f1887a2f581665a08fb13e8c61e21c94a218095021f18f7a014913644286fe20c822628f887a2f58bde2ef8bc61778fa244e80de1cb819d187c78e21c94a25408f7a014861e41f920a3eb913350493c941fc0523de887254094a21e3861e6269225187c7c644d913e1bf883216a887a2f784ea2f18b9241f892e546861d1e3c052483878e52887c601486fe20c887a2f68bde2c58bc63ee8a5a0148f7a1f887c644c89de59e91a944cc86644c478f014920e0148f7a5288a5a21984ea1f188321bf887a2f78bc642d892e297878e1f186fe20c887a2f787e22bc54a352898563de513344c8775546c78e2975503014922a53fcb7a09d87c620e887e2f5816655180523de84de46a54db1f1883a21f8bd605991aa5cd91dd528c052481549708a81e209b548b085964151dc55e45f541f15796213deca5a2ad80523b98b7a014922a09d82165478bd605982ae04a8bde54187d606280a20964edb0398ed939cc7761df87de2b54e6f170877d2fcc82e07289fe6244bb723985d52dec0523ee4b471ba9219014ce7239b80522ed8a5a5078ab60378b461618b7a53b953e3ba4b4751e827663a912654f8b462fc8bd606b91ca05987e209b8f7a062541f2ed84ea39b4e732ed84f639bca5a2ad805239c85523c282765774e2721a8e6d014ca5a2ad8fde0148bb613a8e25014ca5a2ad80523f785521f38e7e08594fd4f8c1ae53a4bb72ed8a5a2ad840e4334bb739c8bb53efc7725af8775018c0620c24e6f26193f9014ca5a2ad80526158e6d3bad47a474429b0788299389ce263e54e6f48e8e723f142875368585014ca5a2ad805101dc9de2ea405301d8f0a01d80521f5828601d805215487d60858a5a10390ce5ee812a0ae8b2a541961e06b869e3f795524974d1728197410a1c21645d8fde06f82765878afa2bf81662c582ae0a9812a213924a1ce819501dc05201d8552103828657d8e5d0a1c7c603997ba04a82862f5953e21f88323b68e6d0a1c1660ad827639f40771f1805201d82866208eea1038fca3458f510a1c5520858bd62f78166541825a02887520a14eef0ba82e61484eeb54f93ca3f64edb1ce819d10cca1656840533b6805210c8eee3ef82760708ecf15493ed10ccef24f28bde54182165548fc5014c05248e8fc63bc82165f19151014d23a48d8eda29680523b18fc610c91e13b1c86628589ba4fe40533b68ece3f1953e2f58bde05995064f8827601484da3b1405308580513b6c7c61f58eed3b3d23648e8a5a2198a163b389864fe8fc610c80763b64ecf2968fc610c953e2f581665928866285877e2b5850a3b38eda2b9c2162b94ecf10e849d2c2cb0a1a34a5b3ba8a5a5078ecd30fca6e2108c3d507cc362b053f31f18b22519535326383d5051c1463014a5b0008a5a48352e35918b0b3058b4e4624a5b2b08ece2128b0a00087564d4922248989f24b8920616a8a5a24b8be642d52e31fa884a03892e14f4d5fa45252e31ee89f248891aa59e822630592e256e53533b38b0a00084ea4d49856481922662790b5188c5de1b986214d4cb0a00089f24894ecf0008ece3b952e31698bbe176864d46dd6a200e518b0898562578513306b96893e8d13241f868e4424f9f27d96792d5c2261588b565514f7b04a973d3b3cece3bac00248b4ecf3b382160008eea1d5943a489962e3ddc0a20674eeb000967248a4ecf0008fb9378c7165074c2751581952fac55a2984b432d08c292f9c0de0674b4353b97292b8c2164fc82ad2a4c9f259d4a0f2838441298c8365464a531ee97d11a3c7ce5d345cf1d1819d172c2160898ecd0a6c29a60145935d586a5107d6321614003000841e164947a475459317284de10782765ec80021548f0e08587d659b93ee2ca81c2541926224587da21595322948e5a02c923d153c74250e443315188c9107c0023f842d721089f253542831d186a9076d18a16141d706881d901dc55258840530ab825a04a98b5010c74606540035ec800201080521078fa9014c07617284de0a0873e01d85ca000804213782821c987560b5828a151947601481d50b5cf821d587261d282d5107c9f221095c50b5cfa23788f763e740531fa885607d8a9a1dd88ee173826e0839501)))) (q (q (packedGroup 6 0x2ae90ed1c8c2be2078721110ca0a11053172ad9101490d56243b52330878a3e5b396ae5a451e71fa9775462c12e5b550f72af90ed1d3d0f246290f61d3961143dd0f2384873243d81223d851bf08b85760b0518b43c8f622ad874a50e8eaa4408b3a43e4e4b1548e493ebc60a6064b1351295d50acc2765a28b120ac452714985352c8c83a09d8b21392c2761ef94b9364c7ca5be4d8f1f28d8b0879615174c8621744b334628b3253746070cb91120ca88aa00186050a8c02e00d82a25eb47071c19695072c1ca3eb4c4f09d82165704b0f09d93ed2b2c7e21db43a30e893151e1cdde27d8de5146c39e4c5427b22c899903cc60203c40eb16080ea41980525d040eb1608d8a36487863bd87d63f2851a492975e20e953e2f68c4e2c580ea54391720a98b0e084821a00f827a2b240eb16087863bd975e42f80ea3f281be45684da5d94b0f16087863bd851a4928fca54f8c4e3928bde5418bda2c58bd6582883a1f5950e45c97f253a82a6603879218691e620091be56c812a05286c249040eb03a924e2c38ab64924b0f1e18ef641a8fc9095c21e09547873f297421e1915a13d840e42f4787146924a54f8bda503822e03a924e3658d8e57d95fa14e9246197886658b451b03a8ab649340eb3f28a8e16080ea3bd8b3a4918ac203a8ef61f5943a1b887561d28726392923249080b2177851a2778baa2c393f5146c0ea3bd8a8e00090665bb91be52d851903aca8e03a915a27d94e6146c51a47940eb2a385822b084de46f878603a576f2dd95551e1c9de27c878649154e749389f603a8002539576715291bd5d7c40e48357572bd8ac1539d1be52d9065313c416483451b59f8c4e2df957d03aca8e0009066128840e42f851a03a91e649294bf51b953e14e94bd03ad1be28f8a8e000906614691e651b853a03a92321f394e503ac7ea2a38002419822e21480ea09b81ae56f9756491451b14f851a13d91595d5d43a1d597431058e492c7cb1e304478721597422ea81ae3f288525e188565d0878650e874a48c87ce24b967a42f84ea46f574f2a380015d0c9de27d94d6456491b08789191e6c06a1e646c717786f61b1444329d84411d9c1c21d9573f27c94915cbc85206f98b92c3c1ae1698b0d5c7c6f65ba4b0f2c3824d5bdd6f606b824d5a9c866209480b29b89f22028c4a5a956d3154976d595c86a265971d587c8f25874047011804d45cd65621f506b52f951d406d06a406483f20f95bd37cc22e0af4b670008df1146ca6e27d842628f851a1fe952a5738c3a1e296d1146ca3e146956e45c8b65406d01a407506b27d89fe41a501b27c901918bc62e02185fd5c5c14a2594b9727c967e2e595815c4c2920af40c303080e20989779026c09a025545f08b945d5c3c92e1bc81195c2ca6e62153e729b93e55b7ca3e5364b6b29b8b6944dc7ca44d858525fc97e2304b7b1f085de2de40570158fbd223c6ea22395c62f5490b2428c09145d3261459315026c4ca02656c726386a95afc2762d556a30fb92b95a6c3be44849c74be833e4c144372718435556c7d255640cb1fb85ee00e80ca193406701986a558ec28e0af551b072970a58e472b1ca951928ac13a15482b628a986d08cc23205082bd5a3c01e00a815d59bc922046c7c604645af09d87c620e85ad592c9f651641df1f1883a0779689590c7c65b554075018c1158cc05a237831558bc7e207c987d587c49a63456030428395578c07a03c952f002815d4d8c3ae4d8462b1e2879218a54d71f8952d0e4c9560e45393109939101dc8522c594a630494d606b8075577c49262953630ed9361575c4ce5de55d32558389220c8321c18881571c8325d655a362f8ef5564c22e5b1950155dc582014556315088c9178c5e2140551b052975e20388161b487aa0af550308b82c953fc94e51554db1f1983552ec1c24fb54a35cd9483533972916fc2ba0ad878a16f47f31be913e2f587f119ac66a14048db61d88d9256c7b65cb41172568115293c7ce293542f1f59711509c83662594651fcc1321be942622187fa1fc87820ad971663046b326386b1509c6fa220913e2f5541326f93eb26d86a94b8d57a1168ab1482cbe21b0513f582816604c82ba0ad87925a6513b08582b93ebc7c63eb513752e8885442c8325b7816942ac98e1ab507f26196013edc9962ac4faf20b98892bbd4022a84a5b19b87121ab493724d8649174c66e1c489a217448ef1708771189c1ae564461f19c838d05ac28a05a40a72cb81662eb8bd602986c10abc6fa20c887a2f5816658282ad174caee5a345bf1fe88790abc66604c977105ac12e5e4405329680523de861e30d94a205a82ae02880de16f91420998c3642b892e3ed85d248789fe57e95761e145d330d90ae24b886a1f894f61dc89de1698626177921219b8ba116fc5be3de82ae5288602296861e033886a1d189862e886aa20685d223b8ab116fcf7a0ab80de05a84fe3de82ae0998a5a0148f7a18794a20ab80de1f880a221a94f6) (packedGroup 6 0x33b822e20a83361fa94b6602433736f8cee16380a60cd95ee3524337029833635241ff07f877d0cdc56a00b80265c0815e52d864a19a847e009801613b80fa22688aa24e864a2ae94b60cd93de083859a19596160c483ba3278cfa5f58c75195c8721958d99192d3de1e994b615a859a00d869621b882d11fc82a15a864a27793de1e987d211f88851f4caba1f448871a587de20b464b20a864a1a587de20b87de15a859a00d94b621bc47e1258772514958511fc59a1de876e11f958520bc59a005803607f8a221de464b20a8d9a21b94b61928d363008cb9192d3de1e994b61f1859a167882e1af8cae28f94461b886ea192941232d486f20a859a16788c64f787a621b8c5a1ce93ea192486f1f18d9a1be886e22148c71f18d9a31f98b221bcbde2f187c652d967a31e482b0298d491afc1c2524458f33b80a635288721638ac21a5c866490458f163924259c458f21c8ac221b882a36685a253e8a8e1f1858e3158dae3658cca19986ea62c8bd62f68bde5828b9e5038bc654195fa34b8af63508a3e59e973229789e632587ee2a98d7a1a586be04988c521bc7c621c8d9a24d8dae36598b22f68bde503950621b8cca57e8d2e2bd980a350822e5cc8c9529acdae3718cca2ce8c9524dc5a253e9671223cbee1f9cb7e555475b11595851bbc5a221793bd1acc2760ad44ab09d8bcd0ffc21609d97a90a0c54a41a416b20e95d903bc1ae2778b1d029d38a36f80a603b8d9a332816a2ae8282321883a09f87c61668a9259d972a32089de2f68b160ff82a631f81ae2f042835478bda20e828212a86b10a0c59a16887460a086a625888625298b1609f82a6070984636746b320e8bda2c595a61668d8659d8a9230489de35f81ae1de87de35d8b0201c8cf512acbd609f93ee57143ff09f8a6e223416b31c8cca029938a03b8d9a05a8c9620e87c61be887a2f6940e16685a204783fe2ae8dc656d812234286b235f43ff0ff886a0488d950ffc83a04787c621e8bda503851222d802e371886e56d8d0a0e58a6905ac83a1f186fa21e8bda2c5859a2ae8dc659d812230489de06b877e2188d95029ccca0ff816a36684aa1c7827e1f18cee35e85de1bc855e04e80a60ad44ab03b851222d88be00b88aa226839626986ee15b94c62ae935628787d212a46ef05a80ee08b871e602802622a8336005889a13e84f209a893a0c583ba34143ff4e28dbd05ad38a36f86ee03b8d9a31c83fe1f9816a1578c9905ac6fa1f1883a21e8bd6059816a2ae87591f9c6fa1f187e620e887a2f5913e33b47e751287c63078c991d6ccde33a96122a48ce10ffcc7252e80ee1448d9a22d802e22a802615b81360cd839605789a64ae92be0ff92cd1bbd38a36686ee0a2875a1f182ae31c475b32f812231b46ef1bb87ee1d6940a318475b0488cc91bbcd9a03b938a1bb87ba2ae93ee1d68c5e31b827e223475b4fb875e1a1886e1ee85122e08272223812232f46ef1a1938a1d680ee50a87e21bb8aba4d5881624d87e51bbcd9a00b80260aa815a31c86ee5d8542b32e8122394540b03b822e602856e52e538b2af80ed24dd4ca57547e7326812231847d336b89f237146573718d4236f8d9636b8a3e1ba89f2516441b0d998d503bc7d235c841a03b8cca193c7c655840ef332859a005859e0098dbe1f989361d280ee1d4859a16787e61938c9602894e236b885650a441b195871e31c841a341532b0be836d2c7cb1e59f480b1058e511f4cd9a58c8d7a33296961f487561668d964e289b64ca9332183932d1f4d6961d5880a1f4943a502480b2ad884e199827e3258f5e36b880a371540b36b884e16a94095a5d52e365812231c552f16685a254b563335e8d7236f8cca1f09561585c7465b15613218935557fc6e619985de5d2558f1f888661dc46c31b9866617786be0fe86c103bc0ee1934a5327c8a52563967d575c22e60255c30708b9555eca9a55e93f554bc85a1cf86a524dc59a16787e61d28935539c7b25b654bb00b802608b815e0b2544f5d19781512c28a09f8c994fbca6e371530b1f5953657f980d490ca7e4904c3f29489f230f8c19490c2965eb50f31f1973d3d7c8564d54ec70da9631344c0d60674d0f15091f12e3c7d63134b53219876d1d3c9825134007081800654b462317785aa19986222e386c1129cd0e41e84a20c8874e181930a15584a6087907a1d38d0e0c88d1243a865e0a5800a50684222af8a3e43f84b22d68f6253b951d129c4a63aa474f14e907a0c884a63aa821e28f84b62d68b4e53b8c161a3874e43f951e3d844a76158ec613c907a57b90ea0c8855643784261298b522d38b6230593e61a38f5d3b1cf624c5910243f8ec63aa90f24398aba43b953e2fb8b7e54d94be43a50f33b18eaa13a8aba5794ec71f28ec643994b643a8aba4904ec75478bde54187ca0878d924378ec641e95f206b81c209690fa02e869e43c4ec75478bde5418d92437821e2fb8b7e1f2807243b95365f5825a43a90fa0288ec60674a0b)) (q (packedGroup 6 0x52184f21c643871ad83c90ddc3760e1496f02c8b79241d53e234c55e068cbd62f68b5e2c594a606848cb29b9261075c1d602f8c7623248cf2348a6e09f970a4f9851e10d837e25b48cb21c890623388ca4894c771358c75233c54248943730dc8c79075c0be23391ca3c181d648948cf23380bd31dd16e0548f05233d1ca2ae827e3c1951e0878bd64988b4e2d7855628f8a6e23384b5223c88e3c140bf3f691ee02f8c763208c8525fc97225f4c8732194b641b4c8748995f614e854a51b9031320cc7602f924609d9226154953e1038bd643181665b486b2394812a03797cd31fd616252935131dc0be1398c7531ed4a662a8aa131dd5ee41b954e47244ab1ad935102fcfda47b80be52d84a931bd51e2f68b1620e8c6e45b88025494c6f5478bd6582916e49495f65f1879231b44ab12a8f065478bd605992262b9906d31bc3f61b244ab12a91ed31acbda54e44ab02f94b612a488f45b972e49844ab02f84d63c18aba5478bda2c581c7498906e12a916d02fc0be31a8f060719246223919e101840e4388c6e423488f31d8fd63ec87ca223946531dc28248941c74728fda3c181c65478bde5418bc65b396920d590c531bc2fa4d44c6b02f8c6a3dc8fd62a68f8931acc6e02f8c6a471972e4464c6f02f8eb23c08a9a3b240bf4918fda3c191ca47b886a26180be4fe4c6b5478bde5418d9245b4c635428d8d304c88e54f41a309f93e6214967e304962a0684c5f15b865d2c4cb121338a49316c7ea08b826d315d8220f0907923ec6fe23e4c47052872e0654aeb1f29171015c7e20998055030c26a03042a30008c1605282a123fc06e23f8ae90fed3820fe92d514cca7e14c4c171688c15307c59e16886ce000495325489a5305c59e00c80011b4d8a241c46271bf86250e7c39e0e1420715591d100cc72e1b44013004803208143a31f88c150e1c3a24c641130e1966604482bd305c8664a08fae2d44c0f219877d2fac05a0c24bb713383312e7ca7e2e0c86a3ed4b6b1f196792d8c8960c54b4309f8b692c9d0863ff8ea22e390d1192c8664fe45474298556425442b10a8ff63fb8f123fa8a8e1928e822d0854613c8ff1192c21e09f883629b8cce3348a3e5ca96762f58bda2f789e227b950e2d38b5e5298bc654181b206e8aa25b39692155851e12d81022508bcd10ad09610a909e3d082764fc442b4258a8e0aa8b823d28b4251e90ae214855a10a94722e7442b3408cfe51e90ae28f8852156828a29b822619289e227b8bb63058afa30e8aa25cd8b262ca8b6254493e6147842a25084f23a696925b381ba12d81022f3c06e2f0c8fe2b44bb7059927a2e7c4f23a64b8352890952d0d0862d090a642594ae3ff4b434288ffa4f690911abc98e58587464d483ce1ad81161ab40075a380050e2c852527429f0e397960e2829e20948db2368b4215585624104b4351d9025151c53e57d42870a285460a1418721496c105ed3f63108ba905dc17a4a581764b2417b05e818649a49db11289d92c7c5561579011145c5164c84b1b61e967d002c00a5a744d313384d12bcc1362fe4aa755191052a6c7c627d8b4259e4a971388e5d29ac28a2fa415320e8151297c00e03d41d71f2853e23241a3068804a0758435290d57209b4a2b27d952a3128c462cf8bc650b4a231f89345287c08e2a5433f4db833e0d183424d793963b1928d279c70e5a1493706082d1017c05e2ed46af21886ad1dbcad6587876d23bc0ea4834157009802e05548c7042815522fcbc6541965122ac9f260a47d321087d11afc7b21af48871f5980d1cec73a344470720c87051d9c7be1d9486f20c94e5011c0a201146572a0865520bcc0a228945520ac7ce2bc47d31ee95b91bbc7d655046572908d15192d7ca5cd462720e944d16bc22e163c932197447f0d995dd0f6c86223b43370cd93120f993010cdc3ee0f6931d082d3060fb933904cd05a27c9051029c56a0529701000cd9a0298cca0cd800254f8bd60598d7209d813a4b94003029820a332833609d8132000847e35a8c861638e4a367458f32187d61668a9a06b8ecd11fc20a04c8a6a0298cca214820a0cd813200082761668a9a4fd81ae27782a62c68bc6541942e32540030008d6104ccdbe36680a60828cca0cd82aa22f802e22680263d78a1e014815a11f8d6a3578c6a27c81324b4447f0148c72048952e03a4337332820a2af83361638dc636f8a2234b953e2f68b16166913256a960611f8dad163c4f20cd447f1f88c0d0cdcd9a0298cca2af8c9611f8dbd0abc2260cd420b16386262ad858e0298d9a0ab8aba0828d6235587c619986ea62c8bd6582813a5ce85ad0abc0a609d8ab61638d9a2ae91963588d5631a87c60ab46272ae8cb1163cab60298d9a36f87c6332827654e8bd6059858e03a820a5b48c71163c83a09d86661ba8a2911fc2160cdc13a59040a70298d4a0cd8cee52d8cee11f858e08382961bb8c961668a6a3508a9a4fd8a3e189458f33b980a1f6847e0a586ee29a447f) (q (packedGroup 6 0x5e747d327c88461db858223f85761fa87d228f95be30f84d206b90463518d4a6168a411f4ce2e40f912634f9592616894101dc8a21058a0e1db87ba27c8b3a01d87d21f989d11f4cdda5fe840610387d23aa8ea2169983258595a1283c76e28394b6286c4de4084a0f22894b622e49d338b903e4498d3e517897b0a68941246c1c2523879656f48ff2ce97fa30f8edd22ece962ce9075228c76e01d858201b87ea2288e521d58052369906e45b888a20584de5aa823215d829a23f48a301d806e4798122491476f2ad80761db8462220ca264cf476f27f89f6498462f22888ba22c8a4a1eb809218b91b510ed65e25e40772ad80750e2c58650c93d502dc0b202d8ea101dc91a2208076215943a1d2838a08d962e1f697763ef89ba1d5843a10584ea1f688561db83d604483a6384407750e875610e841601d48073078a39121c486623476721187651f3c1c63ec478b1f88789181c7d648c42e30b886050e2d43a1d5838a1058b6651e888237f438b50e875610e8416215838a08b962e50e87da5dd874a3ef81f63968e4621498121f38e365738e1d0e2d43a1d5843a1058bc210e841627488561f6838a20149d33748bf6373407701d8dd910ed43a1d5891a10e94b6105974e380443b10e891b105943a1d58e59220d74e105943a1d58e0110ed43a105843a1d58bd110ec41650e88561f6843a08b945e58b812a5dd87561d287263ef981207d8e1e03a8e4639387ce2a88ade550443b105977e50e8756306843a376469305c97e116dc9d2288407701d957e134c41638d40772dc8b7601d8bc65418e3604880ea13489de2ea94f206b984e47844d3061934e06b955a28d91e110ec58223b88561f684d20488c7210e8a1a4fd85b63918b061368e09134c69221587da2468b761618122220443b0a588561f6843a09185723bb84d22a08a0d308c5524084c1b3768102387452715091f5134c52629184d12f0cdd638a8bc238c48072018e212fdc0762dc95351f9d67a1f98c2d2f4ce0251e8e2d2f0c8561f6891a2dd9535201c0762dc957d0e2c91a5db410327d810206f8806061838a306934d111c4465ac499f5ac8a410e0c7e207d94d629084825ac428726783820a141e72918fa1032c67628d85b21cd81e60324aa31998aa1290c22e5308a412efc22e4f3497b25e84312d0c8522d0452750585262304b9b2e68e512ecc9de3084b9b04880bd2dec74642a4aa31b996e91e2c1f20f642b35a282b22c5878a31a4a2f054917916ec5ba1de4a2b4a08bf5257c58215d888e4c940ef28d80ee53c47b744b967e45e46231ed86e618844ab585873212a495b1378575250c14223fc22e530872a000957200e81ee31648cf2058822445463b29f82964e1871a0008639022c7ee022463b0a6829608b94c208c863a00e48cb2569239223c54a1509191220c54a38b480b4748322433471b052945d1c3c552152903d1c1c70e28b46b715d865d19ac85a27945df07087be15281b914fc8465548bb21d944a710a90c910bc42a3fe41d30748bd10dcc14a37841bb2e6980d01bcf060dd806e45a906d01bcf060dc837601b81ba202842e49791ca56c8af604a814a31b442f0a0925d0f2c2fa61a43730dd806e06e81c62b041bb2ad880a05b872a52d98024729262087854a1f5837216186022db8b762d38bc654184b66078a5660396920c889ee06e88fd0dcc21e1f5858649492362db85de2ef406f0dd8f060b0806e41a925d01bcab60b0926201b85862148b6e2dc8b5e04990fa47b827e232837214742c315091ed01bd262214806e12885862db8b722d78b1652991ee232967e57294ea0b08aa10ddc1c648942c306c88cd040c85206f8a2901bd1ca3688daa47b806e498409f050809d01bca3e087885209f8a6e54d853e4c2956e2db8b722dd81ba06c842e2d38b5e5298bc654184b6147967e2a896ce5a4806e04089ee2508bc10a1c67a25741c70718fd9075c35659141c707182c257b906e075924607182c20a1837639484e657b83ca220437707181d64918286139985648d87c21bf8b2247242c347b8aba0a182c207184f249891ca5b7916d0b0c4e607142872af925d071cabe3f68aba071828619a41c73c181d6491925e54781262f795061f2828607183760b08e52472870613b90c50b0c56a3bb829613b80a65c082c2000813e08396ca09680a2129830606789ba0f544a712990e10a1c4d622384d60a141c73c181c6497951e0f2cbd6059906e5a091c9071d25e5478bda2c584d607143770dd8aba49843773f691ee49781d63c18a6e09f9246212951e2f694a62a8868a2b341d72af8686075925d0a1cfd23bf8202289925a3ae9165075cfda02fc1d60a183ca02f92461ad9672261822e14481120dd90f91adc0be1ad924614481d60a1838620246b70f292250e1c74606782660e1463b0c198250e1c98e1d1961659383850a1c0be0f282850e1c63a0e1428720e92260a1906d18ec19e065863a32889c10f2c0be0758aba2329262) (packedGroup 6 0x9d803e0408eb648b8afa2bf885e0598b160a9884e483899627983fe48642c32ae9101023c08e00182c2103838910ec58a4c9441f1f8841d103c4e609d840d107c5b61dd440f1f984fa433438b0b08f09023c08e0b0c0062af803e3b9803e0b091e6483437f24b8b190b0c03e01482930488e41043c72650e40070018aba00f878e001c10e2af9176001810e2af824f0409265043c006024c03e452810248b40070018aba0018ab6023400700180923c284e60234093043809209382832af825700f9149093cabe00f91de00f922e1d891e630e8c4a483960a2ee95fa489943a1d295321c9920639095fe486410f2af94b608240932af8075001c006024926647c9176474842615589f62d0409302480063c295ee41c4093001808f00f9229001c10e2af803e01d905e15d95025aa87ea205888a0a4822e47987561d2872626f815e023809201e84fe1eb8c5a0db86362728005086d146220410f2af8076043820b00f905d076c03e390410f08b945e479829600f922204381ba5c1914906ec03e489410f1fa943a04387261d289b22a08b12082410f1fa980a215943a58b88261c9810e18b868101dcee600fc2c245a837e00f81da101807606e82c21f5956243a40771018076160975606e82c20a090e5076c406076403f00f824e0df838a0958246086438b0b097c60838219093c03e093837f06e8406403424f06e824e10190dd095c40606e82c20a090d5093c29654f8bda2d28bde20e81ba0b0824a2fc95f606f806e14e8aea5fc80a2248824e1078a7e5a9979614d842211c82ee4d684be0db424f0b0824a1608501076c1ba01d90fd00fc07641c82c2092807600f806e07689fe45d403f095803e1078a7e15c829606e96a65e5852d084d55e1f785ea10e41bb0df953e2f581660b08ae6093821206e84da149437f0df858201d805209381ba136876d0dfc21201d9071093c582084837e014902209385820b0824a084837e014883a1078bf206f8152624806e27788661f490450dfc24e0df824e08482c230896221058ded0dfc83a084841e0b0824a2fc983e06f8152624806e2ba89de219817e1f48df5093c0761608212093805241c424f01d821209382c21f5899206f8b0e41c424f1549071084c24e0b087d6558841e08481ba2bd97de10390a5093c41e06e82122bd8076343841e26282c2092807647c827e1618b6e2dc8b5e2c5966a01b84322999516147421306e824652d8212086c2c21f5956208682c241a853a54f8bda2c58bd6582883a44b97c606f83f60fc87920a9827220082ce1b2814a47a421b19384d1084c1ba52d803f01d8d0e0b0824a1618b6e2dc8b762d78b162f1950647c917636c8dba09f966a06f95a63ad942e01b97f20939606213821208689de27e89ea00f851e492837a0df94f22b4892648e41bb0b0838a1f5956201d91d20b0858228f81ba09285010f2ca16192438b10787ba0e2870e4648a7e1c382c254f8bda5038bde20e824a262843201b81c258d87662ba85a6185840e1058e2e46c9832425438b10787ba01d91d201d91f229f82c2087824a01d898a105843201b81c25cc81da14f8afe277840e39585a65038b9e4339832232924906ec7d6092858208795561528b6e0e281ba2d389de06b84ae0f285091eec2c2092841e095953e41a82822f7888e4498bc65418bf206f942e01b89de19242570b080764749556152825645d470f15282c254f8bde541969202887d62f19646248821e28f8bd62d3824a16084b60c7932a14245271038ffd0b0c7ba57d82c21c3852610384ea32a470f1ee953e2fb8b7e0b0870e16147e747497f62d547bb14987ba1f980760b090711f9c0763ba47d326293f918ec0020528c15163c93246d42c310187d218e895e1058526137864e54f8bda503822e3528d4644b8e3657d95fa14e858e0b047d318e94be149463b18e85261eec07610384ea433463b18e895d1edca720df851d1d8c852562463b14980761d890fe1c680020a5823201d85821ed863a2b047b701d8db65fd822e530858245d970649787e224c95962ef476f105840e381476301d841639547431d18986270464b2628649149c5261d0953e2f58166160805209d96d237645271d085261938edd149c7423a594b6149474301d8f09177c1fa2188e6d149cc123b4441f01d97b10b5ca9a3a141db211891901dcab610580760b5841e0768076105876e16087ea3968756222907645e881625696a9107c1da01d88a23c391f6149841e59a41db105807607682d755d8e59076c0760b581da01d84161db85823969076370917a25e9591076c1da01d88a23928f0d076c07607682d752d9075076c0762288f0e17791d501dc076228855209d89f2076407710588a21db80761f482d61d08a1a30d80ea228876e1d88c4a2ee958222a81ae137964e454476327c84de1ed47431378e1d0b5c0762288b3a27c841621187ba37688ba3b7872a09f8a6e0b58efa30e8c4a5d68b8a2ee80ea19887622168742))))) (q (q (q (packedGroup 6 0x5be91a907ec03e4528152477416b5478bde54187ca5be81525cb918d02dc16a0b080b608183ca01b81fa2bd8481081c16a02d803e08482063b5917e1f2951e0878a3e3008bd62f795f22778b4e2f1950606b96ce5a48922028825a10884b20d2831e4ca9099096cada12742070b0821205a80b615d81fa262820614c985a01b8a1610c88ce29d8a7a0b1845e5808515081c2c205a80b608481fa262857614b806e285886610c84ae2338a7a0f18e7206b83ce08182ce083950d091c03e47742130b0816a262824602d803e07e951e2f7825a14c806e35b8d72084920622f98ca42d45335478bda503803e1af876627785a659582930a488ed096c2c207e816a262824602d883a00f863a14b806e10c8a7a0f182de0be8212096452f5478bde262883a00f81c20f582fa42d96360d58ae912bd61616c86ad0f6c03e48b416b05a829600f80b60f681fa5478bd62d3967229f848201b886610c829e14c852e108853a46a821e48884ad120d51e2f7950600f973246a43db15c96fd05ac2c207e80b600f951e4778bda2c5803e43b812605a8a1621988ee0c8c9862ac95d20e742c302d9671096d0b62c0920507ec03e3b980b713b8aba07e80b60b084d63c3825a0f642c302d8f0e0b0853a15b90d2475832212087623964483087883a1b98b5a53b8b3e21d97325a488861ee86e207180a206b923e28d819a493814a1ba92550f6d51e4348e5a31891d50b0c4d60b891d643480fe47d41fb02d82c202d8aba10090d102dc4ee15184d61a387ca5ca8bda2f7940e2f1950656d81c607e825a0dc96920758e0a02d82da04890bd0dcd0961048e2d07ecbda50395b60718bde5418bc62f5960a13581fa0dc81d641e840a382437338b811e43941fb15a84d61f98eee0a580a618e93de5c0865e1e9812a04f81fa0f6941a120837220990c242e8aa242f425b1f28c3215a8eee18e865e4f78306083825a0f580a2637468f13b854620e84d63258ed23a8868e210c412376468f1f1856a3bb80a61978efa1478bde2f1868e10d8ef1209c3721de8ad62714547135846201c882615187ca5478bde5418bc642981d646445475478bde5418bc62f694a61f284d6118807207381b659f843a07181ae277853a15188be0758d4234f91b210483721978e2d075c1d65a448273b784d6118807216282e23b480fe3a848031558439006c01a0a047631b997b6363474b21487491c1c8361d846772168705187c67618740cb16880c90a1ca860a144ab2af80510e8d5ea0e840cb1e280c9110c54e12a421311082111f9d1120ca824256b416b04981691f3cf320708e911eec7d663947b732f803e3584777468803e3e3420b0828f351cec03e3ea468326989c1177d8b22b18fca1ce8fc5147d8b22b18ef61ce8ef110dc75234441cf1ec81cd0ded05600f8f2d0acc81656642231a0922d073c1c206dd40651941b306c8379041c27e29b82b254e94262f58bda06881662d785de07381b65e0851e4f9810610d8222589416b02f827e05a437b1558bd62f78b4e2d78bc654187b6147837a1dd478f02c96f51ddd6ce5a48bce1b945971658749177c8422b345bb27789f217781c50dcc7de16e42cb05283721ea82c91dbd4a223447632bb97291d2ca6e09f8b890a9c2a643b47174568ef62e390650a2c28a3e6470f5c686a5021c086508470727989aa1c1470327c870103ac0ea355464b09d9041002c00a19247034a295b51b9ca3e58f46d326a8c1d1b2c7024d0468300f8fe1193c06e1f3464b2108a9d18bc03e39f46271c08fc5161c5861b645b700f8de9161c6d61e7880e222454b00f8fc514fc03e3d8452700f80523cd40b702d90b9143c03e3d444d31808939124c2161f296d50f9c3e6124447711d86fe1ba91f9124d3a64a586164e6423b08e96390a7c94e0a78bc9060c18205c92d90a7ca7e0a7447747f86e6484428344489120a04393577806a124961e0e444730e6838d116c7c2189440f02c92710fec81224f43e70f9939e18692910f9c60e18492990f8c17e0e243ab10a8f4d0e4c3aa563850d0e2c1824a542830fe83e60f892dd097c33a242424f0938f9a1558f85093c5421528f81081c956580420308191f1045c11604b813a38f411737e8136413408f25381165188395002c9f261e40070a0824e001839a0238202116824a002825d080c092023824a08088660028392001424f001808e02481be0e281be092824e01b43af0eb92f90e4c39a0e793624b88a7e0e4438b0e683b64bc8aaa30392820eb92e9093c3b64bc8aaa27f92f5024c08e02491760238092093425f0979821024cabe02442ef0c38a2a0c2427b2258279051c71619b814656742a700f811e0498e390a0c28245d4007001808e0a990fe4378b8e4c542a70e282a62af91750a9c006023838a2af81be08582760aa81025228eb610392660718afe2198b162d282a6213924a26583d60bb847627793fa1b4440f1f58b0d0ffc56204b8e2d0e2c08e001803e48a914a06f8216) (packedGroup 6 0x1f8822e35c8d6e04685d21f1953e29f96a62f7867a0448bc62778a12281967a23081e646a401300481860a5807600280b600f8d6e046921a54f8a7e5a98bd6198960a2bc920603280bd004c002061807600280b600f8d6e027400b00280b600f922644c9149002c11a00480b600f800a4778af646a953e2f78bc61f1967a04889de389920d004c11a00f883a01d80b60028d7235b91de39080222bd806648692220049205061c00a02d8245044c86600f87d20a9409f390829608b94c252d893208c858e00e80de0a684fd004c6f20044023477871a390400b02d883a00f800a008809e0448c6654f81222f68d522c593e228d4113027802202d8076032811204888ed032c73621885b203286a5046c0b659c409f027800a07240bf048920d027c03e02d811220e953e2f6811e43b940e02787c6008868602f8736262907e0fe85a65c98b81027c00a02d8b9a2a483d9008c076046803e02d883a54f8bda2c58bde2f1809e1f18022488914a60e94ea0f681ae5599569027c03e02d811220e953e2f68b162f78b922f1807604681861c2809e60e94ea06b83da55a89de29384ea42d418700f80b6481411b002809e54f8bda50395fa2e6409f02d8256008c0b6002807620e803e027922207680221c28011044c03e02d800a390402300f9205004c4f6046892e42d400b01d98561f180b600f8c46004800a3538d5235698b22f5960a1b0400b01d800a311800216b801214480b620e803e15d800216b822e53087e21f1887213a84ba131899e1eb8266176858e08c8816483847621e8bde48190b624b8829004c0760048c4600287e202d822e20e803e1d1811200882ea22b8d1e3538d5a17f8ac61bc87ae2f78a322f1966233c84ea4e48d31044c0760028c4600085ae1d1822e53087e214480b615d84ba26782661638142063401301d822e00289321f8851202d84de07d80123ef881646f401307d95ea13d87e200f886258494f60e089de3538cf20df8d65002c07602d822e002964e06181ae06e801200f922600f81124528b465ad411300f920d004c00a01d81ba02d88721448752593822e0e1811200f90ee1c78ac2004898613a80620e941bb01d800a08b8186038964e1fb875253080b620e803e137949607b81ba19685ee2278d5a34c8d521758a3e1ba966e19441bb01d800a593849613781ae14480b600f868602f8b9600c8d66261965a46f40331c78065002c03200280b606e8c4602d803e48387c620e887200f847621e8bda50393d100cc51201d822e0e1811202d803e43b874600288722b08be621a89860c8830e0e9400b02d800a00f8d6d002c1ce027807608b94c214480b646f8816208828e0a8957200281ee1ad400b01d80b6144809e46f881e00f84f65838032483922621c803e11d922220e9446277800a233812643b40330528031073c09e01d851202d81cd002c83a00f800a469920242c921628f970d002c03e29b8a520028a3e42241cf21c91be2078ba22b0409f1378075019c0e259387ee08b94c213d81ee07884de027401300491be15d88162078066197409f025809d072c0b600f8291027c03a17b809d061c14a1c840b702d807657b8aba13c81ca02d8aba01d84f22008185072d12e4648a9a47d4187449983a47540b7139807702d807614080b601d818652d81f9061c03e3b980772ae81865478bde54187ca02d81ca01d917a06f96fa5f691d613890d101dc1ca01d8e59072c1865cb81ce02d81ca0489159072c1865478bda50380b607281ce56d81c63498d2e15a82962f78076174916204786fa43781d20818c0244942072f78d2e349829617491621be81d226395b2081845223c83d5081d16204d8bd658294f245495e202c86c60fd92ad074c8625418b9227794f21e39151073c18601d80b65cb8e1d072c18602d81ca28b91f5072c18601d80b6072972e5478bda52987ca20e912e5ef812206d811e59f81c645681ae43789de21880ee1df898e2969152169896e45841cb38d815238741872ae82120618f0e2a68ed1061c212072829601d95b204a8dda3c381d254f95aa27d81c62f58bda1ff8a66061960a04881ae3bd886228d959e3bc971e3be41cb3b78aba084983a3c3416b44c81c501dc1ca05a80b601d87ca5478bde5418205072c16a02d883a00f80765478bd62f6960a50381ce0a595b204a814a09581be09c8a7e48697c607298921e4922627791c25a9920e19894f22fe920509cc03e5cb922d073c07605a80b607e407701d816b02d82c209c816a4f7820e5f1416b0738aba05a427302d82c217881cf5478bda2c5883a5328272549896604a856e53194b65478bda5298bd658287ca31180022ae917a44b916234981ce06d967e31781c606b89de10d877e45485c22a891590b0c2123118aba20e863a0b082c615a8f0e3b48c8e3be865e1f18f9e51f851d0b1caba3c38ede5b78ed10b0c63a0848aba20e94b65c58f0e3b78c8e3be8c5e1f1958a500851d084c0b63af420700f914a)) (q (packedGroup 6 0x3f784d606d8f9629a8f3506dc4f239f41b30618fde3f881a360e8f7d066d6de3df41870258fa9046c11a13b84f2397411b046818639e8e763988e6a5b78e65061c4fa3d08f4e3ce8f4a5b78f3d046c4e62a5410761294d9040cf8e1558fa503bc1b249b83564bf40972ae8abe02540cb1ef8769007c32e0ca88a60078455025c10203b809600184d657b856a03285061f980ca4338dbe15a8eee041865e0c189c5041d0ce1048e55040cfde03bc09600280ca3d480ee135800a3e595ee39f87ca3f8811a5ca40ef57b94b614140bf3e58a9a3df409703280964338fde02484d606e40af3a5903e6149021025c0be02580ca02b8ffe041807643440af02f809602b80ee04084d63a5903e1f1953e046cbde2f19506075410302b809602f80ee040907503bc83a03b84d601d85ca5908f0e04a8066028818903bc1c220e80ee2e384920198b0204a80a2586915103bd53e2f78bc63af89f6061843902fc0ca3d48fe202b80963cd883639f8b023f1875220d8e7e3dd8065025c0ae16280ca13c985631f809613981b5025c4f206884e613c80ee00487e202f809627140ef0468f163cc8f223c9984a03b411b0468f9260b8b0a3f0411b3e58f7e3f18fca28f80ef1bf964902bc0ca02b90ce02b80ca03b8f521f18106135811a3ff410706690d23a88b8e42140af03280ee04184d602b8fde06ed0725fd96be47440af03280ee04180ae13580ca1f1811a3a5953e2f795061f183723628e01046c83a01d8119041c1a202b953e2f7950606e810237f8e9240781be04141033a5810240841c345e983e3c341bb54f8bde54181ba3af96f238741bb60f884102bcf363f8883639f80ae37a40ef13c84e603b81b73da843903bc0ee068c0923f740ef1f180ee54f8bde2f181a241d81b659e903d06dc9f640841a354f8bde2f18bd6059883a1f1811a068879659083fe5e041a31f18a5627d81a1046c11a39641a33878b3244940ef61281a23cd984a1f180ee2f78bc6295878627d8b323e440ef5ca8fe102fc7e203b80bd06cc3520d39275068cf663c58b32377419b3c48ffa3f98e825cb8ff502bc0ae01941874d383f2590416b0d0930d044d35e119938d032cabe2ae80ca01c84e23f78f962a68fe1032caba03284ee02440cb2ae84fa01c84e204484fa01c84e2032411300281121f2800a20e887e2f78bc604481be5f195f21e586ee40e41130b58e91032c7c609d953a2f5816660f80c903bc94a58798a61dc800e2cd958502fc7e22528aca1de958607c8b620bd409f158912501dc4f2012c0761358276012407713584ee09d800a20e8a6252c80662f5816602780763da409f13b883a01980a2124812a09d8a620028f6a02e819a1d4856246c407702b80bd019c7ca085896a52c404b52080c9008c022044804a00880ee019809e06187c606881b201d93da05a8e1906cc0ee008804a027818601981a261581b215693da08981c106cc06603b9856008804a0278186068801220e87c61f891ae15786fe11681de21e820e06b8bde13e826e2e49092028892e18a41a345593da46e41871398065027c4f201940774428e29019c04a00881b9012d1f6008c04a0198022002983a408404b019802203b84d613c87c606d972a012883a2f5859659d89e227b8a6e1c180761a2874901dc27e0028cda3a381b240b406701d8023008824a0278186004875e00280665ca983a5288b1e0684067004824a1d784a22414023008809e061800a0194023128809e1f1983a1578021027c1ca061827603b800a074972a0738bd62f78bc60278a9a078812238841e327d887261591825ae84fa10a41d313981cb06181c9073d12a2a69185061c4f2061855e10e418700284d63b7818658841c3116914d019d83a5288b1e01941531f2821646240ef05491f6070815203b87c654e8bde2f18bd609d84f2139809e3e79191070c076054c01203b87e21f1815254e81c22f581665cd84e64754153002907600480ee1f887c607040ef05480ee01d962254f8bd605983f25b841533b780ef073951e2f581665e38112073951e2f581665e38012073951e20e80ee2f795062f18152002887207481e22c0807210a41e3405902a5a496ce13b835610b41d31359021073cf0e1f180121d781ce1db9539073c00a3a541cb3b7972e44b41c306d8bb250941bb5078f0d063c01e2974187605919105acb221c286fa453915e0228412420411b21f8bd605994de47541130029075041d7da3a4401305a81c604193ca2f5816609d8012044954644941132ae81c600484e663690f245e410700481c60028aba406949a0029021004c4f20048aba07193ca2f795062f6940e2f5816609d84d603281c256d888647540cb5518ed1004caba071800a00484e641d800a40f89f21ec97a259e4013071800a135801227c86be3a54013002801102fd54638b409f0598aa501dc00a41140675888ead008d6223c38c8a3248105004c7ce3a495f240e400b00f807602d800a06180121c68296) (q (packedGroup 6 0x41c10605a4003000816908acb7a05a401b0068169087c25a05a42170e6829d084c39a44742070e6861d080c28605a41ff1f4816907ec44205a41f30e6882d027c09e05a41eb0e694fd079d61605a41d70e69281072c39a62b41c70e69121070c39a50f41bf0e6944106cc2fe05a41870e68319055c3be05a414f0be8169051c39a0c4411b25d8169040c98e05a40ff0e68999033c3d605a40c3260816902fc3c205a40bb265816902dd71200b400300080b902bc00205340a7000897d027c0021d340970008c0501dc002597404b000957100ec00207a403700088c100bc00200e402300b80130048abe4998fe2002801600881bd004cabe0048fde006816a02484ee10090cd004cabe005801239f81b20088e963b4804a2a68ebd004c02200d8076004951e0028bd62f7903e2f195060b68606418407701d8f361628002008984a331883619782ca16e8fce51186f210d8fc501dc002005802220d87c603a80ae3cd8f963df811a3e7856a0298c2a1978fce53b85dd00dc016008883652c8bd6059803602f972e02781c100dc83652c8bde541802201d8f9622197a606b81c628d8fc62c084ee3d4402f2af80163bd924a3f2924e5cb800a4568076419401713e8abe00d80fe061800200588621e287e21d18abe2ae803617384f2139826653d841e18d88e25da899e040814603040170058aba07198562af80360258f4e0728f49005c00200698561f88abe2ae803613c84e603a80b6005978a162827a16b8bfe040877a2b282666318812205802e14d401700080b61f884f203a84e62af8aba00d800e03381f229081021f881d60058a2102dc7e200684f20bb81f900dc4f200d80b6055403702d833a006803502dc33a006816a02d801a079816907ed36205a41e74d8894e26e8c25075c8b2225801a31441b7412803e3c941a7262816903ac2e60b798ce03a41870b982de055c01a03ad82205a40ab00082e65f0403702a81e100bd4fe062402712281a62758ab1005c26e08a858a1d6400300b800209d8cc9000c0022ad80162ae87b61f1802620c802e21f8bd60598c1604a82b61548d7100bc01618e80022ae81f9009c0022ae919603a401700581b600088b600b83961a58155005c186078400307f8d720008016006816a22d889a266802632f8126360402706d859a55e81d5005c7c6005803600b802600881e63308d3a002954a33941e70808cc9000c1b6000859a16881e5080c1b6000859a1688202079c8620794203002801a05a801622d889a26682020c680760498cdd080c01a07541b707f81b62af8d7106dc1b635c81ff00f8cc907eccd600f8c9907dc60e4aa41e71c486a5075c8b600b838e07541e30e781df0f38169075c3d20e98169074c67225186a1073d04615491dd05ac1d23d8816a024816a3d8803e43b800a07390022ae8f6200f90ee008800a4018a9a44041cf3d8803e43b8022439954e3d8416b05a90fe3d8800a073900e00f90ee01d9101074cf62073c03e282416b14f90f5041c86611b40bb0b997ed015c2361f884ce13a81060e88a4602e82361f8886617a89021eb890e17e816a4d8907a0ee80f61d0805505ac10613a87e208d89022aa83a2219956a09983ba41e93620a78c55041c892262810655a84ea63583d5041c98a00688a613a83920f540bb1f88866182982607c88661f884ea55a84e61828aaa4d895e5018c00a00140232ae84e2008801a44084d601880b702a80670ed9335018c02213584e6018801a440917a0bc92f9018cf4e00290823fe983e3a7402300680220048f62135802207180124f28bda52983b607540231358a8e006806601880223d6983a3d54063138806602d801a41e81064a082ee018830e1df87e22188f6207481ce00682ee1f895222fa92821598a8e06280ba49c882e0d58169073c12207340b700680b63d84107019801a41e8f62019801a54f8bda2c589c607784be06b986643740672a3810652d84e201941d71fd89f63df40bb1488b8611381d5019c4e60788f5239f801a01982ee2fa87de49c80ba3f140674d889b620d8f5239f80ee02880663cd41e300681e20c2830e1e688620498715078d2fa0ec933607889b638541e32a38b25075c48607541df5a2960656a9001075c79a07f41d340290da2e38ea5073cdca5cb8e0d072c9f23f1886e3f24107008810502bc00a02b41c309d96224f18ead06fd1d641d85623c3962241d419b06694b106ec12e04d8f2906dccca0048dbd06ccf0a02d8e7d068cdea0048e55066d4ce44e418726e86d1055c59e168800205586dd046cf960668fa9041c1a23ea410312980220ea40ff3d4809700490cd01cca3e2d5401b025801a0ce84e213b80722ae81862ae8abe04687d63ea8fe2040810603f410329b8abe1fe88363e38a3e0878426040956d03fd8623e3401b2af8aba02580fe00881b21358202202801a162936d06cc09603f8187008800503fcf5206c84d63e581b2135818606d858a0b880fd06dc1b20618fe2) (packedGroup 6 0x70d29e4e886164eb417b4a193721859375046c75207d40b708e80b5027c09e05381c1043cfce00f8179014cc5a52581ee00b4007014800602140530148006046810e019814e10481b1029c206080401300480a5002c01200241db00481d907ec01207e421b0048221010c01201041b700481b5084c0120de420b0048775080c01208241eb0048f79079c0124174117004811504cc01204c41cf00488ed026c01202641c3004850106fc01246a418f004919905ec0124864147004921d044c0123b840ff0048ec103dc0123b940ef0048fb9036c01245040c30048d6d02fc01215e40b3004902502bc0123a2409f0048509023c01215f405f0049149013c01248a404700491dd001c9b600e872600194aa07d8202011400f00498d60038316577847a10f97220874047043800601a804e20380b2206808e19f803a1c994aa02b847207089aa07d805e17c86da027911213d80be1f685c6193804616a822902fc726222409f1c9881a084819e073406b0ee836e06c405f013880e1c9800626a888a1c9879e1b6805e0db84da5d4404f03a800652a81f61c9803a26880be030809e01389ce05e85c60f9404f1c9800652a81f600e820200489aa1c986d602f80c21b387aa1e789a22ad800652a81f600e887202c943601a81b20db8a1e12f84c2136852a00882960368046310811202481bd011c1c252a81f61c9804601340db16983e501ac33a30283b9013c04e4ad92b249f892e24a8935011c1c252a81f61c98046036806a24b892a186936605f82d101ac0121c994aa07d81c201180da4f0817e0fb811a4de872a4df83f601a40db18486164da817e23581e902fc03a1c9800652a80ae2ad80fe239821902bc1f6253820202c405f03b81b1001c72650e8012017805a03a89aa07980c20698052046872600e85e602b814e0088a26001803e051822202f8fd9001c72603a805a02b814e00140af03d807a063400700488720018fb9017c0ea26a81e60308052046872600e80b2070943a16185e601e943623194b6043805e1fa822e0a680ae28780da27181b1017c1f6017864e1b2822b004920d079c72626a858608a88ea079422b2ad803a03f894e00680b1014c01201480121ca8209075c01207541cb00481ca3ee40e303881f5086c3e619481f5084c29615c94d1081c01201442032b583e507dc54a004920506cc01206c803e42d41b3004850e3d141a30048ac1061c01247390365d391a1051c03e189803e00e8fc9032c252032411304492ed012c29a012411b2af81d502fca024ea40632f888f9002c8da093803e002806206c406b01a92a64ec86164ee406b01a92a218693b501ac61207d401b0d88211004c01a146801a00480660eb88ea061811a2af89ba01a886202f810a06081a101ac6a601a8145004c01a019801206141fb07e827e19241fb0a28f1d07ac34e0b441db3e18f9a4f68f1d061c01a07a894e2ae80fe23a81d9051c01a06184ee05140132ae801102fc94e02f41eb1468019076c3ae0064023076801a10281da3878aba3df8022006412719986ea154813a04982ba16f879248241bf0748fb9005c01646f411b0818019033c11a08040bf11c801902cd82202f40874d880cd00ec03a2ad8abe088403b07a808600e801a07e8e4100ec1ea021803a2af8e4100ec1ea2af8fba06f81ea02c824a153803a1938702258936107ac40602181fa16d40b32af80b200f808607a8c3637a41eb2af862e02cc0863b98c3639040872af91e607a8ee607a87321cf8abe47992061cc816e02c932e49c86f6021921907ad1e61cf81ea1cc816e152821a103862d086c08657841eb1cf8181079c1ea608408719b885a02140931188091076c2563df41d70768de9043cab6070810e2af8219073c1ce07585f619d41d71c9866e23186d626a8669073cabe0708e422af81c24838abe07081cd02ac07a02a41cf0488fb9063d3fe0638805070cab607381c21608525070c03e07084165d38de5074c5821548209073c72a00f9349070c58208241bf12a820906cd1a20028f85021c70e01e8085049c1662f58b2e2eb98b21e091c103ec60203e40a70738542346401f12f801d008c126008406315591d9010c44610f857500ec04200e886a216868608d403b00e806200380a606c801a08a81e6206867225281e2580844612681fa34a41b300e806200380a60a3814a1d181be05181d222488de1a040a723a814604040631d182de050813e029802d00ec03a1d18062270836a173406300e806205381c2078406300e813e05082de07581b200b985a006814a1d1853a07e8be63b680623ee8fde39f8fc63f386f244d41d71d181d61aa41cb002922900ec1021d1803a07280a7016819d00ec9b61d196e609182de261813e050830200b80a61d1803a0d7819d029c49a12196b100ec13e050802e0a3897226180a600e96b2111877e1128a8a1a640a71e8879e1d1859220689aa24789da029424726186865dd82370088ac105ac48e11e96b1)))) (q (q (packedGroup 5 0x6880320008016002803e03084de13a805e06c91320dd87e200d809a00480be0cf4037015821629f865604180ce00d403300f81ea075803205480f500cc076009c006000c0020434017000810e0018069000c01600f81ca000853a00c400300081d604d86ba002804a4b1802610483de0fa81b24af92ba0c98951012c01600f80021ae81ca058403300081d6005803e01c81e5009c1364b383f64b14003005803e072804e08087c604e81ea54e8bd605980021ac4017005804a00981f61d5803204a819500cc0162ad821a00f8aa22e9940e22a95320dd40272ad821a21c80920088026029803e030800a52d9532011837600c95c203d4027012801700f803a08a400b009803a00f822a009800a005804b04881d5005c7ea21c87562ad888a2048816024802202987ea08b823200594c24e1804a0144027009808d01dc03e013402700f807601382ae009407700f81bd01cc7f2013402700981f601d810e002803e023827606f808a01c81b1023c06a08040270098077001810d01bc0de075402701a803e01381be08087c2552400b002803a00981d600f812208a402700f8ab603d8026086400b002806b00f81c9009d5322ce806d002c03e009806a08081ea075812e00280fe1248209002c1ea075812e00f82265a096422ca8112541800a61081f501acab6009c0a6075803e01a803a0018162045808e4b18026048818d01ac0a6075803e01d812e01a80fe124818501ac0a6075807604b8276086803e28f8226158968201c96422ca81b20448bc654487d63138ae204796ce12d8022028814e248831e01a4077075803e02c821202b8c0234889de04c81f653c812206d40271588201002c03e1f588865cc96fa06b81461a780d9000c03e21c8002137856206f400300881a200080ee002821654f91322f783762f1886607f89de2da81bd002c2aa07e800a076953e2f581664f181bd000c02200080ee44c8375000c1a208581a6015802629f86560418002077402706880561f8886608581a600880ea08d82222778b5255a8ab2009807623d846908dcc2a53b953e03b422303b82aa54f8bd6059934e004978105dc176064c192075421701982220858519088caae01940b33c6803e02c40cb1ef80c9087d2720d59331081c3b626e9335070c73607d417b08189ba26c808605e81d6087817e0fb929d05ec7461d48ad607d817a0fb81c1087c17e4a1420706783e207541830658182075418b062869207541ef38592f9) (q (packedGroup 4 0x3801e26f838a02f401f003801605f89be02f400f003801a271400f0058ec6071805a0ce88de007803200a804600d818201e80aa042816a027800e02b829a20780c632886cd00ac05a00a826201f80f900cc1c609a809d00ac8de24084d1007c01626f80163b184de11e8056016847e5a6833a060807a02a80fa08f81aa00f8816596888a068401b005801a00789be05d401f0978015006c33a3db801707b833a00780d600a88ea005851a07c801a06240170ce815600584c20a0402b0878066035833a078910e0cc8892020805a0b784ca00c802a0178096003405f51a839500cc08201680aa4b0817201780ba09a80fa00c401f11e833a00780d74c183464cc4017145852200540d31bf932d033c16e03c40c705b8159030c16e05740bf06781d502ec196075404f01381d502cc11a075404b01281d502bc0e207540a71d181d5026c72e07540931d581d5023c0d2075408b03181d501dc142075407305281d501ac13e075405f0d78bb5010c28e01040572378419014c21602e404f03581f5012c0e607d404718c81f500fc64607d403719081f500cc63e07d402718b80f5005c73a011401308581a1002c3620d6836605e40030058202009803e0138026) (packedGroup 3 0x2c802b02b80bd007c032062401b02c932d005c0622a840130268019002c0020808126073400300e81a208580020148009000c71200582060048ca6000810226c8086003802a4b381b20d796a1005c712081801e00481c204082b202181e200a80160168df20af82420334013029803a004805d019c07a01a985a00b405f040800b1aa800a021401f002801d005c10a01e80c1002c0160028949005c14e005400300081b9015c0023f640470008fdd00fc00203b4037012801500cc06e005402b05f9271007c9ba021401b01c8191005c1b2003c01a003801626b8335003c016))) (q (packedGroup 2 0x81ce002809a0048192003932e06c86fe0124013002809a004883200f812a07482024cb86fe00a819a0094013002809a0348036004400b043801e005812a03a80ba06280b202888fa2f79506002802600381b2023808a02d820e245400b002803d005c6ea0058019007c01e04a8016) (q (packedGroup 1 0x73821a043805603a89f2212974e080806a01d80be028862202b804e009806600b951a008804206b80ca1e5883d003c00a011809202e400b) (packedGroup 0 0xf84160028046000800e04a803e0248ab6001943a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18668 : (runProg 6 (evenMask 217) (s18668,get4 s18668 0) p18668).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s31991 : Store4 := (N (N (N (N (N (L 3589 212283 3589 3589) (L 15418974089360 8880226095370264 15418974089360 15418974089360) (L 99001 29975142442 99001 99001) (L 115297 32803711056 115297 115297)) (N (L 27015844487 219513 27015844487 27015844487) (L 12667110115464 6555859302240286 12667110115464 12667110115464) (L 8177645701662856 48304136 8177645701662856 8177645701662856) (lf 61197993)) (N (L 10884489743 14594746656812 10884489743 10884489743) (L 10700453749739536 33868019756 10700453749739536 10700453749739536) (L 28105874065 48307214 28105874065 28105874065) (lf 32828019)) (N (L 48049799 6766963657297936 48049799 48049799) (L 33201942183 33876932686 33201942183 33201942183) (L 25473621 8177090283216934 25473621 25473621) (lf 199939))) (N (N (L 99987 216393 99987 99987) (L 5263726381305709572 15414394371100 5263726381305709572 5263726381305709572) (L 30791799493 108216 30791799493 30791799493) (lf 124647)) (N (L 7048439728771718 13216054804496 7048439728771718 7048439728771718) (L 8245948021818506 8878989950086174 8245948021818506 8245948021818506) (L 14649952781 8599298724896776 14649952781 14649952781) (lf 65918635)) (N (L 39660179 15419385626688 39660179 39660179) (L 32664020627 30112006196 32664020627 32664020627) (L 59089553 24734883860 59089553 59089553) (lf 34021419701)) (N (L 24870464137 7190825392963600 24870464137 24870464137) (L 25952604825 29967784972 25952604825 25952604825) (L 47691 94256 47691 47691) (lf 211217))) (N (N (L 51726981 210263 51726981 51726981) (L 14437895 47212572 14437895 14437895) (L 60661447 61974124 60661447 60661447) (lf 30722597)) (N (L 10346570253 39880216 10346570253 10346570253) (L 61954730 33864349726 61954730 61954730) (L 106063 44585996 106063 106063) (lf 62245549)) (N (L 4973805503337735172 53577292 4973805503337735172 4973805503337735172) (L 32931932851 25818595386 32931932851 32931932851) (L 32939281045 24739078180 32939281045 32939281045) (lf 50496858200)) (N (L 12803069781130 13764315330584 12803069781130 12803069781130) (L 13081846043802 14312731877390 13081846043802 13081846043802) (L 114331 15970863194160 114331 114331) (lf 217373))) (N (N (L 6977933276680327 209251 6977933276680327 6977933276680327) (L 6587436553 50364444 6587436553 6587436553) (L 28104298181 11288260397064 28104298181 28104298181) (lf 62771943)) (N (L 27821153927 14594742986782 27821153927 27821153927) (L 29120015 27424495656 29120015 29120015) (L 107089 61921292 107089 107089) (lf 122601)) (N (L 6565395 20438855696 6565395 6565395) (L 10915272581735462 27699223616 10915272581735462 10915272581735462) (L 111315 24739602470 111315 111315) (lf 129661)) (N (L 50151063 7189452077160472 50151063 50151063) (L 16543263 55396388 16543263 16543263) (L 32815693 13494567077950 32815693 32815693) (lf 216367)))) (N (N (N (L 69253 215361 69253 69253) (L 22051 7895888303269912 22051 22051) (L 101059 15349989276714 101059 101059) (L 24202299619408 32811051116 24202299619408 24202299619408)) (N (L 20573393541 211325 20573393541 20573393541) (L 15967659052168 6415396690745374 15967659052168 15967659052168) (L 54368971 26342361096 54368971 54368971) (lf 31332864681)) (N (L 10884489737 47269428 10884489737 10884489737) (L 5514450355327091730 25011713076 5514450355327091730 5514450355327091730) (L 59089615 25538624526 59089615 59089615) (lf 32827989)) (N (L 19244814706696 6767788291024912 19244814706696 19244814706696) (L 8668024526163094 33881651296 8668024526163094 8668024526163094) (L 25473609 12668319065130 25473609 25473609) (lf 208131))) (N (N (L 9703941 216397 9703941 9703941) (L 24337795717 13216704909340 24337795717 24337795717) (L 30789700229 31730790508 30789700229 30789700229) (lf 120483)) (N (L 19682827 17343518406672 19682827 19682827) (L 6588487181 7190414955148318 6588487181 6588487181) (L 28105348805 37231628 28105348805 28105348805) (lf 16805844557)) (N (L 47003283 50366016 47003283 47003283) (L 8527424342803602 7190830493237302 8527424342803602 8527424342803602) (L 109267 16792287242260 109267 109267) (lf 17350255028404)) (N (L 56980121 7191375148781584 56980121 56980121) (L 13219017085080 28369779724 13219017085080 13219017085080) (L 63059 31992110128 63059 63059) (lf 220433))) (N (N (L 10228231 207763 10228231 10228231) (L 31052354215 15417615608860 31052354215 31052354215) (L 102985 64071284 102985 102985) (lf 61196997)) (N (L 4830535838627795972 26220194844 4830535838627795972 4830535838627795972) (L 16540203 8878853853308968 16540203 16540203) (L 6020685853485732878 27938283532 6020685853485732878 6020685853485732878) (lf 34019330765)) (N (L 28628560531 55617603 28628560531 28628560531) (L 24877812373 8881055292500026 24877812373 24877812373) (L 8599858840176788 48318500 8599858840176788 8599858840176788) (lf 128635)) (N (L 19528687039508 39860248 19528687039508 19528687039508) (L 17205014647962 14521860114452 17205014647962 17205014647962) (L 128715 48325682 128715 128715) (lf 213279))) (N (N (L 5509489161 199021 5509489161 5509489161) (L 14105727525 14595931543580 14105727525 14105727525) (L 31325523593 11425699351560 31325523593 31325523593) (lf 64872167)) (N (L 10877042234502 41436702 10877042234502 10877042234502) (L 29130255 33866971176 29130255 29130255) (L 13040393801 15969252575244 13040393801 13040393801) (lf 121553)) (N (L 8138259 12526286288912 8138259 8138259) (L 5588619561848556566 33873262656 5588619561848556566 5588619561848556566) (L 111255 8175028698899494 111255 111255) (lf 26130208839772)) (N (L 50675353 7471476811786264 50675353 50675353) (L 25684700831 15971281588260 25684700831 25684700831) (L 59095757 16798739130472 59095757 59095757) (lf 197939)))) (N (N (N (L 99973 222127 99973 99973) (L 87715 33862776856 87715 87715) (L 11428729413 108080 11428729413 11428729413) (L 115409 8388200543854660 115409 115409)) (N (L 22722978441 219517 22722978441 22722978441) (L 15488523 6415946446563358 15488523 15488523) (L 54367883 31979527176 54367883 54367883) (lf 28628523)) (N (L 9575653213215752 17343528368182 9575653213215752 9575653213215752) (L 5516420955310408722 8879680097648692 5516420955310408722 5516420955310408722) (L 54893257 7331425174977550 54893257 54893257) (lf 30714421)) (N (L 19253271209992 7049400708787216 19253271209992 19253271209992) (L 24878344873 15346759126024 24878344873 24878344873) (L 23368217 25545964586 23368217 23368217) (lf 198921))) (N (N (L 18094597 221519 18094597 18094597) (L 30781295237 12392604915740 30781295237 30781295237) (L 8036632260609156 58555454 8036632260609156 8036632260609156) (lf 117349)) (N (L 44906123 26212317208 44906123 44906123) (L 14641550861 7894514719031326 14641550861 14641550861) (L 31867642573 38807564 31867642573 31867642573) (lf 12814616116631596)) (N (L 7121152531 52528712 7121152531 7121152531) (L 15717393941 26891292726 15717393941 15717393941) (L 109141 31714236436 109141 109141) (lf 126583)) (N (L 7616011 27418204176 7616011 7616011) (L 11056284949046298 15346492262414 11056284949046298 11056284949046298) (L 6237280849675981850 54566960 6237280849675981850 6237280849675981850) (lf 213273))) (N (N (L 39654023 217441 39654023 39654023) (L 15829951401634 14181197181980 15829951401634 15829951401634) (L 10890807817 14527778299972 10890807817 10890807817) (lf 62245541)) (N (L 8135183 28505319452 8135183 8135183) (L 12865039 6768203829113896 12865039 12865039) (L 27836386959 25549634572 27836386959 27836386959) (lf 8882779749193900)) (N (L 28635902613 58803808 28635902613 28635902613) (L 12668723873940 7191381591232576 12668723873940 12668723873940) (L 45591 16792291436580 45591 45591) (lf 32302651)) (N (L 10069194215795726 6766277536267288 10069194215795726 10069194215795726) (L 17071675 58533908 17071675 17071675) (L 113245 32795846706 113245 113245) (lf 220447))) (N (N (L 4757210232804084740 218023 4757210232804084740 4757210232804084740) (L 24874667685 15420836846620 24874667685 24874667685) (L 31329718981 8174200038640648 31329718981 31329718981) (lf 60657319)) (N (L 14177456430726 13770111881256 14177456430726 14177456430726) (L 12868113 7471616935095340 12868113 12868113) (L 10891858449 7329775907523598 10891858449 10891858449) (lf 64875251)) (N (L 40185491 17336668010512 40185491 40185491) (L 25684176535 33875359816 25684176535 25684176535) (L 114375 15967658233894 114375 114375) (lf 66448093)) (N (L 59081375 6768201681630232 59081375 59081375) (L 98881 15347303863334 98881 98881) (L 66435789 31725246526 66435789 66435789) (lf 212277)))) (N (N (N (L 75403 206149 75403 75403) (L 6050564613 12803044293660 6050564613 6050564613) (L 5840189336935760900 31999188016 5840189336935760900 5840189336935760900) (lf 124645)) (N (L 5921439234722948 13420736819216 5921439234722948 5921439234722948) (L 31590274699 24200636446 31590274699 31590274699) (L 14649955853 8598061774306312 14649955853 14649955853) (lf 62248619)) (N (L 54862479 51213370 54862479 54862479) (L 25146254995 27696077876 25146254995 25146254995) (L 54893201 8390117441460238 54893201 54893201) (lf 34021435061)) (N (L 48575127 7190413076100112 48575127 48575127) (L 24878338713 14525346642952 24878338713 24878338713) (L 56994457 31720003626 56994457 56994457) (lf 208137))) (N (N (L 43324037 214357 43324037 43324037) (L 8034428933981316 13218315528220 8034428933981316 8034428933981316) (L 20745735 54568528 20745735 20745735) (lf 27576869)) (N (L 6047406603 14594741413912 6047406603 6047406603) (L 14641547789 27421874206 14641547789 14641547789) (L 16245767640260 13491046991884 16245767640260 16245767640260) (lf 34019333837)) (N (L 11416121877 17344739735628 11416121877 11416121877) (L 21181182010388 28501911606 21181182010388 21181182010388) (L 6128983214411523092 7329778860313636 6128983214411523092 6128983214411523092) (lf 64868023)) (N (L 41760395 33860679696 41760395 41760395) (L 25684694683 29978860558 25684694683 25684694683) (L 128733 64022576 128733 128733) (lf 220441))) (N (N (L 43851399 197987 43851399 43851399) (L 86569 14044563013660 86569 86569) (L 5911824443228325896 13487288883208 5911824443228325896 5911824443228325896) (lf 29151847)) (N (L 20725263 99868 20725263 20725263) (L 29123087 25813876776 29123087 29123087) (L 7825252091006094 49839116 7825252091006094 7825252091006094) (lf 32139496654)) (N (L 14592728181394 66143868 14592728181394 14592728181394) (L 16791892478100 7895343916161088 16791892478100 16791892478100) (L 60999 32792176676 60999 60999) (lf 66451131)) (N (L 41760407 6766964731039768 41760407 41760407) (L 17071647 16383594257428 17071647 17071647) (L 25475613 60911720 25475613 25475613) (lf 208165))) (N (N (L 4758337233298133510 213369 4758337233298133510 4758337233298133510) (L 31321313959 55617564 31321313959 31321313959) (L 7614145052117128 13074970468360 7614145052117128 7614145052117128) (lf 27576905)) (N (L 6581132813 17339889255976 6581132813 6581132813) (L 8737020457 27425544236 8737020457 8737020457) (L 11828556983210000 37249038 11828556983210000 11828556983210000) (lf 64874163)) (N (L 41758355 6766276462525456 41758355 41758355) (L 25683650199 33876408396 25683650199 25683650199) (L 102039 31182082086 102039 102039) (lf 129729)) (N (L 25811300496 7190826466705432 25811300496 25811300496) (L 42966744112 58543142 42966744112 42966744112) (L 48671 31726819396 48671 48671) (lf 213303))))) (N (N (N (N (L 5637 209815 5637 5637) (L 30115180688 26883428376 30115180688 30115180688) (L 99907 29978874922 99907 99907) (L 12391577405141072 31736256616 12391577405141072 12391577405141072)) (N (L 22722974343 221561 22722974343 22722974343) (L 15967659052196 8878027877404702 15967659052196 15967659052196) (L 104011 13081432325128 104011 104011) (lf 31333388969)) (N (L 6581131785 14044992935988 6581131785 6581131785) (L 91699 7471618008837172 91699 91699) (L 30253883081 13081433897998 30253883081 30253883081) (lf 30729813)) (N (L 6414433838244998 7048438636105744 6414433838244998 6414433838244998) (L 6697699689188502 8881883415887956 6697699689188502 6697699689188502) (L 23374409 8390120662685734 23374409 23374409) (lf 205711))) (N (N (L 6836920372497540 197963 6836920372497540 6836920372497540) (L 24338846373 17338547059740 24338846373 24338846373) (L 28641168005 114360 28641168005 28641168005) (lf 118467)) (N (L 7048439728771716 13426105548816 7048439728771716 7048439728771716) (L 16105366963338 24469072926 16105366963338 16105366963338) (L 5984586550283113540 11426502024204 5984586550283113540 5984586550283113540) (lf 61707947)) (N (L 40708755 17343530989632 40708755 40708755) (L 8527424343074466 33870116916 8527424343074466 8527424343074466) (L 7895689420968080 38821908 7895689420968080 7895689420968080) (lf 32943483573)) (N (L 29165431433 7261194137665552 29165431433 29165431433) (L 13219017615528 55406604 13219017615528 13219017615528) (L 63069 25549634608 63069 63069) (lf 215313))) (N (N (L 13491068014725 210267 13491068014725 13491068014725) (L 27029031 12806265531420 27029031 27029031) (L 54365831 61980268 54365831 54365831) (lf 26511909)) (N (L 10346576397 51195928 10346576397 10346576397) (L 31720821924 23129511976 31720821924 31720821924) (L 14919441935 48259084 14919441935 14919441935) (lf 66443981)) (N (L 4974933052512019460 54101582 4974933052512019460 4974933052512019460) (L 24340417173 26892341306 24340417173 24340417173) (L 8600134121530564 43016228 8600134121530564 8600134121530564) (lf 25854391406680)) (N (L 3899402765 14176633763864 3899402765 3899402765) (L 17205419664554 15972886433806 17205419664554 17205419664554) (L 108235 16245742149680 108235 108235) (lf 218397))) (N (N (L 70153 201065 70153 70153) (L 14105727527 14045636759580 14105727527 14105727527) (L 31325523653 22047377416 31325523653 31325523653) (lf 64869095)) (N (L 27824824975 15419376713758 27824824975 27824824975) (L 16535055 27692932136 16535055 16535055) (L 10892384841 62446604 10892384841 10892384841) (lf 122577)) (N (L 8139287 10877012555792 8139287 8139287) (L 10915272581735446 8881056097806400 10915272581735446 10915272581735446) (L 114393 43540518 114393 114393) (lf 26130210416748)) (N (L 50151055 23125317656 50151055 50151055) (L 25954186935 58542116 25954186935 25954186935) (L 24418845 14319200804926 24418845 24418845) (lf 201009)))) (N (N (N (L 71301 217409 71301 71301) (L 26147 8881050729097240 26147 26147) (L 102083 16385210637354 102083 102083) (L 24202299617360 7331843934292030 24202299617360 24202299617360)) (N (L 22720877189 212349 22720877189 22720877189) (L 15967659051144 6556134180149278 15967659051144 15967659051144) (L 61709003 27952979976 61709003 61709003) (lf 61182633)) (N (L 9573450028423176 51210292 9573450028423176 9573450028423176) (L 5516420955310679586 7050092735397940 5516420955310679586 5516420955310679586) (L 30253883025 27954552846 30253883025 30253883025) (lf 32827957)) (N (L 9857674860046344 8878850632083472 9857674860046344 9857674860046344) (L 8668436978551958 15343537888264 8668436978551958 8668436978551958) (L 49753 48321578 49753 49753) (lf 209815))) (N (N (L 18092549 218445 18092549 18092549) (L 30783394469 13766462820380 30783394469 30783394469) (L 30791797381 31999225966 30791797381 30791797381) (lf 124611)) (N (L 40705675 37766672 40705675 40705675) (L 14642600491 25005945886 14642600491 14642600491) (L 31863445189 14312731057164 31863445189 31863445189) (lf 16805841485)) (N (L 7400970914441363 51216448 7400970914441363 7400970914441363) (L 92725 7472305472045110 92725 92725) (L 108227 25540197396 108227 108227) (lf 16868812368052)) (N (L 7612489329617032 26881331216 7612489329617032 7612489329617032) (L 95803 29980392460 95803 95803) (L 63051 32797419568 63051 63051) (lf 206101))) (N (N (L 18616839 211297 18616839 18616839) (L 31048683143 47737884 31048683143 31048683143) (L 9816541705 64077428 9816541705 9816541705) (lf 61196965)) (N (L 4830535840239196682 26222821404 4830535840239196682 4830535840239196682) (L 12867087 24203257896 12867087 12867087) (L 6020685853485730830 31165800460 6020685853485730830 6020685853485730830) (lf 34019330733)) (N (L 28635900563 55674452 28635900563 28635900563) (L 32931932837 28502960186 32931932837 32931932837) (L 8600133718083732 14318390255652 8600133718083732 8600133718083732) (lf 32831091)) (N (L 19528687039500 6062590089247768 19528687039500 19528687039500) (L 8809174868251802 14522128550932 8809174868251802 8809174868251802) (L 104091 14318393925682 104091 104091) (lf 215327))) (N (N (L 9804456457 203117 9804456457 9804456457) (L 14103628297 15420568410140 14103628297 14103628297) (L 29180138181 6274243931687944 29180138181 29180138181) (lf 62770887)) (N (L 7258857692533894 42810398 7258857692533894 7258857692533894) (L 10633247847371790 6415948325611564 10633247847371790 10633247847371790) (L 10892382737 15970863194124 10892382737 10892382737) (lf 119505)) (N (L 8138247 12801165244432 8138247 8138247) (L 25684176563 27432884296 25684176563 25684176563) (L 108231 48319526 108231 108231) (lf 66451189)) (N (L 59063961 24199063576 59063961 59063961) (L 25819968694 15972892200996 25819968694 25819968694) (L 66437853 26356516926 66437853 66437853) (lf 205107)))) (N (N (N (L 71303 198981 71303 71303) (L 91811 11840967949340 91811 91811) (L 11428727301 114224 11428727301 11428727301) (L 6381115388755739682 8389849811308612 6381115388755739682 6381115388755739682)) (N (L 27017945737 221565 27017945737 27017945737) (L 28079659 7049265148880926 28079659 28079659) (L 61707915 6909211901459464 61707915 61707915) (lf 62773995)) (N (L 9575653213214728 47793718 9575653213214728 9575653213214728) (L 25146780339 25817022516 25146780339 25146780339) (L 28105347729 8598062579612686 28105347729 28105347729) (lf 16807930421)) (N (L 40185493 7893825645210640 40185493 40185493) (L 24878344857 29966229512 24878344857 24878344857) (L 45593 26351274026 45593 45593) (lf 200969))) (N (N (L 18098693 201041 18098693 18098693) (L 6345029317903492 12530044393500 6345029317903492 6345029317903492) (L 8036632797480068 51422788 8036632797480068 8036632797480068) (lf 28627557)) (N (L 53302923 13422886408216 53302923 53302923) (L 6588484109 25811255326 6588484109 6588484109) (L 31867640517 22024308748 31867640517 31867640517) (lf 66444011)) (N (L 11416119827 14183643782220 11416119827 11416119827) (L 15717386773 27428165686 15717386773 15717386773) (L 15725791765 32787982356 15725791765 15725791765) (lf 61031)) (N (L 15481371 28491950096 15481371 15481371) (L 11056284949042202 14522126978062 11056284949042202 11056284949042202) (L 114397 60870704 114397 114397) (lf 214297))) (N (N (L 43848327 218465 43848327 43848327) (L 15828072088710 14593515615260 15828072088710 15828072088710) (L 14112033289 16798746208360 14112033289 14112033289) (lf 64342725)) (N (L 10611335695 30115938332 10611335695 10611335695) (L 29123111 25008567336 29123111 29123111) (L 32132404879 27965562892 32132404879 32132404879) (lf 122479)) (N (L 28635900549 58769475 28635900549 28635900549) (L 16792295924900 7472856570040384 16792295924900 16792295924900) (L 42567 25544391716 42567 42567) (lf 32298555)) (N (L 10069198377858070 7188490004479000 10069198377858070 10069198377858070) (L 8740697631 14526155098132 8740697631 8740697631) (L 25475669 49901630 25475669 25475669) (lf 199973))) (N (N (L 4758336132710927364 207221 4758336132710927364 4758336132710927364) (L 22726658697 54041628 22726658697 22726658697) (L 29178038921 22852686856 29178038921 29178038921) (lf 8671741968485542)) (N (L 14177456166022 14044989790248 14177456166022 14177456166022) (L 17064489 24472742956 17064489 17064489) (L 13040392721 8314938333350926 13040392721 13040392721) (lf 65923827)) (N (L 41759383 37763088 41759383 41759383) (L 24878337687 27702369356 24878337687 24878337687) (L 126687 25544916006 126687 126687) (lf 66443997)) (N (L 50672273 7471889128649752 50672273 50672273) (L 42966744112 29974093862 42966744112 42966744112) (L 17347430951116 31993683006 17347430951116 17347430951116) (lf 219445)))) (N (N (N (L 83595 209221 83595 83595) (L 5262036981152760836 13215362726940 5262036981152760836 5262036981152760836) (L 28642218693 32002333744 28642218693 28642218693) (lf 117443)) (N (L 7047339141565572 13421542128656 7047339141565572 7047339141565572) (L 12804953031818 6767927609027614 12804953031818 12804953031818) (L 14651005509 7331836686534664 14651005509 14651005509) (lf 65920747)) (N (L 54862473 14044585826368 54862473 54862473) (L 32664021683 7895892061366324 32664021683 32664021683) (L 59089609 22050523156 59089609 59089609) (lf 32947153589)) (N (L 40184457 8879262948946960 40184457 40184457) (L 25952610985 15349980363784 25952610985 25952610985) (L 59093705 31988440106 59093705 59093705) (lf 199949))) (N (N (L 51712645 217429 51712645 51712645) (L 8034429470852228 14592710305820 8034429470852228 8034429470852228) (L 54366919 55418960 54366919 54366919) (lf 30726757)) (N (L 3896777221 17343520503832 3896777221 3896777221) (L 31855040165 28495620126 31855040165 31855040165) (L 16247379040970 43535372 16247379040970 16247379040970) (lf 34019333805)) (N (L 11422413333 53516323 11422413333 11422413333) (L 21181182003220 30112530486 21181182003220 21181182003220) (L 32940337861 8174203796737060 32940337861 32940337861) (lf 33215335606)) (N (L 49102491 11565283686424 49102491 49102491) (L 33738815147 55385102 33738815147 33738815147) (L 113307 14319173532720 113307 113307) (lf 211229))) (N (N (L 52240007 200035 52240007 52240007) (L 6587436581 14594320924700 6587436581 6587436581) (L 5912387942937561096 14311925749768 5912387942937561096 5912387942937561096) (lf 27577895)) (N (L 21378702987 13426109218846 21378702987 21378702987) (L 16537127 7191378370007080 16537127 16537127) (L 8389164252632206 51415052 8389164252632206 8389164252632206) (lf 62773993)) (N (L 14592727393412 66160252 14592727393412 14592727393412) (L 16792295917716 8880506341988416 16792295917716 16792295917716) (L 36375 7331840444631076 36375 36375) (lf 65922747)) (N (L 41760399 7189177199251480 41760399 41760399) (L 16545335 15346766466084 16545335 16545335) (L 24422989 61960300 24422989 24422989) (lf 197927))) (N (N (L 4758337233298133508 214393 4758337233298133508 4758337233298133508) (L 24874666633 17347405463580 24874666633 24874666633) (L 8177095005538440 13487288901640 8177095005538440 8177095005538440) (lf 27562537)) (N (L 10876100109 44123688 10876100109 10876100109) (L 6588486161 27693980716 6588486161 6588486161) (L 28105874121 14312731074574 28105874121 28105874121) (lf 65922739)) (N (L 48049811 7892176377756688 48049811 48049811) (L 33201942195 7895895551027278 33201942195 33201942195) (L 126615 31718955046 126615 126615) (lf 115393)) (N (L 30106267792 7472301445513240 30106267792 30106267792) (L 83919408 15349988228134 83919408 83919408) (L 115423 31995255876 115423 115423) (lf 214327))))) (N (N (N (N (L 5639 211265 5639 5639) (L 18979 27420301336 18979 18979) (L 35395 55399466 35395 35395) (L 12391577405141072 32004693096 12391577405141072 12391577405141072)) (N (L 27017941639 199555 27017941639 27017941639) (L 15965644998792 22590017566 15965644998792 15965644998792) (L 20748875 15967650369544 20748875 20748875) (lf 61197001)) (N (L 10876099081 14594748753972 10876099081 10876099081) (L 7933291059 24474840116 7933291059 7933291059) (L 54894281 14318384488462 54894281 54894281) (lf 30729781)) (N (L 78361 22586347536 78361 78361) (L 8668436978558118 30120394836 8668436978558118 8668436978558118) (L 45653 24740651050 45653 45653) (lf 206083))) (N (N (L 3412485 212301 3412485 3412485) (L 23264053893 41434140 23264053893 23264053893) (L 30791801541 27965564496 30791801541 30791801541) (lf 124651)) (N (L 3938827 14044983498768 3938827 3938827) (L 88621 6768202486936606 88621 88621) (L 5984022775292528652 19071507468 5984022775292528652 5984022775292528652) (lf 8812479994762410)) (N (L 47000211 50364451 47000211 47000211) (L 8527149196461202 6768205708162102 8527149196461202 8527149196461202) (L 43603 23929578516 43603 43603) (lf 17350255036628)) (N (L 48575113 8879675265810448 48575113 48575113) (L 13219017615512 108044 13219017615512 13219017615512) (L 47643 27965562928 47643 47643) (lf 216337))) (N (N (L 69127 212315 69127 69127) (L 5299825683971458054 13218583964700 5299825683971458054 5299825683971458054) (L 60657287 62498414 60657287 60657287) (lf 62247653)) (N (L 4829408839209325572 26213891100 4829408839209325572 4829408839209325572) (L 61954724 7190003980462120 61954724 61954724) (L 6020685853485732934 24588 6020685853485732934 6020685853485732934) (lf 66443949)) (N (L 4974933053048890372 17345813477460 4974933053048890372 4974933053048890372) (L 32930883237 27429214266 32930883237 32930883237) (L 7755433910044820 15964957597732 7755433910044820 7755433910044820) (lf 50496852056)) (N (L 19520230533132 15413589063704 19520230533132 19520230533132) (L 17205419664538 16383592684558 17205419664538 17205419664538) (L 128723 16795500060720 128723 128723) (lf 220445))) (N (N (L 3359904263 207209 3359904263 3359904263) (L 14103629321 17344184225820 14103629321 14103629321) (L 27030030985 6907425195051016 27030030985 27030030985) (lf 61198023)) (N (L 27824823947 17339227109406 27824823947 27824823947) (L 29130279 28498241576 29130279 29130279) (L 13040393805 64022540 13040393805 13040393805) (lf 121577)) (N (L 6565383 11564209944592 6565383 6565383) (L 10915271640894486 28504533056 10915271640894486 10915271640894486) (L 111303 15965226033190 111303 111303) (lf 26130210416732)) (N (L 7824008685366414 6415945641256984 7824008685366414 7824008685366414) (L 25954186911 14525353983012 25954186911 25954186911) (L 32815645 16380785122366 32815645 32815645) (lf 203057)))) (N (N (N (L 75397 219457 75397 75397) (L 84643 28494047256 84643 84643) (L 104131 55406640 104131 104131) (L 115421 8176268870715454 115421 115421)) (N (L 22722974341 213919 22722974341 22722974341) (L 87595 7189452882466846 87595 87595) (L 53843595 31174217736 53843595 53843595) (lf 16042568028328)) (N (L 9575649051678728 14044993460278 9575649051678728 9575649051678728) (L 5516420680164066322 7190830224801844 5516420680164066322 5516420680164066322) (L 54894225 31712663566 54894225 54894225) (lf 30722645)) (N (L 19253271211028 24196966416 19253271211028 19253271211028) (L 8668436843023510 14519709476872 8668436843023510 8668436843023510) (L 25473561 16242537191466 25473561 25473561) (lf 222127))) (N (N (L 5511685 210255 5511685 5511685) (L 24338844293 17339889242140 24338844293 24338844293) (L 8036632798268098 32002371694 8036632798268098 8036632798268098) (lf 124579)) (N (L 44899979 37783056 44899979 44899979) (L 6051088909 7261196016713758 6051088909 6051088909) (L 29717011141 16374323223564 29717011141 29717011141) (lf 16805829165)) (N (L 76309 14045667956808 76309 76309) (L 7126927893 7894517940256822 7126927893 7126927893) (L 124627 26345506836 124627 124627) (lf 8883330578753716)) (N (L 79387 7895337473710096 79387 79387) (L 11052161375425562 14519711049742 11052161375425562 11052161375425562) (L 38427 49839152 38427 38427) (lf 208149))) (N (N (L 4722237929827078151 213345 4722237929827078151 4722237929827078151) (L 31052353159 13219120837660 31052353159 31052353159) (L 14112034313 15972899016766 14112034313 14112034313) (lf 64346853)) (N (L 4830535840239196676 27431573532 4830535840239196676 4830535840239196676) (L 29123115 7471616398224424 29123115 29123115) (L 6020685853350202382 24742749196 6020685853350202382 6020685853350202382) (lf 31869737645)) (N (L 24333593221 17347424090208 24333593221 24333593221) (L 32931932821 30113579066 32931932821 32931932821) (L 45639 15967657709604 45639 45639) (lf 32831083)) (N (L 19528687036428 6344065068055576 19528687036428 19528687036428) (L 97855 28368250900 97855 97855) (L 128667 25548061746 128667 128667) (lf 217375))) (N (N (L 9808650761 207213 9808650761 9808650761) (L 14105727497 17344721098780 14105727497 14105727497) (L 31327621829 12666699533320 31327621829 31327621829) (lf 62770855)) (N (L 14175577117830 41453086 14175577117830 14175577117830) (L 10633247845796878 7190004517333036 10633247845796878 10633247845796878) (L 13040393745 16795500060684 13040393745 13040393745) (lf 32005804240)) (N (L 14433815 13213483677712 14433815 14433815) (L 24878343847 28506630216 24878343847 24878343847) (L 126675 13081440189478 126675 126675) (lf 66451181)) (N (L 50675345 7471614250740760 50675345 50675345) (L 25819968670 16246159497252 25819968670 25819968670) (L 58043085 27967135806 58043085 58043085) (lf 207155)))) (N (N (N (L 75399 200005 75399 75399) (L 84517 12390725860380 84517 84517) (L 5840188786643076100 29980392496 5840188786643076100 5840188786643076100) (lf 118501)) (N (L 27022140041 211867 27022140041 27022140041) (L 25144153739 7260371382986782 25144153739 25144153739) (L 8247326714725514 7331424369671176 8247326714725514 8247326714725514) (lf 65919723)) (N (L 38084233 51211318 38084233 38084233) (L 24609384083 26890768436 24609384083 24609384083) (L 59089613 8388193296097294 59089613 59089613) (lf 6705727163172169780)) (N (L 20574972553 8878988071037968 20574972553 20574972553) (L 25952612009 29978857480 25952612009 25952612009) (L 59093717 27961892906 59093717 59093717) (lf 201993))) (N (N (L 18106885 211285 18106885 18106885) (L 8034429471640226 12804923349020 8034429471640226 8034429471640226) (L 101959 55412804 101959 101959) (lf 30724709)) (N (L 13904191757451 13424765463576 13904191757451 13904191757451) (L 14642600485 26885001246 14642600485 14642600485) (L 8318658068976836 24739072012 8318658068976836 8318658068976836) (lf 62248653)) (N (L 3898878469 14595960645708 3898878469 3898878469) (L 21172725499924 27696602166 21172725499924 21172725499924) (L 6128983214411523140 11429457447972 6128983214411523140 6128983214411523140) (lf 60983)) (N (L 15482395 8881874289082384 15482395 15482395) (L 11056284544029722 29967802382 11056284544029722 11056284544029722) (L 113363 61921328 113363 113363) (lf 217369))) (N (N (L 52236935 220075 52236935 52236935) (L 8104935117636742 48788508 8104935117636742 8104935117636742) (L 14114132489 24731719688 14114132489 14114132489) (lf 64342693)) (N (L 20718095 33874049052 20718095 20718095) (L 16540175 7050091124785192 16540175 16540175) (L 32132402831 31723673612 32132402831 32132402831) (lf 62772943)) (N (L 12389946041476 58820192 12389946041476 12389946041476) (L 16792295924884 8880231464079424 16792295924884 16792295924884) (L 61011 31181557796 61011 61011) (lf 66451187)) (N (L 10069198377858062 8877339877325848 10069198377858062 10069198377858062) (L 17071671 15971277393940 17071671 17071671) (L 25475661 51474500 25475661 25475661) (lf 202021))) (N (N (L 4758337232222555140 203659 4758337232222555140 4758337232222555140) (L 31317118629 15421642156060 31317118629 31317118629) (L 31325522569 24731738120 31325522569 31325522569) (lf 119401)) (N (L 74257 14591099700776 74257 74257) (L 12866065 25009615916 12866065 12866065) (L 13040390673 22854259726 13040390673 13040390673) (lf 64349875)) (N (L 40185479 6062589015505936 40185479 40185479) (L 33200369319 28507678796 33200369319 33200369319) (L 114327 26350225446 114327 114327) (lf 17419646130396)) (N (L 59060881 25004373016 59060881 59060881) (L 83919422 29978872870 83919422 83919422) (L 49759 27968708676 49759 49759) (lf 220469)))) (N (N (N (L 99979 213321 99979 99979) (L 5263726381306497570 14177439071260 5263726381306497570 5263726381306497570) (L 30789702341 55403570 30789702341 30789702341) (lf 117411)) (N (L 7048438653193348 13422884311056 7048438653193348 7048438653193348) (L 16105367230114 7190140077239326 16105367230114 16105367230114) (L 10891856397 8176261622958088 10891856397 10891856397) (lf 62772939)) (N (L 27955371144 14044996081728 27955371144 27955371144) (L 25146779283 28501387316 25146779283 25146779283) (L 30253879953 12667239552020 30253879953 30253879953) (lf 34021427925)) (N (L 48575125 25002275856 48575125 48575125) (L 25952610969 15972884860936 25952610969 25952610969) (L 59093657 32793749546 59093657 59093657) (lf 206093))) (N (N (L 43330181 218453 43330181 43330181) (L 85543 15417347172380 85543 85543) (L 60658375 60925544 60658375 60658375) (lf 28625477)) (N (L 6047408653 39863832 6047408653 6047408653) (L 45438116 8881876168130590 45438116 45438116) (L 16247378252996 16377544461324 16247378252996 16247378252996) (lf 66444005)) (N (L 11416119813 53560908 11416119813 11416119813) (L 24877819557 33870641206 24877819557 24877819557) (L 29718055573 12667243746340 29718055573 29718055573) (lf 25854391406680)) (N (L 49100435 11840162641944 49100435 49100435) (L 25145726619 58530830 25145726619 25145726619) (L 114379 14319978842160 114379 114379) (lf 212253))) (N (N (L 43855495 204131 43855495 43855495) (L 5513169417 15418957791260 5513169417 5513169417) (L 5912387943877872648 19094576136 5912387943877872648 5912387943877872648) (lf 29150791)) (N (L 27821153931 14039999596062 27821153931 27821153931) (L 16537103 26887622696 16537103 16537103) (L 8389164252630158 54566924 8389164252630158 8389164252630158) (lf 122605)) (N (L 14592728181380 5569595485728784 14592728181380 14592728181380) (L 93751 27430787136 93751 93751) (L 60951 8176265381054500 60951 60951) (lf 65918651)) (N (L 50151067 8878027072098328 50151067 50151067) (L 8471211551 29973569572 8471211551 8471211551) (L 32815701 62484590 32815701 32815701) (lf 220457))) (N (N (L 20573393543 215971 20573393543 20573393543) (L 31321313957 58769436 31321313957 31321313957) (L 8177644761352328 15961199501320 8177644761352328 8177644761352328) (lf 12673603213496360)) (N (L 6581132809 51204136 6581132809 6581132809) (L 8737020433 28499290156 8737020433 8737020433) (L 30253883085 16236883763214 30253883085 30253883085) (lf 8813030826419378)) (N (L 41758343 8877338803584016 41758343 41758343) (L 33199842983 28508203086 33199842983 33199842983) (L 8670640303869078 7331840713066534 8670640303869078 8670640303869078) (lf 66175168)) (N (L 30115183768 7894513913724952 30115183768 30115183768) (L 50691769 15972892725286 50691769 50691769) (L 114383 31193092176 114383 114383) (lf 219447))))) (N (N (N (N (L 4650039322884967428 213313 4650039322884967428 4650039322884967428) (L 20003 27688737816 20003 20003) (L 38467 58545194 38467 38467) (L 24202299619416 32005741676 24202299619416 24202299619416)) (N (L 27022135943 201607 27022135943 27022135943) (L 8175441434724488 6345027946043422 8175441434724488 8175441434724488) (L 5948486421909898250 25537051656 5948486421909898250 5948486421909898250) (lf 61196969)) (N (L 10884489741 17343527843892 10884489741 10884489741) (L 15450533427 7471892886746164 15450533427 15450533427) (L 28105872017 16379968805902 28105872017 28105872017) (lf 32828005)) (N (L 3361483273 23123220496 3361483273 3361483273) (L 8668436978558102 33878505556 8668436978558102 8668436978558102) (L 23374361 44589098 23374361 23374361) (lf 207763))) (N (N (L 5509637 215373 5509637 5509637) (L 30781297317 12392068042780 30781297317 30781297317) (L 28642216581 31197065320 28642216581 28642216581) (lf 120515)) (N (L 11278859 15419373043728 11278859 11278859) (L 6588487205 7049677465744414 6588487205 6588487205) (L 5984586550283113484 24733293580 5984586550283113484 5984586550283113484) (lf 121453)) (N (L 47001235 50415168 47001235 47001235) (L 8527424074368146 25012237366 8527424074368146 8527424074368146) (L 42563 48310292 42563 42563) (lf 17350255036596)) (N (L 56963721 25807585296 56963721 56963721) (L 13219017609368 114188 13219017609368 13219017609368) (L 63071 31186800688 63071 63071) (lf 218385))) (N (N (L 3936775 218459 3936775 3936775) (L 24606232199 14592978742300 24606232199 24606232199) (L 8106588688450694 62504558 8106588688450694 8106588688450694) (lf 64344805)) (N (L 4830534739116168196 24470383644 4830534739116168196 4830534739116168196) (L 12867111 7893691427481640 12867111 12867111) (L 6020121941324106766 25517645836 6020121941324106766 6020121941324106766) (lf 62233261)) (N (L 24333593235 55617571 24333593235 24333593235) (L 32930883221 27697650746 32930883221 32930883221) (L 8600134121530516 23933772836 8600134121530516 8600134121530516) (lf 50496327768)) (N (L 9998687764228108 17337741752344 9998687764228108 9998687764228108) (L 17205419660442 16385203297294 17205419660442 17205419660442) (L 108187 16386939738160 108187 108187) (lf 210207))) (N (N (L 9804452359 209257 9804452359 9804452359) (L 6587435529 52465692 6587435529 6587435529) (L 28104298121 8174062599686152 28104298121 28104298121) (lf 61197991)) (N (L 27824823943 17343522076702 27824823943 27824823943) (L 29117967 30108860456 29117967 29117967) (L 10892384785 14319978842124 10892384785 10892384785) (lf 62247633)) (N (L 14430743 12388846811152 14430743 14430743) (L 10915272581729302 30115151936 10915272581729302 10915272581729302) (L 126681 16240104988710 126681 126681) (lf 26130210412636)) (N (L 41759377 6767789364766744 41759377 41759377) (L 25954184863 15349987703844 25954184863 25954184863) (L 59095765 16795517904976 59095765 59095765) (lf 207153)))) (N (N (N (L 83589 220481 83589 83589) (L 85667 30104666136 85667 85667) (L 100933 58552368 100933 100933) (L 115417 8177093504442430 115417 115417)) (N (L 27017941637 215421 27017941637 27017941637) (L 15489579 23126890526 15489579 15489579) (L 61710027 31711090696 61710027 61710027) (lf 29153899)) (N (L 9575653213215756 14594749278262 9575653213215756 9575653213215756) (L 5516420955041973266 7472305203609652 5516420955041973266 5516420955041973266) (L 30253882057 31981100046 30253882057 30253882057) (lf 30722613)) (N (L 19253271211016 6556819495873552 19253271211016 19253271211016) (L 25952612021 15346490689544 25952612021 25952612021) (L 45641 16792293009450 45641 45641) (lf 210183))) (N (N (L 9705989 216399 9705989 9705989) (L 30783396517 44060700 30783396517 30783396517) (L 8036082504795268 55409726 8036082504795268 8036082504795268) (lf 8530729332999330)) (N (L 53288587 51191824 53288587 53288587) (L 14641550885 7472302250819614 14641550885 14641550885) (L 31864494789 24734869516 31864494789 31864494789) (lf 12815647313020972)) (N (L 3898878483 14183106911304 3898878483 3898878483) (L 15717393957 25817546806 15717393957 15717393957) (L 108179 27956125716 108179 108179) (lf 17350251358388)) (N (L 8141339 8880499899537424 8141339 8141339) (L 11056284949046314 14521858541582 11056284949046314 11056284949046314) (L 63003 51415088 63003 63003) (lf 211225))) (N (N (L 37556871 215393 37556871 37556871) (L 12529537205382 14043757704220 12529537205382 12529537205382) (L 14114132549 16385215880254 14114132549 14114132549) (lf 62245573)) (N (L 73231 28496930844 73231 73231) (L 16540199 24471694376 16540199 16540199) (L 32132404935 94220 32132404935 32132404935) (lf 34019318445)) (N (L 28628560517 58769443 28628560517 28628560517) (L 32930876053 33871689786 32930876053 32930876053) (L 61017 16242535618596 61017 61017) (lf 32831035)) (N (L 81439 6414433812757528 81439 81439) (L 8740697655 55388180 8740697655 8740697655) (L 8811378329097370 27963990066 8811378329097370 8811378329097370) (lf 218399))) (N (N (L 9808654857 209261 9808654857 9808654857) (L 10421727417092104 53516316 10421727417092104 10421727417092104) (L 28104297097 22315813896 28104297097 28104297097) (lf 64868007)) (N (L 14177456430730 51199006 14177456430730 14177456430730) (L 17064493 24204306476 17064493 17064493) (L 13040392777 6274107298039822 13040392777 13040392777) (lf 30729779)) (N (L 14429703 15412515321872 14429703 14429703) (L 25684176551 30117249096 25684176551 25684176551) (L 108183 14318390779942 108183 108183) (lf 66448109)) (N (L 59063953 24467500056 59063953 59063953) (L 25819966622 16383598451748 25819966622 25819966622) (L 66435797 31188373566 66435797 66435797) (lf 208179)))) (N (N (N (L 99975 202053 99975 99975) (L 7125357093 12528165338140 7125357093 7125357093) (L 5840189336398889988 31197024304 5840189336398889988 5840189336398889988) (lf 120549)) (N (L 27022144137 99875 27022144137 27022144137) (L 31590275755 8878852511131678 31590275755 31590275755) (L 105037 8175849306094600 105037 105037) (lf 62248651)) (N (L 28089589385 48842298 28089589385 28089589385) (L 32662973107 27427641396 32662973107 32662973107) (L 30253882001 8599299530203150 30253882001 30253882001) (lf 34021435093)) (N (L 40185481 24465402896 40185481 40185481) (L 25952611993 55382024 25952611993 25952611993) (L 56994505 31183130666 56994505 56994505) (lf 206089))) (N (N (L 39129733 212309 39129733 39129733) (L 8033879178167428 45111324 8033879178167428 8033879178167428) (L 20746823 58558532 20746823 20746823) (lf 27576901)) (N (L 3896777227 14044985595928 3896777227 3896777227) (L 14642600461 8880501778585630 14642600461 14642600461) (L 15146256012484 43010060 15146256012484 15146256012484) (lf 62248621)) (N (L 7121154581 15420594372684 7121154581 7121154581) (L 21181182010404 8881054755629110 21181182010404 21181182010404) (L 6128138514200037396 12666706873380 6128138514200037396 6128138514200037396) (lf 64874167)) (N (L 41760403 30102568976 41760403 41760403) (L 25684698795 28368247822 25684698795 25684698795) (L 113355 62446640 113355 113355) (lf 218393))) (N (N (L 39657095 221537 39657095 39657095) (L 15829951136902 13769684058140 15829951136902 15829951136902) (L 5912387943877872708 35657736 5912387943877872708 5912387943877872708) (lf 60132005)) (N (L 8134155 83484 8134155 8134155) (L 29130289 7190828614189096 29130289 29130289) (L 8389164252632262 32797419532 8389164252632262 8389164252632262) (lf 62770895)) (N (L 14588969297028 66123811 14588969297028 14588969297028) (L 8597655513548948 26893914176 8597655513548948 8597655513548948) (L 42519 31718430756 42519 42519) (lf 66451179)) (N (L 10069198377856014 21246262296 10069198377856014 10069198377856014) (L 8740695583 16246155302932 8740695583 8740695583) (L 32817757 54620240 32817757 32817757) (lf 207141))) (N (N (L 4758337233296296964 211321 4758337233296296964 4758337233296296964) (L 24874667657 17345794844700 24874667657 24874667657) (L 8177645701663940 35676168 8177645701663940 8177645701663940) (lf 27577929)) (N (L 2285640201 14594745608232 2285640201 2285640201) (L 17064465 25814925356 17064465 17064465) (L 11828556983736336 24733310990 11828556983736336 11828556983736336) (lf 65924851)) (N (L 48050839 6344063994313744 48050839 48050839) (L 25683650215 30118297676 25683650215 25683650215) (L 126663 27960844326 126663 126663) (lf 129761)) (N (L 59081361 7050088977301528 59081361 59081361) (L 42966744112 55397414 42966744112 42966744112) (L 48719 31189946436 48719 48719) (lf 210231)))) (N (N (N (L 83603 214345 83603 83603) (L 5263725831013024772 14589757504540 5263725831013024772 5263725831013024772) (L 27567426181 94291 27567426181 27567426181) (lf 120551)) (N (L 7048439726935172 13424763366416 7048439726935172 7048439726935172) (L 16103487915146 7893827524258846 16103487915146 16103487915146) (L 14651005453 8177086256685064 14651005453 14651005453) (lf 62772907)) (N (L 13380115 14594751899712 13380115 13380115) (L 32664022707 8881879120920628 32664022707 32664022707) (L 54891153 22855832596 54891153 54891153) (lf 34021427893)) (N (L 56963733 7050087903559696 56963733 56963733) (L 24877814425 16383591111688 24877814425 24877814425) (L 56988313 24742749232 56988313 56988313) (lf 208141))) (N (N (L 51718789 221525 51718789 51718789) (L 14438951 17341499861020 14438951 14438951) (L 52792967 61921363 52792967 52792967) (lf 28625445)) (N (L 10342375949 42807320 10342375949 10342375949) (L 31720821924 30106239006 31720821924 31720821924) (L 16247379040964 24740647948 16247379040964 16247379040964) (lf 62245581)) (N (L 11422415381 53516355 11422415381 11422415381) (L 24877819541 7894518477127738 24877819541 24877819541) (L 32941386389 22860026916 32941386389 32941386389) (lf 50496858216)) (N (L 49100427 13214557419544 49100427 49100427) (L 33737762475 15349981936654 33737762475 33737762475) (L 128735 15969252575280 128735 128735) (lf 215325))) (N (N (L 52252295 207203 52252295 52252295) (L 14103629349 17343110479900 14103629349 14103629349) (L 5912387943877871624 5851894024521736 5912387943877871624 5912387943877871624) (lf 29150759)) (N (L 21378702983 14044987168798 21378702983 21378702983) (L 29130283 7473128226723880 29130283 29130283) (L 8389164117101710 60870668 8389164117101710 8389164117101710) (lf 62773969)) (N (L 77335 6765864145661968 77335 77335) (L 10911423350197270 7895481355115584 10911423350197270 10911423350197270) (L 6165082517612825622 8177090014781476 6165082517612825622 6165082517612825622) (lf 17351060346042)) (N (L 41758351 22588444696 41758351 41758351) (L 16545311 29978871844 16545311 16545311) (L 24422941 64057460 24422941 24422941) (lf 210223))) (N (N (L 22720877191 217465 22720877191 22720877191) (L 31317117577 66123804 31317117577 31317117577) (L 8177645701663880 8175024672367624 8177645701663880 8177645701663880) (lf 61198025)) (N (L 10876100105 14044990838828 10876100105 10876100105) (L 8737018385 30109909036 8737018385 8737018385) (L 54894285 16786641674254 54894285 54894285) (lf 125557)) (N (L 48053911 21244165136 48053911 48053911) (L 25683644055 30118821966 25683644055 25683644055) (L 111193 8176265649489958 111193 111193) (lf 197891)) (N (L 30115183760 25809682456 30115183760 30115183760) (L 99007 16383598976038 99007 99007) (L 114335 31729965136 114335 114335) (lf 210235))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (q (packedGroup 6 0x4035f0f2f2826e7999e220c65edf2c99edd7c2ddc63a05ec329282727b05f077c086aa38d8e463175f030a982960115eff2ff82fe0dd83c97bece163fc5ef70d99e657bccaf22bb870d7bbcbde3ba5eeb05f838d7b9c9122e75ee32e589797b7c31a7668e817b6c27e2ef8e22772470b44690f11c1c7062bd87097b5cf8642a91217b4ce9e7b3ce163b25e6b79a8e797b2cb722dd87897b1ca4a7b0ce1229c5ebf1e887e97aec5ee1fd5eb709683917accb327905eaf36189797aac17e0e55dc772490f1044c11203e80453fccbea2c58bae77147631b187623fc900344690013fbd12a3fb508343c8e812afd12a4208abd77fddfe1fc4a8f2cc8a8d7a9cdfe3a0501f408901d417d0e24175ea33618a3225d5e9f09c8e12773485721580457a6c0d60c758ab05f80d662a5e971ea87e97a2c35e2fc9e897a4c2720c65e8f0d78bf22c59e8b2ec8c0e425912a3e39c371f09c357a1ce163a05c4b39a9c497a0cb162ec8c0d79fc79e1fa5e7b1829c4d79dc2a22a35e732968b9d79bca1a26e5e6b2ac88b9799c26e0e45e633258469797cbb277c5e17402901a44a90aa3e390a678583a575eca5275e5e5b77c82c642b83a63e8d0223e85e5743e8ff5794cbb22c69df20c69e4f4279e4b43e8f6576addaa0e95e4744691163b35e07402901a44a90aa3e390a60e98b4a3035dfb7818f8d3e7cf9e77e87ed170c5c26db5e432948bda2a35e3f2948a8d78ec8362a15e374069dba0ea5e332948a8578bd0aa4295e2b0d98391789c392788ddb63d85e1f7148319051c87e2be414305080120515e1b2fc81a20eb5e172a88c0d772ca4a7725e131898781783ce9e3b25e0b1898789781d12a4255dcf2c38a4a7735e031fa9dff4299dfb42a901977dc6261c35ddb09f9dd977ccb1a3035def21d88fd77ad11a4455de72fc87a60da83a5778d11e41c8a71777d09a70e503b446903941cd0fa41c5ddb2ef9dd72928b0229c9dd37259c39773ca720c6906f41b911a3d85dcb29c907243e8f7e0e45dc73b28c0e720dc824455dc32d78ec976fcdfe3b25dbb42a8f9d76dd11a3de5db342990aa4405daf1eb9c3e76ac7ea769cf8e44a9009768cf8e44a8f75249c9262e7443f01a843d767cbda20d8a8975dcb260c74fb703a8fb64428f21338cce23378af9752c41e3389d491bac41e1d186ea2be8ce275d5d9b4409d9742a8f6d3f1cca62a08e5d3e9cfc63e95d433339d41764c1622e75cff3368d3e73f84ad763cd3214e5d7f1099d7d762cca63935d870749d8302b8af975fc24a1a39ce975ecbce2a35d7702f84a51bec6fa2be5d73056853d75bc80a250883175ac4261a08dea19250334249031759c87a23f5d633318c5d757c87e011482f2028a6620b5d5b1098c3e31284ae00a8651755c426009803212b8c421945d532cb8af9753cd6e3175d4b02f84a9728c07e7285d470df837a0115d4302c84ad3cdd10e3cd4eff3bf800d74fcd3e3765d3b0de87893c0cf020035d373508b9d439cb2e2a34fd325989562e74f734428fd13c6c31e3c68f7138acb9225d428b38a828a3c390e5357cd1e32c8d5e30990d244290b1219c8122195d3302f8af9437c0b21294fc74438fc53c5cf164375d2f106808232b8471430cc263c590c174ac81602d89aa335888d749cd2a34b8b9d748cc5e011849a317804639c9d1f0c08715746c03214a864d745c41a32a8dea11d801a1925d1337a8e4d743c01200584a630f853d742cd3214f4fd708f86113c1cf063f55d07204808232b885d740c8120208cae2184f570a18f0f3c38f5573fc02614f497f2b4871525cc97e2db897173ec91a25d5cf72cf88fd73cd0da3ced0923ce502f43a902d73bd0d23585ceb37a864d739c41a0208cae11b4fab43590ea3ea5ce335181661505cdf34f853d078d12a3e341df07780260785cdb37a868a3955cd70598b9d734cdea3238e49733c15e2e75ccb0568d321515cc73368d2636c5cc31fc9cbf43d90fa4045cbb43f9cb7438904171acbf62948b2a2be58cf13184b663357572fd89fa24489b1238cbfa71a48c723888c62be57535d497562be5cb3350853d37bcdee39d5caf3ae8eb63175cab36483ca729c372011490321e887e12b48f72408aca23d5ca32048a823298865727cd3a34d8b9d726cb3e0d55c974269c93446906d723d07243e8f7d722cbb20e38c0a721cf7a720d11a4265c7f242894971ec92226f5c772cd8a0621d9c7334588fd71bc73e0a8835527dcbfa21d891227d89b171ac87626e5c673ac8ee9718c91225a5c5f34f8545716cbf22c982c60eb9c570c79c533e3912a3d75c4f0d9876140acd462e7478740a910e41947831e18b9a1e04d930bc836e0f24d7335c8d923175c3f2fc835e70f4d7735d8d963175c4b18286c5711c12e23e5c432c98e8170fc7ae70d5c3b2fa8b022e98c0d70dc2da0e95c332ea89e62525c2f2ea8bea2798c072c68c05314cc5230b807a11d5c2b092864965cc40a10f405365c805e01498b165cd97201298c9) (packedGroup 6 0x9c9ec241b8315815c22a04590f9747c48e74748af22b8e79814c19e08e604f384a0392acc08232b847522bcab222b604b078909630560432c98c157ecc90a2625e8376d90e179bcbb28105e531898705785c07e2175e0724489b1775c91a0114f0303a8f023c95d8f21d88ed75bc25a7905d1b01b80762a25d0f0c09cff02a8af972acdfe722c25a2a45c6f01e8a91633c2f6011512b2ef9fb1446cbea794510f2fa9e05442cbea78550fb2ff9ca943dcbea72248bf2c188bd43acba677550e32f29e65433cbfa79b443f321843d42fcbea7a050bb1089d8d42dcc7a75b50b31089cfd42ac4c2633403700d9d193f5c4163f550931089d0d408cb3271b43ab2fc83a9305cbea30546231058621186c41618646171058615187c4161874613105861120ac80a20a4833202883110ec40a10e44431028441263cbee2634a732928a7129aca4a29a4c132fa8c110e8cbf20e843af2fc83ad266cbee26649972fb8995262cbee26249932fb899110dc40a10d4fbb4088fb93fad0223fa4b6342a8b613d3d0aa3d34f8742a8f853cad0ea3ca504744390453c0d10e3c0505343890513d2d0e23d2508f43e90f53c4d11a3c4504b44690493f8d11a3f84f1f44a8f1d026d12a0264fff44a8ffd3efd12a3ef500740190cd40dd00640d4f2f4248f2d422d10a422490f442890d3bfd10a3bf4c2742e8c25422d0b2309508742f8c25411d0b63094b634238b613c7d0862d84f134228b61243d046243409b3c78099003cf12003448b1038489811c2da0e9cbf20e960432c68c0b2fa8c0980fc0321935e3b2cb8bda78e603b39a9c417d3cbde7d35d431079d4175cc42275c50df10790dd732c4227325cdb32a9cd973ac42673a5d171a29d15240c41e2405cb31089cb171ecbfa71e5c5f1089c5d11dc41a11d44731068471216c8122164863204886137eca5a37e4257297825511ac41a11a446f106846d119c41a11944ab10784a912bc41e12b45371088535129c41e12944a310784a1127c41e1274a972948a952a2ca522a24a932948a9124ac81a24a485f204885d26ccbfa26c488f205888d151c422151453b1088539150c422150453f108853d26dcbfa26d49af2fe89ad26ecbfa26e49bf2fe89bd193c42619346531098651192c4261924647109864570ac42670a5eff1f49efd738c4227384d932ff8d9122fc9e222f43cb2ff83c980dc87a2be603321d8a0e23f4c070b38b1a2fa831e7938c0580bcb1a3c69c3980ac91225d4f1b3c690ad809c2ce1b35f4f2948e3a7d35fcb09d9fc92a1ccf62a160233318d19803cbfa21d8af97d4c6666a45e5f4008f9177cc7d20bf870d3dbce263db5de32fa9f51429cbca78a5057389a021410d0aa4154f6f2928bca3db503b21b9c7e22c903a4124f6f3b2827e7784f672fa9df2429909e42a90fa4408f667f64f6b2fa9e5d2a1ca520378b268038aba2ac831e3da8f6e43890aa410910222d8e8e2078dfe2a14e877718e857b0cb262f29ec17f6cb260378cf67f660232f29fb1303cbea303601f0d79c35806ce6a3a060173a78ff1804de260c4600f2948b2633da00e3a28ab643f910243890aa4108f6e22d8312207825a2a2600f2c980de33d831e7668e89802cb96352511744691163b260073008ef9800cbf20b183a57ffcbbe09c9e29798c41a7985ffb1e887ed7fdc25a78f5ff32c78cf63a25fef3ab8eaa3175feb2dd8b9a3ba503f43e903d7f9de4e0c44d6735e8d657f8cf6643e90121fa5fdf7f087e5716c1b27164f8b4088f897f6dfc60c74d673598c5d7f5ddb23a25ca70db9ca57f4ce6a3a248bf33d80da20888bd79dcb3279d4a6f2928a6d7dcdf721fd5fcf09b8bbe7f2ce227734f8f2fc87f2402901244a90fa3e390f60e99fc72ae8e897f0ddb64034ff73e590fa3fd9f417efd05a3d05eeb2f19ee9772cbbe7725fbb10686a57edd01a1fd5fb309f9dc97ebc82222b5f871a99f861aa5fab19883917e9cfda3c2c00e4248f097e8cbb20d79e5b2fc9e5979dce4279d5cdf1089cdd7e7cc8a3175f9b0b183192a3ca522f78a8d7e5c0d20c75f9318986a57e3ca4a0968a717e2d09a3ded11a3de83957e1c07a11b5c372fc9c357e0ceee7d2507b42a90793d4d0223d4505b44a9059742ceb278243231089d090c4c3222a883117dfcfee4025f7b2d78b460e45f7728889717dcc31a7dbde4a4045f6b2a88a9e1b35f672928b0a09f8e222ef8a7178eca5278e5d9f2949d9d22eccf62c780da21b89d622e5f6342b9f5f40787f57d6c7aa1f95f572fa9e027a05f530b39e517cecbea7ce5f4f2108a85214c85202150e72948bde39090e57a4cb0e7a45e772948bde79d5f4b56195ee57f9f472fa9e8242990aa40685e61fd5f4311f86cd7cfca0a2385f3b77f9e817cdc5e61fc4fc34388fc17ccc2ce1b284ca0c75f2f3618be23ba5f2b09c83917c9c2c67c8c7b276acbf276a5f1f2949e751c2c70a4455f1b1e982c61fa9da67795e372fc85ee0689e361fb5f171fa9ed27c4ddea)) (q (packedGroup 6 0x3059e4e82a50474118cf98e2c41e10685098e1c07a2a5638301e80822a25fd77f58c09007cc3a0078c5a0aa8e4e78f637f37f9db18ded00633e636f20da2c989ad08e792a36d767cb2e78e9d9e37f825a89a629f8a790998ddcb2e89863732c983198dbcb2680e9ff60c6636b2ca8bce8d38dea70aa35189ace6a89a636737aa3633268e4d8d7cb2a2f3a34b78ca34a78f635b2f68a958d5c3760fd63533938ca62a2634f78f9e32092a34b01f82a98d1cb722dd878d71cca3e71c634328f9d058cfcce212b633b36385818cdc92201163332cb9d9d8cbc11603f80458cacb1a303632733e90063ec63232e489698c7c7ca0dd87898c6c1e280761fb87ea04576ce03a76c8f698c5c88607089b1822ccea822631332988f98c3cc4a39562cb04aa2c98c2ce2643a608f2e9a08d81ac36e81a63070b1a231003c176003630333e80ea432cf2e43262ff0b3a2318bec36e2e762f7272890a2645edf37f9edd838cb0a8385c4b7128ffa8554fe709d8fe5869cb3686962f33ac87898bbc37a19242f30be82f18bac0d60c462e739a94958b8c44a0115dbb3849db928eca3a04a8b3623f62df0d7a0018b6ce9e3b35f0b03188f176edf0a29a5c4b0b69c493feddba3fe62d7385a015712c7ba7124fe72ee9dcd19cca723f986718b4cd5a3b362cf15e9cca16262cb3458a3e23d62c739a96798b0ce1638496358afcd8a16262bb8aea2c28af9b0d8b0c54e15999818afc55a66262bb6a19a7e154996d8adcc4239562b301ea2af32a84758aac7c21ed95558a9cb168a95e1f0b19e1e80062a72c28b2650462a33328cc62be629f412894d8a6ce6a4cb62970b383198a4ce222eda1418a3c82229b628b38893158a1ce8276c8c098a0ce6a4f7627f39a967589ecb264239e4a3a28aba0c662771e29cb21e06273005853d41dc82241d626f14b8c5d89ac2ce7b74fe741e8fe5899c3662f28395898c87628288fd443c7ae0b6910e1fa620f88388ed897cfde3c58d61896c26e0c662571f186267b25e1b0b69e19725dc967d962530348311777ddb677742bb2f88d8625a42b30ae801a0ac624f031851543dc9e605f90f5892c27244662473848e81890ccce12b623f3848ec988eca3208e62370d88f0988cc26e446400f05f816e20a9036003622f056804588ac7ce833622709c9081888dc3a4269c927b0621f7218f69886cdea395621737f908e80e621327f89b5883c076219620b2068b9d881ccaa392620306c83a1813e04e76c9c3987fcba630261fb77e9c3987dc1a20885e1b1f09e1987ccd4687bc16614f5df72b48ace1f19df587ac36a879c7be0ea61e30dd9d09344cd063448c5d877cc9a349cd263176153069a15226461db06983a1875d09e79290963fb82ce0c6831e09680c61aa8512874c60611e86c9873c36a1efa001301c0d230161cb327885d871c35e0e961c32238af941dcbb671f907629a61bf2ae8e7986ece2609f9a6586dcf76078905a86ce15a0e861af06883a986acc4239361a73458a3623f61a32468979867dc86303619b78b8c0d865cde639361932bb88fd863c87626b607f76d9dea81f48af423903e22b618b0d78391861c90a3c761832e589757ecc86e7ec60872e98b022778822821617f0708045823e08e29c617b2188c9e25d617733d9fd185cc1aa26361238488ee9718c9fe7185cef4229ced79ac0da33d9e6985bc89e229991585addfa302616718f8df9858caca2bc8355857ccae2195cd31a89cd21ad50a341790a1856cab626361571ee836a81161532d683a1853c0a614161130d7a111852c2ce7a461472e48ee9850df0a29c613f2229c6984edd1a1456137282a0ad84cd03e22c612f068821984acdfe29a61272ee82763898a7182dcb2237f8a96207a0b622c61232e48979847c49239c8ce5846cc22101611701d8135844c1a20e8610f4148f81842c09e04d610704da10300a82a983fd05e3e6414702b81457e3cdfe7e360fb0c6a0f72ae8e8183cc07625c60ef2f19db6412838e83acb5a25260e72458c5d838df663889f0935ccd72837c91625a60db39b862e37e60d7317a0d32478daa26b60cf0dd86267bf878a1e08eba75c60cb1df8b9d831c3760f260c300c82a982fcc42392607b0bda07982ec15a7375d9b82a9d9a80e60b72ad831d82cc81e25c5ff737f9ff5727dc9e269892982bc87626c60ab0b3831d431c86e263504741190c5829c81e29a60a32458b9d633c302633609f0b1835e0e8609b078909630360977258a69824cbb2303835e42581e20e8608f724909a30350774149075822c47a142608729b9c92820d09a30242f30bc804581fdf7a3b2607b18a825581dcca62175dc77718a69397c91226b4e533978c3239450832c38e122ee8a727739c922ae9081225ce6a2c38a4a3848bba80e90ee43c8abe724889629a4fa765c8fa61806073242898d81bcb5a263606b0bc8255819ca96818dd061ad605f3c29085226c89a2af5fc7792908e2c99fc67a4605b2f29e0d0c5cb26) (packedGroup 6 0x519d7e661844f313c8dd9100d8465fa87e22fd8bfe915a45a100977e5d8974290f97220fe87e21638bf62ff873e7d294655c8c5665da44031f8858e915a45a5c887221009cc692044032b88ae62ba8ac65d497ce100973690c985a60a643313398295c8e45a9158b822dfa45e1e3a4321f8858e100a4b26099722918d74e6049585917e4561f887f9916e4561f88b822df867a1e2a43e1fe64571f88bfe1f7a43f1f8a43d911c6de1f7642f33384a1187cdde18744032fd8bfe0d2822a10057eb1f88bf65fa8ef9800c7de1e2589f5d3981360497c5626c4d2616c56656157eb61187e2067985a2e08b7e2fd8bfe2d983fe0fe87260d287fa1e286825fa8ee91fec7fa618585b2fd8bfe918582f009853d604c56660958073238d195fdc36a80057f32fd8bfe5ce83fd5efcc965ef57eb37482395f5cbf62ba8bfe2b1a4455efc4fe5eec07211b578718987dd5cec1220fe546750987ae519571f5c7973a13397d55c7c4d25c757275ee9726135982d5decd8a3ba47fb2ff87f95c5d81e5fa84b65ef47fb8aaa482597458f5de84b22ff98265c5984616384a2127978633380a61fea465163d8465c598265de8bfe1fe97f25fd84c6169858e626989e91698115fcc59e5fc578716b984e90b47fb1fe87dd5c5d8265dea4561c797865c585b2165985a91798055e1e4561ff9785915d84690fc72690f571f136971d5f9cbfe920a4965f9584f33684a15e1cae62baa4555dcc0b2127571712c97165da80b2127871e607571712c984e5c5978633384a21c797715c5c4b213697725c5871e60d584f12c8bfa2ff81de02c90de1278cce1c7822a5cad84e5ca9739919d7361369899613c4da61357e792096815edd7225f9972612e97b95c8d72212d84c25c757235c884ce5ed572b136972990fcbf62ff83f9731cb822df9e096f4ccce92858176f497be60784b212d84ce5fa98165ca5aa302984a560dc0a6127581702997fb33384a55f8d7e260597b613497f9605c4c612d97d55f8d7ba60b84be5f9577b5f887fe5de57e35de97e2111858a1cd857a919978e056a46d5f8cb822df97e21e286266188bfe600d50a1f0959d5f8d7e26008bfe605977e54281b292d58170569c5e60d989d600e43e1ef95a55f8c58260097e292298115f8cbfa164859e16b97e27319815600cbfa60a980216d9aa273197e592dcbfa571646f2fe8bfe90ca46e14064ab07a83f55ded77a92a649b2ff876e1f6578f60d978d919cdb6917850560dd83616ba46560de49a60a578f5e3989e16a983592ccbf62ffa4af1cf83f992acbf68af8ef9927cb125a964432fd8bfe0ff577b9278b822df977a910878d929cb822df8ae62ba8bfe623c78a1c487dd5decb7e2d9977a15d988d928c4a600b8c5d913cb7e2d9988f3baa44d5dee49e2e08b7e2b98aea2ff86961a287921e287de1c4a432917988e60985b25de449b1268711927c446927a486618649f56995b22ff87a6542649b16c85a65dfa4325fd64971ef9565924c0a6923ccda129648b1668bfa627858e73197f5921cbfe1f664832ff87b21e8955591fc7b2542646391887dd91ec1ea077647705681e591ccbfa2ffa46f02781e58c9c7221f7443b31c8cb28c9843991accb233e64432ffa4421f7646717297e690c85d25da64631c983f9910e4421f6645f2fea43b34fa439916cbfa34f8cc236c64571c78715914c15a717644f2fd8ef9912c35e2ec838d911c3560fe64432e08b7e91061ff2c0a1fd910c6261e4643f2ff950990eccda36c643733690dd90ccbfa2ffa42990bcbfa2ff859216a98165e3a42b05680b20795bd3613981e13497bd6a8d82a60085be60d46c36a89bd21349b551afc6c22ae86bd909c6a62a086a1908c0be02c89b1907cca215d99733bc8da13eacc7e65c8faa35859730179971906dd06217807614564172379d05812c1a6276a04a0ea641321b89d2263640f37a8649902cdae22089ad901cbda24489fe35f884a25a640323a8c9201d88618ffca727239ee98fecb122748c098fdc24605580458fccb123054d5f3198d5d8fbca1a37663eb2a68ab63029dfa0e963e72eca3e37808c0d8f7d98a6a185726da5ad3162853969ac07632488ea21758d36a6990a12e9ae1630cbde2f8886562fd8c213484c613698bd630d8c213584be63458c369a98c163fccaa1a58e55635d8fe13584be63558ff6b484ba63f63db01b813d69fe3da69f9982157996d69fc56269f63db6709aae1569b318f5c01600c82ad8f4c01200a82ad8f3cb9e8f2c3b605581d18f1cf5242b549f05f82254ccccaa11a52d74b5818605e93313face223fa52d74b581825275a7f15c9a7d8f0e16a0e8599b15499998efcf6276d8389820ddb68204feb7d9827e41f8fea19d63bb34f853969ac4ca69a63b78879ef58ecc0320ad5edb2c29ed90e6cca211a438b0e28b4a0e663af3318e758eacb1630363a7096a3318e8cd16898639f2ea8c098e6ced62e7639707381ca011639337f9e398e3cb1a27a80d6))) (q (q (packedGroup 6 0x985dd1a0d566133278859983ce12771660b0bb87320d5660721d8a0e46362d32f0a2d15c1c6568b08e225c1660338f8e3231765ff7308e8197ecd4624a65f72739c7d97cdcae2e765ef18997f197ad08e83d5d7b2ca9d79281cb3621d8a0623c65e7111874d757c81675765e317787f1971ce16971620f28188762cda20e932631740487f1285ca168c565df3458dd939fc90a39f65072f0a505976c4468af65d72f08d5a1fa9daa4038b5e79157871e497861e34d9738e8d963ba4d7b38e8d7a3ba431b39a8b2640290123fb908e79286c680e86620c64c5b28388e130ecc3a3168e4d86acc2a86a65d36a49b921969a4d973cc363158e4d929cc463158e769295d431409d4214565cb31184a5971ce1258e61432c2a141970c9be37189b196fc7c259d65bb02781d1857c08285765b71a4a5b301e847196bc07a94f65ab11186b5969cc2e30c8ebd968c24a193659f3788e4e30a8e75966c49e12880ba33865972ca9d7a81d97d5964c4a602e870d963d8ce2be658b0598545961c87e754658334c854195fc0fe123850195ec41a108857995dd8ce1c36573111858995bc24a1e25ec72c29ec595acca211c65672b38ad21c365633798ebd957cc2e3128e4d956c09e04c64eb30b8c4a39246f7141a4ea14546f31bd86f22be65572b18b9d954cdea93c654f21f88fd952cb2e8e86547385a4fd944c52a9446543272a39d94fcca211d617f06ea17d94ec52a1e36537353858194cccaa11c652f1ef969994ac1e278665273268e49948ce6a4239e5680e86c6947cdfe946c6061aa64db11ea4d9945cbfa21d9d51771ccf62ed882277165131238045853e14e145650f2c58baa388a095942dc8278364f739b8c5a93d65073a7a2d125fcace25f65036168446853e14e04d64ff2c58c0e427908e792a0f993ec0a604e609727788228258c0993dc87680397ea63364f332a8e4d93bcd5a3b1606778f8b2e81964eb02984ad939e196393863e1e2630f30ba30d938c41a1a864df3888a71936cb260c78e8a0318cea14464d71478765934df9a793a3291c2c70a2a747af1eb87a6593519f467955592ec7ea76a900e2d79dea7b362938a48aba92e5f137c487ed933c01200581d1932cb362819ded931cc226f660ff83f898d7dfc7f27df86c5930c5fa1fd64bf18186b192ecbb67f264b739c888271a64b33089b61714cc226d257f71e982c65fd9c5275d64af2c98e895b1cc226eb562339a965d587d6223858e1258756235888e225b164a72058a562be5dc72c29dc5928c632921648b30b8c3e34664870b8825591bdb5e6dc8a6669140c321f80c1467c7a691b518f23f88f23a3cc922194e7f2928bb63c440f746791a201140f3464918e011400303c800203d4a9f39f8a9e3a35dc77718e8d472d1ca473804582bca0e82b64832f0882276e62932c982768a4628f2eda28d91bc79e5516467107a4a16f4c41e6f4443b13484393eac5723ea4fe73898fe57aacbc67aa625b0b3a259917cb267e55d9b2c99d99727cb6e7275e371ec9e35616c736616641f34ca41d878cb267f460ab2c9a0a9862cbb2862490f203890d1d7cca61d76127056853577dc71e77d50b71f4a1e110fcb0e849440b102843d018c06242d57d72ca97d58acc69e8ac5f4f2cb9f4d916c6061daa45714685817a7cbca7a7644f2c28f6d3e7cf9e0ea633726e89b6221a33560ac626115845260a5d532949d51262c9d221b898990fcb9e727c15e72764332bc8ad23458dc623f642f0bb812e408629f02a88ca22357435d086b53dbd0562d78f6d6b2c3762ff8eb22f88b9d69dc90a904520f6ed999e2509ba9482da764828e124835a773888e164a258e32ca8bce78c58bf2048c5630d8b322a29e320a88e4d0cac32a2be586328f9ac942ad8be61890aa69d84ce63861ff28c82b91dcc7722e75f4b6b4857d711cb3e20488163459c457abceb22e7526727f82b9497d26627289de497526749989d249642bb204881a0ae5d8f2ea89ca242a29e87f5acb20488160499a8b2cf88f1625c8122068be27ab586f66199aa155997d618d8be63e9a8a12e9ac9616c44614558474a09262208929560ac70612384927519cae1e257f311186a55fac1ba24889b15f9ca0a76357d72f38a895f3c17a05f95191d7ca82218475b1d78b5e1d64ed300482a93b1cec62d18ed15e8c6b632697431a88dea392571f60997426034b6790b971d1fec58e10095ee6278bf62ff8b6692b8b661fe97f25f55723313853d1fec6865c887f92b9c95e74147fb2e08b7e2b98aea1e4a4861fe57231a7858e5c890ba91357232b98b7e1a1869e37e8b66115841a2e08bfe1e2a44e34c972200e8c5e92984921f7572316383211fec70e1fe4b672b1858e7398b665c886922a2869610096ca5e89896299986d5c8c58e5c8846e01e80725f557c70048016079577f1ef951d5dac6861e2576310984221e457537428ef95c9c0a604c571f5c797255d0c54e5f15737621982615a97c55c8cca232aa44d) (packedGroup 6 0x2984e604f5a836a09a9a1319a6d8f7e82e8f78566670682f15c856a662596f6ab996e8f761c3338a1c1a0acd4214e68272ea89e630461872fb8baa861682309182a99d8c9ea9d866e71e8a3e5854c63a1b680461128509264c9da85490969b98991a07c76e717681b15da53da05c27e658681334c9d71a03c27278767a3855a78777ea67d881e2061aa65932ec8c0d962c7063108e6e964644b0da87a60ea63ff0eb83aa2a8a449854d05a078a151264cc123058b42264519f20087491ebc7ae4675c9f2e59c9d8a3c37a9e861672c0a785756ce6e8594b072c1a28d755cd4696246ef1bb876e7559d5a151582b106982900fcbbe8ff401f00f801d79acb1e79a60fb2c9a0f9225c2ce22548af2c788ad40ec9c640e676b2458d49942cbae942a659396c68a37a8e5999cc9123ac976236189fe99ca76a3ba8ca69d76687056a685264caa226466e72d28c11264c1a69b98991a02cd8e25e680709690e9a00c9ea8fc67ff363a7fb2888975445cb5e445900d9fdccaa39667f3160a56a15e596f15b996d9fbc07a11d67eb8aca5ae3ba67e72009a819a8e2ae9a884759f8c81a20489799f7d95608199f59f2c1b29f267db428898d934cb1a93466733ae8daa99c606f41681e206983ae0ea8ab681b67d70b183ad99ccbfa24489fe99c8e5d9f4c1a217b85d5937cb16937677b1cfa7799f3ccd239d67bb342a7b99f2c7b20eb67c72b487199f0c4461a867bf1ec9f35826e09a87967bb33f8c5d9edc91a05a67b33638976245a58a160620b295a2099ebcd8e25d67ab0cd8511881e2061a867a7041a6097ddcd867dd67a318ea485938c4269385c9b0429c999e7c91226d679b3678ee9937cba6937679725c89762a0a1459e4c2c68dc678f3a78bae996a78b7208ecd9e1cba629a67832978a5a194677f24489fe25d677b04b9c999ddcd1623b6213244a21197cca522fe891227fa40a97c5ee72fe9ee586cc9da069905a0788b5e2d5a1b19dcc84e2a263a78e996e19dbde1a593676b2fe891227fa40a7188d7e35a9e717b7c25a7b76767245853d854c1a68548ab626561d733aa1d5879c36a879676303582219d7cbfa9029e7194ae52a42563fb2768baa3029096078905a8fe60a7829897197ce40697c5e733179cae79c644b2d28c098fec90a069a1b1879c1a2879619f22090cd84cccfe23d5ea32f89ea16c0c9d284ca3f964fca9e72e88b512ed93e6af84ba6c04e872eca19e9124a733a18a719d6c91a85e67572208af99d4ceee5b35c977259c399d3d0a2302674b207825a29b5fcf0b19fcd35cc7be5924d131ef9fa1289cbe2289812a78e883638b88f63418d72344674778f8a962cb9d059d0cba609d8e2293f673f32788659cec24a9cdc07a0ad67330459d451d7c07e1d767272f8a7259cbc5121408d0e11d672b0969e2981dca8a81d9e3d866e19a406669f2f88d9e9a767273619c659c8ddae59d671f40387f5928c28e9285eb77ad9e3d9c6d00e76d9f799c5d10a1fa67133909d799c3cdfe75e670b38ba1659c1d48209d94f19c0c42610887817bbce427bb66ff1ec9e1d9bccdd2719662f0b1a62d85dce6a9bca1759bece9e2ee91159bdcd8e16266f343b8fee7d0c2da1f09f419bbcc9e3269e319bace168064ff70b687c23fd9c359b9d0623e883a19b8d0a67889f99781cbca78166df8cc869a78e66bf9af8f11781cd5a9ab9ed63b34a032809e059b6cdfe2a466d7887a2656c2d10278ba67d61bcd4e61b856215b9b099b4c84e25b5c570b19c560e866cf384a0159b2ca2620d896d760c0b676066c738da0d9796cbae79666c321f81e59afc90625d64d32eba4d19aecb3e28988fd891cb0a89164832c7a48185dcb1e85d66b71fb9fc20e564a30dea4a185ee17a25b66b37f087e99abcbc606183959aacbba3849e0d9a9ca3225c664399087e973cc19273c8d613f5cfd63d5c23e3d566a32128a9537ece3637e669f2448a0225d669b31c84419a5c52a1e44f573d58fd99a4c5fa1fb668f7db87f59a2c17a0e55f230d79f219a1c0b207466831c884a5021c846746a3820215fb32719fb1843c90a843894999fcb16996667b0969ec72ee9ec599dccf62a766732b58b9d99bc9522e7666b2ee9e0d7c4ce9e7c48ec9999c84a638613384c909d998cb4a303665f3948b922dca1962128c9a25a665b2eb8c0d8a1cb168a166573888a9d994c7b292e5f5f7d79105993c27642064bb38587ea404908e83da4ba2d29da983dcaa283d66439909da9762ca8a7629e3d992c7b20ea66477b5839586dc1a6242a1b60e56643404a5eb2a8a5e998fc7b27d5663b7f087f598dc35e78d6633165876598bc35e1ec83a544acb0a38891297c9c35e7c9662b09b9419989c2c609b835e2f1a623789a371987d48209c93d5986c7e23be512b0d7912981cc9ca81c510f2c5910d8b0c8228b065ab1cfa5a98b0cb0a2ed8a695c1c12e8e8563f5c1a2c258f603739ca0358c4d70a79d9641734cb3e04b873e111a1625d086b6734a311)) (q (packedGroup 6 0x5b9c7e27a7940a73b96ee53790bea4e93624279e4a4269db6425905a2ec8b264469fe689e9e2a0e4a2962ad88aa5a28b5a5999efe06781c626396e598ee63a0e2626b0c396f289a8eee5bb626b7a7940a78094dd7c8c2729c4431b0b383197a7d4de0f3936273b96ee78dd0be42b901e7ae5cef0c38eee5bc430f537830e78d94090c3cbca0c3962e73b826e76d9dea7de9ecd0c3c30e5bb9f2259982ce7a796ea2ca8bce89aa19b4049e950c3cec21f8a5460c3962e5a29f2286696657c8cec21f89f225bb96d642f830e570909a5a29db67ff96ea1ab88557c8df2255c83de4d8a7927c895720bf8bca76d9c9277a9ec25baa8465a283761f48626a4f95c21c8a93676f870e40495f2398908e05e9c42a0f8389a4fc5fe03487f6404908e792a45e0c4a83e83d5e373b087e278d95720f5a0065bb67933e4900e42690be5bba79250283d60fa95724d8835e86b67937c8a93655c5cef3d890f23859cee83d940a09ba37176fc44618987221e286a63a49dbd0c3d6ba537830a0c39e0173bce1673b430f5ae830e906c7aa599430f50296ba53796f25b595c21ec95723009efe101822a07196e65ae87b255c9efe0678f6a42b901e4269db6425905a2ec87f616ba41a2ad899a2d690e20e4962e0c38722640641b3da909e7928b1a0c79e9288c96ea1ab962d5fadce62a456d75ae9f4653746af30096d6a4f86ad5b5d0be4279e4a4269db62eca006439825a9e49e2a55c90b65a246af5ae90be4279e4a2c58c025b5a37209686ae3908ef91abc7222a59d061ab86269b996895b5d0be4269db62ec8c020b1830e55c9e2a5a2927b42d8ef9215d4de42fa93a4d8909e792903e4238bb22c5928249ea0aa0c783125998ab62aea0f6096826e92b8dfe58b8ceaa509e3e2a58aca2cb881e74196d66c09fda22c96e657089c25fa87221aba41a95f862a2156943300a93f2f78ef9a4ecc020c281ea10169371fd83de17b936173bdcee0f59e3655c5cef49d927e5bb9e362c590be3fc9572426909e42b8e9a3a583ce77a908e40793623b18a9e3a0a4c23198e6673b5ed77b590a5a4cc5ee97f692f0a89d7978dcec27c8940a0d7a61a0fa9e364d85f230b19f2253767135ba825a09ba71258b692b0b3a2698e1c0828e1692703589d6086674f0bc8af9265c86e275899569dc9ca9d39a75836ceaa83668ff178a8fda48c27229b691f17787f5a46ce1282362d39ab8b5e8b465472f2826e95160cb1dea0c9a45c26ea45838a3df9db6792900e0c482121fd6917083820a1fd9f6e0c468fb43c91024419db6765901e09b838aa3e8311021c2a6021438f2ef82720e3691327590c5a43cbc605fa5f582de0b60968311a42cbde2e750772c78e1241d6907046835599adf6242f421f0878c112d8ce9e2928e122d8912299a61b70d7817e273a1b5a40e1e6768a26585ae1e6279a169a3fc17a08961af1eca1ada3ec2061fd6317792a3153d3cf4e4065e5f797a8b9a3dc36a79668f32e58b769b261232f88d9e84868ef32a87821a29d1196cccaa96c5a73109841e1c144bba3b9a7213284b9a3bc42a13584b9a3ac05601468e72f6883625a68e31e8a5e17f9dfe63035f9360a9f91780de023da68df0969d79a36c426108879572edcba22e503705781d9039d0363cc80e5a35c2ea73f628b8a29365233c8ce02a888d8a2ce128a268d305f80d627898b59d3cbaa9d368cf0068651693da4e7d49bbd197da921979b91a32c046751a539a31cdaa86368c30d483322be46e71b9a599a2fc52a01168bb3a7a4d5713ce9e71368b7816825a1818dfe1ab644b98ca449828e0a231768b302f84a5866cbae2c6a19a79f68af35f8c5d6c0cb1221b9b01a2add1a81d68a72f39d1a965639f272a39e8619095a28ccce437493732488611bac93622888291b9c6e61ba689f3638971a24c35e3fd5ba323aa8916acc02600581396a3c5765ef5a4b1999a366ac86626a346671999a4a1979a65199c6661969ba10a1c23e0a1689b3778619a25c1b20b683ada24cc923465e9b2c89e99a23cb3e757804604288f160cd8322e7610f1c78626794870e33790dd83fcbc675e98e2096881e843838903bc1b21ec83aa8faa0fd025c09603b688b1a39c29393cc8e393688700a803207667f3005815a9fc5fd72c59fd5a20ddb64268c112d9cb66966687f74b847232588f98f0c35e2c58bb28f0687b2c5a091a1de826087e3c6087687376f9d790a0c2860a08bbe29a686f72190a5a1ac072a19cc9611c68632978a520ad60832f0817e820a26596cc69e96c685f0d28131a16c15a15168577c09d7941fdf6609f907e3e28389a14c09e04da3df00581d965be3de65b684f27899157c7cb327c740872cb808514cc7c660a86261e087061a886a6124848e7c08e4638d8532317582b1f19829a12cd4215068472f29db677a90a6a0f9e0da10cf7644490a6816a83f096a70d8d4cb322f6a3527905c8370e9c82816683b34c8d2a1e3683726b89b622181d1a0cc69694c682f) (packedGroup 6 0x2f98ba24a1881a2959aca3b08b16201912e4a5928246c890a272a542425909a427905a4129c924239e4a7d9921642d922a39aa01a8528e8a38191862cf9846498894a2519fb20618d5d2f9cb163008bfe4a19eae4a59282950909a4279c927928be646c9f6648590b6929922a0b9a14a4615f2b4a592b646ca2264615eaf2068a566b2a0057a0d0ae72ad01e7a55c4780e9caa8a55167189871e881513b459913961fcbf62068a562f59ead61bc35e0ea57f70319b0149ac35e438525b2c49fb2416a989192c78a4718649481de8242651ff0b1835e88051e71ea9e01473c03a00b91c70769efd470cbb27ca51370968dfe7b54b635fd92aa44d8b624a191b24708ef247391762ec83662c588129b3a01699f917237f909a76d91c60e4916e096a359473cf6a4268bb247f91e627291cd47fc8122068a329a9896e3538bda77a9db60d9839209ca2da4a251e72ec909a76d9ef677a87562048c4e00e92724818e9e805a6ce4298dfe3b3926a0968a923538b2e4968f66479880295c854261b91fd473cbb24269db60d983964258366473a97e86151cf204986661c8942374987d471ddea76d8bb20d98e9e899a39e3b3894261951c345791b244d97f62d8928647091862ec8b162768c0a4269c92204881aa6391c63bc92b67b0a082480a80a49a51c72ec8b16302909a76d83664718be24a0929605f838d471cbb2a638b16302909a7248756313803a4ad8be67b09202151a339470cbb22c589da302909a76d88123bc92b6805a0824298dfe0968a962f69281453cef246a51372d883e65fd92aa44d8b624a1915e71191c245387be462514f2768b162ec8c0a42581e28798ef245351c32768b164708bb2302909681b91dd470e9822c5a04a462514f46f91ce85ca6ce47051375fd928644d836a4538b168fe915d453d1a67a7914d44dd1c67119135471d7f699a9c46471666b4a18b16950909a76da9a246c5c470f48b615fdcef62d84bb74a58e124ad4b632ed92564a18b625fd91b2618cb169b957f72048022205802e4aa8b369dd8a36a668a3e20488162cd88f246180c65fda9b12d8d1b20d99c46618a66a2fb92aa3bba992a1a92b60d88b624a5666b46c915e47e85fe99a69ab11185097b5ded681668374d990be42b901ea5451e3069915d2edd2564a191e2498a83646c4b632ed890a2d86837a6aa9ae31587563138eee3af8bf64a08bd20f7a835a6be9aaa6b9f1aa6cc3de47769af3bb8bc624283662fb9186a1a92962d892b5a6ae9924a0a9924578bc60d988127aa8f82414a90e61197d6096a9a64618eeea1a69a7035a011a64c812206a991478e9a649851674789165a69d2564aa91b22c4a6e5466c30e466689f28ca89d85ccbda62f486f271890a21ba171a68c3667aa699f2cc8bde2a2699b04c88f1a65d7d68ac98e1a64cbd228a896d9ddc8122058b3628da775478c0d603491e1a63c3662ec9e6e7e2c17a7e260972c0a095a62d09695069871979bbda60c36a0d99189a5fce9e4ad5f6f2c99e7e7dba2959bec35e7899f99882ceb288262478918e129be90f1a5ecb322a2620b2ff8376882691b2c5825aa4669472c5a919a1acbce62f59ab2cca94565fc4fea1a596b2e28b7e2be455f65a997e15799a9a5dc7a25a65e1f2c99e1da5ccbde78c5363061817a4d859ff16b85d267f5d4f3609d4da5bcc9a317406731a88a60194e5b32a8e598f7c3c696e63ab13da8317eec0128f75e4f0b3a372793a3a97e1dfba7e1696b01c813d890c5028908515a59e4a201169633bc95eda57c2ce0358b228c5831d836c8fe23d883e7574e3338ca0d9a56ceee58069571d4a4361c5489b0b38e6a878889a82a695317b9ff9a53ce6ea52c63e1c3688ba22a825721c17ea099c860e269470a88a91a50cb160b681a2824680f3bd95ed5f3c7b2a0352eb5f392e9870e3828ab5d3374ca1c1768c35e8629da20e962fb297a2f9a22dc867aa502b40a87956b7cdeaa225a976d29ade12d9a9587bcbfe1f283762e7a1ee1e3610701ba105788c2ce7ff9e227a4693f6b884d26b068971f0a895a4ec6de613680f0d78b0ea0369372c6a25997ccb1a7e5c2ce7e55f432f6a5f13fedf423fe9e19a0dc03a01083828826793282a18d415c35e41567133108d19906c9e6301626b09da4dd7c8c0d28045f0f4cca3861195e9f2f1a1b5787c35e0b19f0d73bc35e78756e7a0d81dd1bac9b236c40e7023805631e88a21ba81fe039482f2cc9e31019c06620b448b0248cb613284895b5cbda8e1461f08f861d534c6ba0c2874d4d4c0768724f0324e820a4d4485753481824d946af3128da10a2c23e37786620a24363537830f0c3940a1ab836255c83ea98d93611abc36255ca63e5bb430f0d895720d78b269bf83620c2830e5bc87e27c883f90d8c7e249d927e7a7940a2c994de73b96ee5b58bb242f909aa4e9db61ab911a7f9838a0e496e60b082ca01283623c046af1f89e9e5029cee5bb96d6570a26a537826e09c962e5ba88561aba419)))) (q (q (q (packedGroup 6 0x1e2a4527a18d3e1088a5a2958cda317845e8ee608f2968a563308c96317608316897757a1d77616897ed5ebd7ae25097a53cfde863718f3d629c50644b9585320e69a1108c82629606f017805a5e4604b2948ad62b0a0493cfcf3e5e7604b9cfa61201d88fd3cfde86154814e016a04a61d98820838d2224f81923cf8dc23c5987a3198d61812cdba7a15fb32968a568775f9b1399aa17cac3c60fe5edf3088ef95f4c4c65f45eaf0f187dd73ccd2273c5e871669889797c07213da85d77ee15e9fe9d0176eca2223f5d6308aa559756c4faa194cfb2948a5e9cd4c732249d0112fcc7212f8cf9349ccc234947772968a521dd4cfb32d8cf9349ca5a2958c8a3495d2302381fa03a5c9f3b7a525722cac29555c732f689756e5db6a66285626c357db159856e5f65b8f741a5b278c5b071859b9512ec4ba6455ae311786a56b3c3625ae5a9700b803a0745a8377ea1e569be63654c4f032288f0168ccbfa2b589a22e759e705681d165ed08e7929fd91ddcc8e39547731dd8771656c04a08280e9655ce6e758590b384a2c163ac9e682051ef2f891ed478cbba4784be72c08be5636cb268a558bf056a3dd61fcbaa9064b0f2c3a9214a5cb2aa29528b2eaa09501acc8601a461f198861d4a1c0c6a3a5283247a8c549cc072a0b4e4f3788e4d464ceb646452672e19c9d498c0728ea525f059a5f9491c5ee17895ed48fd0de30f9d71487c2ce948521b69c9d21482ca5a93d400f202800d480cbde9e551ef499a67129ccb0a29c51e32c29db9473cbda9a851c72c99e85468cb1a7e6519704a9c71464ce6e9c24d7b2f6a6c920ccbde35e406b01a883145dc5060d2850945cc7be797516b279a875458c17e454cbc276d9dea7aa838a2d7825aa1c514f0d7a689452ceb6756514713ea83144fc07a1a4846544ecbda9dc513344c98da6b084da6b8513344c84c2131990944cd8ea1329b4d44bd13244b9a8144ce93e69b512f12d84be6d34c473119b0616c99e5311c5a61689a31302c56e30285a61689959302d97a16c9945301dace6e385ce67e4abf224888d291cd8e28ca89e376a40208e40f378ba80103bd28603c91b229180ee42f909607892560d781d706ca64903bc0f203b91b2291835e075830e2af924645d8c065f39289301d1762c988125f5825a9bf4abf03b81d67ca80f246c8bca29181d60c3835e20497d6638825a37f83923df908e792a0fa461430f0e783f9075d2aa4a180f203b91b2291839e315803a30d802ea1a8e4a0fa81d60c3924648f914638481a63089a2e273a99248e430f0fa915e2af8bca86da9920c34abfa6481a649c89ce05f8c226554a4746c80ee3bd8a4630192b64aaa5ce48590be4269db62049c967be9f7a2af9295301cef603c91b24a18c060b68c0a4aa91e2a1e4c0b0f98a45301d12e03b8a4648a8bb71ce8c4e315803a3118c361f19e52895862662f8782392a4662d8c6265fc853d2afcb327224a474a180f246c8ef646188064aa467f0b6867d03bc0ee2918eee03b80f24a18abe3bca1fe490923a2c5890a272a542425905a06ca15a8f04abf03c835e3bb80ee4a18ef2625924248e91462c5a3f9291cef246540ef3bb80f24a192aa2c591b20d7a59242581e203b836287fa1ae45740ef2ec835e24289ca03b48070b1867f06ca87903ccb6248c80f2477803a00b867e2919efd19fd1de19f88060af837661f91862049f2a48a97d66388e6a7b74a470f781d9201d1de2ffa4a62ca867e0dd987e7ca467f47783d603cd2aa47788060f48b6203c923103dce6a0b38abd03cc03a00b83da03c81da7bf80f603c83da4a0919246840f30f6803a00b91c625183da1f2837603c881200e802e076a0c62b498462ed867e78c8dfe7ab918519fc02200b813630088120108bda7b2925e29199163019d6a19f8a91301c02e31184ae00881366a5a24244e4bb72e88b727b2976a1a28a912e8de321a78a89192c6861a28a950aec2aa2a540f30f680f103dcef22ed40f345a912e1f28376315804200e802e03c80f64828eb219240f72518b2e61140f344c916a37f912e2c592862048022010803a00b91ce03d8b2e78e8a9278c825a2e882ba302909e4239e4a3019c4648680f1301cb168a5913d0aec9da272914903dd16a4a180f627089da272936645282ba384915103dd16a008804200e802e30180f6384914d301d12e473913245a8f6a4279e4a3019366852913d301cf6a4279e4a4238bb24738ef2458921e301a1e282a91ee33a80c6200985a480916f05e999d458ce12852922144cd16a44c916245c8e12498516337f88122cb9e3a2a4916245b825a721516b44b92867ec91622ec91697ecc3da4739eaf46c9db248a521b7219219611c81200880420aaa5ce2a451932c58be670e909e473908e80e9191468d21e76c91a14a0d1622ec928645ac3da44c89da473916a39aa285498cef245d512f2d892312f9c27282348074778b6248c8c022018efa251cbde8824807201a20a80148073008efa) (packedGroup 6 0x6d3cade2b6870d6c2c4ea7985ae701c84656a6c8021455a8f08481fa9f75a7b30aa0bd694e67e5dd9099628c6964cc588b096a51d61ecce26a858770729c7961aceb2617cbe29e658572c5a0195ffcc3211c57ef565950a4ef9e1e57457df2f79c655f6c2ea72657d36d384ce6a657cb1e79e7a10e87e95ecc0925ebccb681757ab2cfa0315e9cd8ea278a329bd85827409d5671c50432f2a6213e1c17e3e1904283a9ea95e8c5ee1ea9f7d487de4a487825a636579b74c87115e5dfde9a257931cf86a935cc53e87c853a0df8b9d1ebc7ae35c87b61f0954935ccd7254d4573157856215c9a795e2c73ea41577f0da87a69c557772f2a07d5dbd8e27859d795d9e68e0c7575f05681d95d6c3c6079573f1ec95695cccbe225d572f2f69ee55c6cbda80a55bf2eca8820e255b73919e3d534c7b61ef95214fdc3662f2a64681651f32caa34947ac01284050db09b9f211c2c70a81650d71248715430ddde47050b309f826e4fd5087005a0c140cc2ee40bdd321c6502733887193cfcf3ea614fb306aa4113eac87aa304f5b2c58e166c2a0193d5da8299f4f3f0ce9a4909dc27652d4f1709d8e22694460b1828719377cc923239e31357cbb28ed4cbf006813932ccb1a1e7a3e5320db0e16fc5be6db4c7f08f805a3d5a8992e3ce167b391224479d96423a0f9295cb2a76248db2cc9d89216c0b28cf482b2f28e922dc9db677a83927fd8ec91bbdac61739b6d1b5c57a8ae9601182c7321b944a340387ed10ecffe402428b6b99b5a12d84c61309aa66f7990e01c9d59013c04e0a2443727ea029038c60a6e4408f5df95e9022c7260d540670f182320ff406301880663cf980a1088a5a2958ad62b6808a34c808e10d843a1bb80e2339a96e1ad443b2968a5272786b110dd85e01985ae622440f1ad8ede5e841930838fa5038ca5a297876e1b58651023cdca022c08a018808e0648066162840e620843a10d893e25080e110ed5862948c9210d892e345885910dcfaa3479889103d882022808e018858a195a06e06484363ec8f160198f3e6028b8e1958c7e294988a61e977634784a210e8faa61a889224b885a30b9d710a1c34a050419301897c1023c5660188f3e60297da15280665f7a812023406306480663cf980a2b58ada0188286152840e31e4287018808a3cf980a56185766208f3e602808a018958615d8b6a06480661958b8a610867a1a58eea5e79892622983a61e8dde08f84163478c760168a5232c882a38491ea4308f5a3f78286a268802534482b47c8d5d018c82a114808a0198f3e60284222958a5e236815a011809e2e18a522da9dfa01848db01988da1388c825ff85a25e24c8316985b25d94c7b15b9881236d85616c976d20ac1920198f3e6028ad62b68d2633984e2610440f3288d2611b909233941932da840e2e188da25e808a0198a5206484fe5ef854a620979e622986a31e84a2016894243595be40b8a6620a9892224980633385a65fb419310388da022806601840e337598a1018d8825cb979e622986a15b82060128c7a25084a243590da40b8f2a3ce8062064819a0028272038440f0228f3e60284222e18a5a2958b6a34c8d2615d9a8e340a7ba3739ce625b972e61a9876228893a56d408b0198f3e6028ad62b6808a10390261038c8237290b1103cc8212d97c232084c610380665e79842620988a61e867a1a58d1e32f88da60e989261a8dde31d8a66202908640c8061409cd263728ce5320c08a5fb44a33478942358408f16c975d022c08a0238cce5f084d261e408f02284b20198f3e6029aa21288c8202386de1bb86a1320cc8216b97dd320c4ce16b973d023d7ca1339731022cc827e6972e5c68f3e6028c82349808a12c84da0169882624984261e867aa2888da60e977661a841608f814a023880a2998efe40980615c6c69661048db2e18a522daa15e74088da25d4d271088a5a2958d323288c5d320ccce32084da61e4c835cb8f3e60280722958a5e10880a6011815a5dd80662e3c5b2622408b0198f3e60284221958a5629797b20228c8233397aa136971a01c80a6011815a2e34c831958f3e602808a01997b212c9f9a5c684da5eaa8a22e3c5b25d6408b12c84222968a56294a06e5e4856613484ce5ea971aa288cce900975a5e9814a07c8c861108fae3ce81925eb8d327e740673cf980a02280665e68d265d684222968a5616897963368b8e7538589019cf3e602808a320806542cc4b65f44d270228f3e6028c8382e8c7336e8589019e08231c808a81b8f3e602854a34f84221958a5a29598425f097ee1628cda3498c5e7ec987a3208c9e1ac98923eb986a1b6903201984a213b972d31ccf3e602a08261097ee2e3ccda73790b2009a681022cf3e6028d3e108a08e610867a1a58b8e7a1983a624979e61e97ee131a082016842234fa08e61e8a562948a5e056a0ba914845a1d58046187808a0278fda5cb90323cb820601980ea31c98697a1c4e2a4e4b8f610867a3cf980a2e38b8a)) (q (packedGroup 6 0x49a96063928a025839709392d41a5c38cb25ba970a3da909a5058a0249a83da4d995fa59c987e3da909e792908e878a0aa33a80c661695c9280ce8649a8e4a2808e8649a9412392c2fe7bf87ca88a86261c7a10e9c09df25fc8e6e3928c36830526b506926a5c28f6a42581e255da01e59c526b5c28f6a4269db649a95763a187c61899e061c79ef25c28f6a42581e22c682c6824819e97091fe5be5e072e48b961e2541777a9db68b44e873a18ef25c353e70d9a6ad3a1d4f25c28ec23a194164f94e875a5970a32c96ea8a998ea4d99e060f68e85781d41a1c78e9e0d98bc23da9e06425909a3ff9e8257e456b6ed856a6a44cb33bd892e32c970958fccea3a256372f28ecd53ac7fe6d6541353a94120ac8e5258f963609b9a655dfc51a94d4cb311094f110ec43a93544431109ea232c977e0f3a8357a8dea25b2577f1109ea25df61032dc8b9225b577f2ec977e5b260eb403a9515dfd77e55d5ea31108cb27a893662ec90be425909a3ff9db679b95fa3bc966e5c38ff2971873a7a05a836a090bd7a8c3e632c5b030359b017a0ddea76d8e9e4298eca62283663de876979bc3669a24e873a19671799d0be5a4c7be31fd0964268ffe76d9dea31f566f3a7970d32cccb211096ea5a4966d677cc763a78366a2e9c4e1d9a89a149a25d59bcc028a9966e8f996c95a4d41a3da909a76d90963ff81e2505871e0d9a1ce55d8ef25c38e9e80590a68998dfe096969257e817a5815693363a0bd59bc7a25b24f7b146966d32cc4423de8cb259c5657a2e843aa384cb35068cb25b24f7b1108bb23008f7a4d9a2a630390964278fee4239e4a59c941a0b3a5f21ed8e6a57286ce200a4d9505d63a35794193ded672300a2a60f68e872ec8c0e42581e28559575280d416506444353c969628084423a18f79442cd6aa2b4f7b5b295760f39e364d94e871108a025ba835e2ec96ca1ec90be4429f3642595ca078a1ae61b9366067812288e4c63a279d2e9bd49bf2d78f79184c9be03b444328084420f49575110d6561cb87c669c82ee1ae9692195862677da4a27949b4e1e0870e7318ce239b83e64d98ef24598bb6096829a4a4928e2c581a23a1a87a05d817a05b82d20b595fa3c2852a14b8fae3f68046317861202c8c62117844267756933bc83e65a493656c7c17a08756935c390be97181a2427a5eaa1e566f77aa5363b356570f495767a39671578c1a2a1e53d3288a5dd280d4f25a58a023008efa280941a4f48c025ba95e27bf90b6101819e0719655566cf6a4269db62ec959a58e8b5a79956577a889065b2959b3da90ae4079096416963a5be9f5688c87f62ad9599578ca025068f6a42581e25b2a62e55d559b16b8999280ca025a5548f426a591280cef250693d25ba87c628082fe7bf83da5058626895871e88a9df21e0870614ba10e39b815a02c8b620768e4a3298c9a718541758ea5465c34a034f4941a5ba8f6a42581e25059576827871e1f186267bc819e47f81a25be8a024d954175068ef23da909a76d926b5c3957649a96394f4de6e4f4941a50596ea59b948e3da90ae40796561fd85de17995e24f6959959bd66e53b94b62c69e82996566f47996c9505d67253c941a5058f6a427908e2c6966e2008e6a5a4566f3da909e79295ca97c96070f69365505d41a3da9096078a01e55d53db111a6f54f4de6e4f4947653b8f5a52353d34f49e6e6c7966e95196054f4de6e4f494163d693d979bd6ea53c941a59c96962f88d868df9c656c7cf6a4279e4aa4d96395a4ddb28788dfe875560f0ac941a59c94f258e9b1ea4d8f627929db6427838a79b820e69154a705e83894f9d69252993e6951960d830e22a1f186266d39cc677d9e520dd82fe7bf878a33890de72b9f92326a57182fe45a1aa60971e88c7d823de8242f5fab3a797c95eac1265ea4c7f0d99c4e2f2a05a429a2667ea8c7d6e3e07e6e360831bf870274c607f7418ba181be38284e5b8f8e09b8e94ca74568ccbd27b9503702d8ad62e79a3240d603f8ae857a5615fe736ba19d752d12e44c807295a50b3286823909dd0b209d937d6c6c9de8fc5a9f6139d4a43345732c69fe5157c5726c6855e1569a9d80ccb320d0a8a97fdcde239d5fb330ca7117e7c09232da3016cdcaca2b38ce567adb3616c99e97dfceb21e4434720683457c8c81620689ae03b5e876d0999e15b9bb574ec63274e5e7b205881a03b8a1a6e55dfb3aca8296e5c9ae6dce0ba87c89b16cee27211b454f6a49b161539b410d1c8160d180ed609e52e55f4e7f2fb8e7d603db7267285526ce574f609980e154974d155db961559dfa15499c177edb32155c56e1559981765ca52a425d8b1ed96750d1ca1a26c432b0d1a8620ca583300a80120ad578f738a12614da3ba5e3816260c5d5b2cc9cdf2f78ab2870a971727cbde2a55a431549a416c7c27e98a5b130bb83562b3870d68eda3a6c786626c45c9b8709e3171ee2a23465c73338a2a244b5bdf005a3b1606c56e606454380f8541) (packedGroup 6 0x409d02a39c902592fc25a2ca8a2a2f3801e6118bf62948dfe86aa55e2a0a65e5dda89e4038d72743879a1fa5d0f9a9878218f91094cdcb2a28a8bce00798462fd8a525f59d7a295913a212a1aa9578e6e4ca98ce8ea9c6a74380b608e532b0df891a79c502f2f38b2a2fd8a5275e8a5644e8e6e37a98ce40b53174179785038d32a4c580e24cd408b0bb808972ae01a72a9105128e8421e984a24fd81e207c986d906c3663a7a41aa104f4f3d384a192bd2fe76b932d919e05a555645b9949319912cbce2caa449454c17e17b87f6454900d912e92a4049e7d906c1e23ff84a21e9a4498fee8464039ebd8fcd08e89ea83e2a7619b2f38b2aa4aa1998f9e33278e90430968dfe5dd4b8f3858b8e09b8b5e5dd904243ca0f58f7ce4621098e18f0ce4699963b718ca0698ecc2a644e5033294a3322368dea40c63ab294a33244e888e963615b856900d7efdfbea49628f0a4a28d8e7cdfea378391128c7a6a1184a18dfda322219d4528bca2e2f38a522449a32285a6d2751637b1899df1856cbca76d9dea856a8718d6cd868ceca228c5e20aa395cfb28c9cf9352cdaa14b8d498c2cbfa39ca755359ce72359620b246a33220d8a220a4a88d5e1c90a882460f1898e3e2868e32126a17e5e1a3367f98b7636a860d8c0de763be443b0d9843a9784613205881a184460b0bb860a1c362f735d9eed5f2c26e5f262ef7c6969d40adcae40a8c5d8b6d3ae09b95318b4e2d24d95d6f37f9d6d8b4e88a110628703b8a1a7c8625f28ca7ad882c9c643162030a79139768c7828bb878d523e18a7689db62a8948d7ead33a4cb9faa4c650db5a794225bc95d259183662f190d983ae84683a60ffa218d91770c17e83f503b76d9dea7709ea92c8d6f25b897022f1817e0358b2240e61ff207a5f5877c0c68e857cb1e797ca9c687e9721e826721a88a877909a0968b5e2079dea9b68ec9877c17ea09a88a4268b5a4129c31828cd5e5915f131e89f117addcae8284c132728c128bd482b2948b5a241882a2e750a32dd835a7ad4c134288c1186dc08223d619f26c80ed71bcab271b51378cc913678e61872f69e3a8d29d2a364616b03b8bfe10782f274c615b09683897f0cbd259b5673a5696727f0a6912d8c7222d861571c8a5ed5decb762e69779397ce5e1a95ae31899e121c1a5666d3852e338a465126c52e14a8c5e0118e721264e3f38f9ae184ece7243757072cf9705839c25a7f8457f14b857d830c29a11686a17ebc9de7eb4b072c196dd7f8c1229825fdf1ea87a2593535b06193597edcb6a2e18979400d0029c75f8f1ea932d7dbc57e1db96f97c5c5ee177930d7a8d67611f95cd7a0c9e2036949d3e1cf867ed5e477f79e29782c0c68985dbf9669ac1677c7b21ea95455ebe636555578b25c897620ea0e55bec4465fc8e5f7e386a127ec9fa39756db2be8ce2a2c56978c5a14959cd4a6a56500309f900158eca2e25c55fb0c098ce751a695572c492141500338997750e1ddb640083851bdcc2a34386f5422c29a5e24f234228f21566cbd210d506f2ef9e9241b8b0d170d9f21709b0d1bbc6ee67c438777a8385506cce243750e3096a609429c27e8c24fdf7f8a2953d3c1e23ffa63261b460f38ca6023599c650e1dc4ea2d90a5085d41a61f82167c99575085d41a0e1987e183821628084063d3970a59c9efe42d819e07195993d3d1e65c24aaf111a4bd0e1d87e18382162808ef9085ceee1d583de4d985ee12182165ba970e1fd900e77a9db605f8bc617b8376505838a59c95fa09b87d27bf963a0679dbe3d395c9085c7560f7936612185ee0dd8bd228a83861e6970e59c8bca1fd9efe403819e76d9dea08543870f793665c385ee1fc900e77a9db628a8bd21d584860dd8bca59c87d27bf819e085c3863b38216353a02a5be43872d78e924389e0a58e42174058f4a3de96da2fb8bca4039dea28a8bd22c98b8e3b3963a353862608580c603495ca1c89ef286942174058f4a4049e4a403831e0c482162ab83869af448717b8b261ea82ce39aa95e1fc97a297f900a4048fee4239e4a1b3a4ae8a59f961218c6a3f7861d59bca2a9eb460f183987d3dec0d62758221183d41a5eb860e7809709183ceee5eb970e18387ea2f2900a4038ffe50595fa5a5836659b8f7a1d957af1e89695183d70e2f2860e1ae87ea402900e3ff9db677a969659ba05a7c59e2a5eb8ecd61fca025b24fdf8de8fdd5ebc25e6774f4f03487f63d382154a4cd8e376528f3088dd92e3cbca09b8b8d183d6724a392925a5860e5c347630d98395183ce6a0b38bca0d98e9e79f879e7db8762402900e404826a097860e3fb8ffe76d9dea4239e4a1b38766899a05a3b3a1e282a80920538e0e34897ad583d0362be516b3539e45352c91e3524e872ea8b1685a4a0328094f132cc4da7f44a0328083d255d8cb25ba8a023a1835e0f99169581c7c61899166504ce6e1c3526b2cf8126981516ba2293653a1cef65c24a033bd94f23bc8a01392c17e45a4a03))) (q (q (packedGroup 6 0x402900e416882a431406b0dd8bce2ca8bf617b81aa1fd900a403905a5dd882a096a332a449405007c06a00780e250884f20f7806a00787e203894222ca96464dc969e6b3813209b90da0d98bc637fa9a6804850e87796e1038c0e21bc8b8e5849f1a54c46f34f58e1659b83c34fa87a64eb40e30f780e22e3961283a9319038c3de1f893ea6b393d64b0817e38593f5007c06a00780e20f084f31f89646560a6266b340e3007806a0f780e237f98e213c83c1143c7e259193726b39702a459dc113cc81e1f896464dc9acea458bc617b8f850f0c01e50840e30f7801e03841331f896464dc9ace09ba8fa83e817e8ef40e35088b26591937209ba8fa17ba0f67dc401f00780e237f8e1675e825a04ca4d5038c01e59b80e22e381331ec9531038c01e59b80bf1ec93ad007cbce0f091f201a83de02f825a04c8e16038879a36498e213c88422caa34e28d83760f78bce2ca801e6118ed24a09e069d744f304c8e1602f806a0f784f21f49efe143a1063b48a121f89ace58aa8d24c6450f04c8e164f540e31f880e276d838a6b3817e4c644f32ca8bce02f83c2638806a7858dde30a9d060f7a10604c8e1647a825a1f8874a12b850e56585e61fd90124239e4a4f58b268a59fda89493210f0cdfe04cc0be096977643c900e1fd8f6283e83de17b92c1038d00e1fa40bf0dd83de01a8bce75e8a5637f8eb637a80be1e6878902fc7ea2f287e24039db677a8eca6b38b5e7aa92c22e3931901ac06a02f80e2508a2ee56040e302f806a038825a0f08e164f5961254c8b269b840e302f806a75e8dfe0f0966e1eca2d902fc06a2f383de02f825a038813278ea10613c8786931990e1bc937104cc06a02f825a0388dfe04c87871e8969d04cc1321fa44f328a879a9ec96724dc4133404908e792a0fa50840e32ca806a0f780be09680e204c82fe42187e228a8bce007984629483c237f8e168d391f2999836e83f9ee692d87861d4888e1c684f213885368ae95dd223caee39ba0d513ccd8e2ca8bce8d382fe28a9c6a1c6a18613c47877bc870e8348e6e3af43c37b5977643c8f6283e93e904cc79a0f040e302f91ea421825a0f787e201a8b2a2f3801e611874a8da96c61e1916a038879a04c47872ca87e21d296c647a90860968bce0f0879a7ea81331bc9902746813284182f243e8d1620d97e63b446f3084820a98e43c31fa900ea119776385961102fc06a28a8bce2ca801e6118bf629497d675e8a5644ea3329978dea378a06a0f082fe71a80be0ee86f22e78fd2755a7b2a5691ce69f40bf0bf871a02f9d3201181ca43e46f32ca913a5f58a2a2f38bf6294879a0ee8b9e3f49d569ec91ce69f87ea403a84657a43c375e8bce2958dea3788a2a997a1aa37fa3322ca913a5f583de1f8806a1d296c60f080e28b189f2441901e1fd82020849a0284299010f0c7e21d283c27f79ba50f0d6c60f78a521e683c20f183ba1fa9c6a6809a32403a29ea11990207f933901aca2a24b8c0229887e240b83f207a86f2224a33220d9e3a8db875296c9bae6ea806a6a446f31f8902e0fc87862ca98462f3801e28b94024cd86f22238bce2ca8bf6294a34e47c914a999837a0bd9025223d0862f38b2a007984686aa55e2a0a89e14f9d0d1bcd1ea42183f22ca98462f3801e28b8bf6294a08207986f2638a34e47c914a999807e0de82f640a9eb611d8c3e14f86d51bcca2a2f38b2a2fd8a5286aa55e2a0a65e223a89e1bc853e1e48b9625b540340b878645a87b2560502f1f88b2a6118bce0078a2e0f7902e8cca4be500502f0f787e22ca98462f3801e28b94021f4902e7bf54030dd83de1e187e22ca98462f3801e28b8a2a8da940285aa0fe47c616b9978789500c79a45ac7ea59194220c6967927cdc423a08b1e50047871f88b2a6118bce0078a2e24b8c02298916a224a33220d9e3a85a83f207aa36e1d4a5b26a496c66ea806b27c878601a616b1f88b2a6118bce0078a2e45aa3320f7a16a92fc7d23b49efd85ac7e22ca98462f3801e28b916a936a33128bdf422e6837628b83f145ad16a92fa16a936c25a0dd83de8da875628a8bce2fd8a52936879a83f91f29578a82997879625c8d8e35c64db2f287ea4039db677a9f7a7b3931a58284864f5616b92f916a8da87e21d28b2a2f3801e6118bf629497d675e913a81a884a86aa55e967932a85a82f20119c6a36c80b66b59bba1739a0192fd16a92f825a677a4d72f287ea59b900e3859db60e4835e54c64bf45a9d7a37f99de59bc7ea402900e40481e25dd908e83da1c68b6516b2f38b2a007984645a83de0dd87d27bf9f4240bd02e3b4d08683f8ed2076502f2f38bf65f59d7a40b884a86aa55e4ca516b2f38b2a00798461f883f245a8a2e2e69f4145ac7e20fc8bca2ca8bce00798462fd8a524cd908692fa34e47c914a999802a0de82f607990261e6a08240a9eb630f8e728a8853e71a87923358e921fa900e45a928d40aca2a3638c629bd966e08e997e24584f63768c5e3348711) (packedGroup 6 0x2c286721fb817a403951e7248d8e8294e673848b0a72a46739ad91161fb400f0078d9200786720038bbe2c28e1288993ea9aa93f6448817a05f907a4f1868f0d88a6a28a8d8e82c467319c801e1f483761a3800f4ab942217b82722ef8b0a7dc87f62ae82c20b2900e404a14276d9c927929fc6386838a2128312229800d1a3cbbe1998e1288993d6189868e77a8eca3a4878919cc01e19c8e66508967a788969d399e2268a0a2464fa4d934eba2265604673007875619c9422121967919ccb0a384a2268a093de1eaa931007c01e08586720fa936519ce63600786720854667007866644a82160fa936698d86673bb86660f5801e55d8bbe7d99eda41c8b5e4479ece56046730f59575199c01e0858b0a2ef827e3888fea19c86063bb86560ac8e521994d7b4c58f99355e6b20e44d537fba2f5315e26e1e34c3b1819e05309cc5e39c960d007ceee0074b631fa9cbe7104b2384192952c3c0d603693bd28bc7227e44a0f1c89829128cc5612849f37c8a335271c68a954489b08a98bd212cbbe2c3482b28094b51e9cb32880478728292811bccb7a499466f8e2a151188cb2622646172c99c4514cc72214c460b1cda501143c7c684344a3283920903dcb2603d43c3271907505dcbca45340bf39c888d01add5e23f401f01a801e0f595820faa6364dc406b00783d60fa806a02f933a90692fd02fc01e0f5806a02f8bce7c78dfe05d84a25eb417783a955502fc01e0f5806a0fa861683a826101ac01e0f583ea01a80be05d87a64bf41772f39f1e37f86261c986ba0c28a621a386561d58bca76d9dea5dd8eca2d7839605d8fd66e440bf00783d60fa826202f9eb9098e45a4bf40bf404908e4039dea3f89db6007806a0bb86ba1d58bca0f5a86a2f38b2a2fd8a521f89a6e4588e167b383625dd8ec62a78b5e3a58e9a09682623538c6633aa68a35897d675e88da8cc90d22128c3a86aa55e37a8de29df8f724ca860a8ea9d32188879aa35a7a619ba4ba635950901ac01e0f583ea2f380be7c782a237fa4ae1438e6a76b87aa17b9e9697f900e2c7916201a956902fc01e0fa83d692b850e69b8e6a76b8e161ea85ee7a5a5fe4038b1e5dd916255a825a01ae3320d8401f02f806a508969e0079f1a560401f0f7806a02f969e508a44a59e93720d9801e1e187ea17b900e4049db67929eaa5bc83c257487226d043c32f38b2a2a1a3a689440bf01a80be0f09f2656043c301a83c259e83de4dc80be1d584850f0c06a0f793724ad80be0078bce2ca87e27bf813239195b68f098e20a99ace207884205f96e22c8a10a03589e228498b502fd42201ac06a02f83c28fe86171e995550f0c3de0f087f67af84f317b93390f0d00e404a8464239e4a4ce91620d883c237f9d7a78e825a8ba96850f0d77683d825a7a6a3325a140bf01a80be4fa93ae0f083663a78f4ea1040bf01a83de4faa0ea4b0406b00787e201a80be0fc8c222f38b2a1f8a19a143862620a86f26b384f21e6a7023098a2e27c9e12638914a14b852a2d8a47e2a1973e21086163174c27505900ea474a2f1ec951d27cce36391879a9c086262f38b2a784852e14a8c5e185973e2a1a47e1c889bf1248705185cb2a2fd8a529ee887a23ba03621198cd13cc7562f286561fa84f2403901247691d276d9dea505908e547861637f9d7a0969f7a0e28ece24f8d4e16286925b146172f28ec63b29c423558d522d78e963998c260e58f0624f86166e7482b47787a71ec84f11bce3c22caa3b2866850e2f38bf629486f21e6a70226f8e3620a87a62e4a47e2a18d7a5cf49bf1e6a7028f08b2a8ec8bce2fd8a5278e914a5cf87a62a1a47d20ac79a9c0a3c22caa3b21898bce2fd8a5238d87a691f8a865cfa8f21e247a718987221c184921239d467ad46f38f086261d58bca2f38b2a2fd8a521fa84f240390124759db677a9e4a1bca8723b28ece0968dfe353a37245290a273e82be7ada85639ca13d1bcc7ea404a3f2792908e4039db613c91d247686562f38b2a3a58e9a7de825a75ea33237f956a83d8a8633c8cee75d950a30988aa1c88f066c1450f55199de13c40bf0f7801e01a80be1f89ace2f38b2a1439efe454915e04c8c2e9bb8e46638884232b93562a1930a1c8a5ee75c855e4c3450f14391524cb468f17ba71d143cbce2caa92a4048f7e1fa9f8e05f91620e290f2096a70e80e40bf007a3c2a6480be04cc3762f38b2a2fd8a5218982fe1f4a70240980e33ada6c502fc3dea648376007806a1d58bca02f879a7e380e27c587f6143900e04c817a26f450f12195e5038ca2a01a87561f88d8e9c08a2e121966a03896628cc9e3aa39868e78140bf0f7a9920dd806a2f38b2a1f887ea4039012a4a932e4898a2e59a80e28f9966101ac06a4eb80be13cc35e2f287ea76a900e4048aa22ae9db6423a39e3a0406b0f7806a1f89ace4b091624039eba4b04133930817a856406b0f7a9920dd87e24b0917e28b940e01a8dfe78e9406038c9d62f38b2a2fd85ee06a87f6)) (q (packedGroup 6 0x181841618686aa3f68dfe3c38f0a2028281088c74642f90ae40788321eca5e29ef95863558f4e0988f721c99096078835e0e982be86b81d608887e292886268308eb257191fa47d860e4c24d571d190be42b901e20ca7be42581e270f959d20cc8321e88d6520cc83208895560988f721cf874642f90ae407822200387e235582ee18991de4758ea6547a5e21e69e52959848e4229d465d44ea73dc82621d190be4268bb22c5a5da4114d677d5874520cc7460889f4654242631d19f561ec82621d18b16088a6e655545931138589098cd66098822254c42630988d561d19f561e690be42b901e1fd909a7249f663ac82223dc9f4616485de17b91de55d950a54792fe2cca28e46487327f89b1620c829e14a852e486426308895321d190be42b901e1fd909a7249f667d582223559db63dc958255d9efa2cc9f4617b9f7a91fa0e60984d6798f8745355c74642f90ae407822267787e9319c4ea3764b435dc9a9d1f9d67689f8ff51d1c00e3dc87463d38c661f98b425c2912a5908d56177a5da57f4d570038c661d1936e3dc87e6048800e1ec835e3e7819e06c823a28696fd2d0c746003936e3dc8f4e2d08c661f987322cc9fe20969b4217795fe00387b20d787ea355900a2f181e20d881d69a796fd1f9c00e573800e4db835e1ec85e63e787e606c900a5bf81e20e98aa23e38cea33d97aa5b74b432d08c67003822255f4b43003a7211d1c222003a63655f46bf3629c65187c0ee071834508fc28e18aa069088cf72088861e08f46730dc83c9187c3ce42f90ae407854a405455f1e896550b7c17a4d6423f0888f72003823ea5d969a978843a4038b4676d9e6e400423f08f82de0f3873e003916e4db42df0f3800e590823e0dd92aa4a8854a0b98bfe4db817a41f970a2948b320b79efe3a987323ac91922f79cde2e7903687c8afa359855d0b7c00e590936e05e907e5c28b32294823e12c8376177854a2ffa27e59d87aa1f9900e4049db6423838a09682de3ac8bde2e79e3e87c8dfe83d97a21819f7d0b7c00e4a9929e319971108fc3ce1d1800e1d587e24db927a05e800e17787f64039db60e2900a3fb92a64a787e289f96767a887aa0b786be8c09f6a08f970a19c8bbe09e861e5e5a2363f647470f3800e573964210b8fea5c28b3229485de1528bfe1f8936e05e87463a99cde65947477a8874676f46fb8728589088c6fa0888f7278d98620f393391bec2223dc8b4278d87d20f39efe42f909a2ec8b160b9930e1be931a42d86261c990461c3a13a1c146fb0f387d27bf837642f90ae407909a72482e62ff800e7d59f661fd9f464d9859e4c28a522cc87329868eb22f7878a6b590361be50471c98626724a1569f096fa37f825a0a897765c350177c587f53e1cdd61444f4b2f69f1d32dc44645d4c270cea7a92d0c2223dc90be42b901e1fd9e9617b83ce4cb42233dc8cb63e18c2600395fe5a6a976003822219587268c490022ef836617ba6b6362800e05f83622f8a77e5bf81aa6e983c6680422300396421fa90024039db600383667b6970a2f78d8a4aa92a27aa83621e9a35a5b782229df96fd088c5ee4058f4a404903e402905a00383667b6970a2cc81aa22e89d6a4495ce0888b4203190e27914f873dc8cb63098f8540cc0169d64f871ae8f72003969a5c48f86a5490030f3936d309c3761f490023aca8da74283ce7bf82e62ff800e57f92aa4db964217b878a1e387f618f852e4039c927d9970a2948b322f7883230950030038ea61f49efe0b98626928872657f92a24aaa5661c39e5239c90de02c9e12422a8bd3a9c7d20f383762ff800e4db96425c485ee38590022f287f65c2900e2948b3277a903a5dd8eca0d8825a3a48bda7909ee68d48e6e40c4e9b3a985261d94e972f29ed132dcf720f38f7241c800e59d800e1ea9b5a17b936d319cbca404908e4039dea4028fee3859ece9ba8ec62a78e9a3a58b1e7da8c6632d904541dde427415073003936e17b9b420f1834a40bd9f263b81ee662502b28c8d863764f730038f72507848342f90ae407a91d0b7c4820b74f733dc93c53f5cd8a5f74f733dc87e2003830d3dccfd63dc98624fa502737182393dccfd63d393ae3ac83765d8800e1f88f721f49efe461878a10181be06d9f4618ea2be8b893bd3f5c00e5074f87402900e3ff9db677aa6aa82542df0b786cd3dce08e4f74f4f003a619364cf5a4e7466704b9c75007cbbe199400f3bb800e364801e0fa9371007cf4e364801e5f394213d3c00e36493720f795813c1e16223c4d93364801e1ec835e384a641364c01e889800e36483d60fa92fd364c00e00792c20f78d91399dcc2806400f98d800d1a3c7aa5a5466709c866519cce6a3b446677738aba850400f00386660f59581199c00e0078e122ef8b0a0f58666555a4664fd912205e817e41e868e54746672ef8e1217b86660d8903a9c746672c28e120f585ee1999532399954618987260bb8a2a19c879a1c38e623b4df5e3a046733848bbe) (packedGroup 6 0x7b593f6096817e2369d7a5f596ba3788dea20d8d8e10d9799186c00e5b483ea4d3a44e5b28e160bb8b3a2f29256493835e0699ace7a7817e40e9eaa5b08f9243c8f823e2a4b628490524498eca2d5861a5ab84f234288425f941a729482ee2ce92564938bf628a87a6069a4b6901888e72ba37e2be461b0fa934e5b48e162c789e2252881e5f58336068a16e86f83a1069d256363924e28a87a68c596ae2ce8a520fa934e5b48e160bb8bf60e796c206989d607799f668ba1aa9578db268a928e1698e4e74c99e106bc35e00396d24ff965e06b8e160fa96224d39c360038f923e59776458908e09696ba3a0a3322c796ad15fc57e3bc800e9d4857d037c61a4c080de4cf461b03580d256a457f15f8ef6186964119adcae315461b0c6857e3bd860f2e3971115fc5260c6455f39b863e77c452700396262e396d1147dcba99d44f3282888e94544832cc82ee2369e3e39b8dea1c344633bd843b00396250c6c43a0c6941e0f4957d10ec31a100c00e5b341af003962206b431b3bd801e0f582c30039565098c00e4d341af05ca0e2589417300396c9007d3fe003c1ae7c9800e42f90ae407801e118400f003801e55f40cf6d085666a4401f00780ce42f90ae407a91e05c41d739c90d505cc17209881ae2c9a6e657a4173120800e1f8927a09881ae47995e5033c01e19581ae0c2800e075831aa5d87ea402900e4048ffe76d9e4a10e86ba10083660b0851e7ff93e6157929e4a983622d18ea27de875a08597121d8825e09a861a3909e3a05c8fda5b78f0a0b280ce75d443b003a97600381ae1fa9012792908e4039db6402831a0c284020b09ffe4f996760d88b4e2d4821676786225b744030039699075c00e1f8837649e831a17787f6003a27e100900a4048fee7928f4e59d8eb209881ae0c282ce85287aa08586c6765860687c8791007c01e075852615f843a0bf84f115fc1ae88c82be13c41d700781d6149d0be42b901e118c2621fd85de54741d742f90ae4078262075a91e577443b42f90ae40787f6177826206b91e657541d70dd8bfe42f90ae407909a3f89db64278bb209881ae0c2a2329d09f5609b87f60af82161e6857289e838a0f280c633a81d63d38eb2765a1f21e5860619a842a626850a1b68515075c1ae09b83762ff82620c287e21d281d63ac9d9687c8796181866a10a9d42626431b098800e57f42c31e88439007c00e55f81ae0c2800e0b082160078e2259042c30c682c23d38eb21f483760988bfe765a1f21e344177d38b2e80d8d51098c7e200381ae0c283fa11881ae2c9a6e63d38416362846215f9fea42f90ae407909e2ec826238c90b60bf81ae0c2923248b852697695a63d99f365a1879a28f83ca06d858291485463768c3e3508cea8bd9fc6085452706b830a00387e210144633d3826210590b6003a9763d38d8a06b830a003969a0d987ea402900e3ff9db67ff82167bb8e929158765105cf4e09882fe06b830a00387e2105846213cc1ae2c9a6e613c81ae780879a42f90ae40787f64269db6425905a2ec961288c826e16b85aa2ad83920d68b5a0f2899a071968d13cd0be42b901e1fd986213c44631f8800e06b830a0988f4e10582c3003a97606b830a1fa900a40390123ff9db64239e4a5a696424a792a60d99ffe09b9ef68dca0fa085a27a0c4838a7de8bc60b082ca37f8e1e382804a1d996ee148852678ea05e33b96dd105cd8a0bf8eb21f483767bfa7021e2878e101863e18e803614b861e08c81be8af804611284621d48c5e39ca9561c59bd2376426306b82622c9a6e6003967609881ae2c9800e1f88e6a5f282ce79f879e40290123fb908e79286ce7f4a0aa11e84ca33a8416031830a1d28512563457f06b830a37f8e422f982150e9ce423f542633d383a615f82625938eb209881ae42f909a724909e2ec830a00387e23629eee085a24a09c9fc621282be15c8cea20788a6031860e1e699de8319662101823223d460f42f90ae4079f3a7cd85ee4cb96628b2959d15fcf4e0e9800e59d800e5a68eb206b82ce0c2800e36284867bb821609ca14a007868e41b8f6237f85e64db881e724986a573a2ca2c196ed105cb260c287e20b39e961ea900a4048b623f78fee4878dfe09686c62ab874d0e9c1ae0c28f4e0c690be78091e64279fde582908e792a74209ba0fa0858dfe3f5431b06b800e59d9e961ea831a59042d311386f5098c7aa06b90be4279e4a82a80c62c9908e7f48cea0b38e6a4258fee0c287e21b3921e11ea9aa1d341d7075826259e81ae9519609098e08e075c00e5c481ae0038b8e59041af1d190be42581e220c87b261b819e0d790ae407a5e20758f7206b8f4e09882d204890b257d42d31d1835e42f909607887b209890ae407a5e286b930d0a0c6265be42639768261088c57e31741af20c874642f909607887b261b81ae0d783a60b582d242b901e9ef9c3e09886564269c9276d8ffe2ec8b163dc8d561c98222569876278a9ffa016825a16587661d68ea2))))) (q (q (q (packedGroup 4 0x6981ae57f95de787a95906bc1ae19d8ef6590467715f81a606b8ef609b82c60d7839e2e39fce8dc868e5c48a023d88bde76d8fe20e48bc65bb8d9e162842a19d8dfe71998251c2c9c68d3468f2c99ced186c7c2068932d06bc1a615f800e5b3962609b82c60d7800e2e3a3725b48f5e3d88bd60789db60e48bc65ae8d9e10d91fe5b041a706981ae57f44033bc96010e8c80218641af06b857e06983a2280912a59043a306b81a615f83a250796425a68ef25c48e9644481e20f9a1e64db43a306b857e06984023bc83e61a387c60bb872e590971238592aa4a8835e4db81a21b395ce075870a3e490f20e88aa22ae8e7a33a875a2dd9eca18f876319a9d4e164475b0bb81d68a38b32120a06e0cd8c26145848e1138747751804672ba5391c2d6425c48e162f2977640e825a5bb8bda12046cf17a9b411a3c35e59d87c21f995ce1d0861b1ff9ba5100c1a650741af10081a73bb857e3bd843a00395ee06b800e4ff800e495924e5b48e1691396ca186873256c868e5ae8d8e28a87a6069a3165a096ae33d87091a3c00e0fa934e3858b3a2f29e9e40e96c243c8a9e99d8cea5ab834a898461b00396d20fa934e91396ca2f38a5238582ee2ce8bf61869682) (packedGroup 3 0x15fcb322aca1c220b431b003817a061934105dc1a60c68176507800e5b38ef259097123858bca4aa92a200396ce0d781a615283e67b6936e280817a9a293f63dd8f7e3e2969a416908e449a4ee3b18eca5bb8d4e2d58e922f686765b78b1e99da01a57396761d087c6120833615f46771e9a33915fc7a62f68a52590971238592aa4a88b1e99da01a57396769cb848e75181a27b9a9125bf41773bd800e4ff8eee003835e58983ea4d39eda5b28bce05e925649396d238581763e291263b1a4ee35396ba1e98a2a9df99ba8c596c227596ad118c46259041af3bc9711069c57e)) (q (packedGroup 2 0x691826e0c2860e0854833152855665ba7ea3aca849202c54a691880a6988ede7278ab2658856668d480b15b9961183c60e6988ede3889a65183c56ea05452705d85265908176149860d1f9c3228ae479f06199c1149cef6149475b4cc9c6e119474360596d91abcc321ab468f2cc8a01) (packedGroup 1 0x3508ebd05dc46218381a61528176202a5ae0c290861f948330aaa82295b480b14981760c282b22f7908620c81a5183c1a605d852609b880a))) (packedGroup 0 0x46305e81864d741a7)))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,9293627408785417),(3,33309),(7,25809664536),(13,8527011621721739),(15,1071499419310914807825),(19,1145809341412098976265),(20,13491064834053),(24,14524141822477),(25,15421264723599),(26,1097585026463819270525060),(33,15146926041733),(34,7612424369023112),(35,12804949573164),(37,4758339365751493124),(38,7442412104758857735),(47,4457592790163484322),(48,7083486392946823),(51,24739076621),(55,3609646665553687049),(56,16727470337717),(57,3840672102620681),(59,105667),(60,57604870673),(61,14537616327732761),(68,3500503712831706249),(76,2106989571695502518943),(80,13766483845257),(81,4439367835581750919),(92,28504533021),(93,47235101),(100,472984896070517632801284),(105,17351060321451),(107,30115428448),(117,8140671397221014),(119,27690344591),(120,211743),(133,28494047261),(135,1750639121656978444),(136,1144993556002202608552098),(143,12599999410835),(149,12252775786643),(152,25807567376),(157,7472301440264725),(160,822954340273714453493624917),(161,13768769740937),(162,6697768002812969),(172,28501422229),(174,2254473452429122806916),(176,25811237917),(180,15761504033449),(183,4042412786531449357),(188,6836922120737924),(195,30115180575),(196,37587527688),(197,4403891565505544),(198,7190825384819213),(200,31854777994),(202,2272955696431133692548),(209,51192462),(216,53516353),(225,3849467168352321959453),(226,38125447180),(227,9998206727893516),(230,16310720352421),(232,98878),(233,17414665104045),(234,19662099985422),(235,19662099983374),(240,4403898290049548),(242,13078081645710),(256,25949173804),(258,20075359784997),(259,8353289457715348),(261,160657920189246586922654640718998),(269,16248053276365),(270,25817016349),(271,23381421615641),(272,14581570246685),(280,4546815948555041293),(281,12392635386500),(282,15692245061797),(283,15691170269828),(284,15692244011652),(285,15692245060228),(288,1192069339295840853897876),(289,4474565046801),(290,20217633197577),(294,78678242767141770455531385930720388),(295,24471752326),(296,4385112914132804228),(297,30914203270),(298,15829951401606),(299,30917873286),(302,4186670233074835497),(303,24753123380773),(316,1088251064248307531203734),(323,3483370989912403087),(327,7982081659409),(329,33870102557),(332,1968079840619871425186),(333,25009673866),(334,31455795371),(335,31452124810),(336,4367730388392302763),(337,31455794826),(339,24740710445),(341,61953069),(343,16723979890335),(346,16242535588397),(348,6678143838216),(351,7755223312452249),(355,58550957),(356,31735503529),(367,31960358955),(368,31988456496),(386,1097437181592323515031684),(388,62490254),(389,6783280335796858393),(390,12526288649743),(391,51199633),(392,3816035923155428339225),(401,16655125670067),(402,7755225462302373),(403,16655125145234),(404,16655125669522),(407,12668317526581),(409,15489718112921),(410,1144938178544640932005018),(411,287672037124377768179198922886),(412,13078080593035),(413,4258906434014102681),(415,6676406877725),(419,29175919188),(427,17349985278124),(431,17418834507437),(432,8600954447390761),(435,48255505),(437,33867516028),(441,2051487104196964077735),(442,4313690220284972174),(443,31987407920),(444,32131618447),(445,15761504031396),(446,7191382287796356),(449,13081444705446),(450,2328260535445315472024),(464,1163698192655072139226153),(465,557184369344325953933347972),(470,7614485824098469),(471,32935873173),(472,1144937565914146082735258),(476,4006951489216804523),(477,32944531124),(480,25550480554),(481,61710025),(487,16232312232477),(489,28642194053),(491,13219151821887),(510,58556597),(513,6676400585241),(522,28476211228),(523,16797136160921),(524,4510297532808637060),(530,23376048437785),(532,8071330751647877),(533,3826240002807052301),(534,4006810749037784207),(535,15695473642116),(536,15696547383940),(537,15696548432516),(539,22962928652817),(549,2255112995629445641),(550,25680486025),(555,14820606088352324),(558,22550610727441),(559,11546325554582033),(561,4439755275991616150),(563,15833585258121),(568,16383207117454),(573,15970888681608),(576,27030023335),(579,13694015496033802),(585,4511883240118236299),(586,16108059989642),(589,16040144767620),(593,17414667204255),(604,31730014916),(607,14937676148390),(610,11759152459977801),(611,11757088458443790),(612,7572182285841),(613,11759150042456590),(619,16383207118022),(620,14321487285390),(621,16383207117966),(622,16383207115918),(623,8140671397225641),(625,33887184549),(636,4294759441364491396),(637,27836912270),(638,16385488820934),(640,55673428),(641,15489718126728),(643,3501596769804178085),(645,15489718362759),(649,2337357418841753601169),(651,4402352292504627881),(654,8178263236629137),(657,8388476646269582),(661,4548158533901052052),(666,11970670340647492),(667,11969020535539732),(668,4159741348588052),(673,7755433874051609),(674,15147331848340),(675,17418832654996),(676,16796599290004),(677,16797136160916),(679,98625640),(684,26488166565),(687,15833180736585),(697,16314620021413),(707,11565292331529),(712,2079102966554844799113),(720,14249403436689),(729,1996037798770672472105),(739,16791124505),(744,7755433906367141),(749,4546502664952572569),(761,7984500718105),(769,8390120671074352),(770,8385307077796397),(771,47270115416),(772,3876959087794702),(773,47270113360),(777,15965644993173),(782,27296101939),(785,8390120671074353),(788,16173281397397),(790,16383071298190),(792,14111697358993),(793,8390126315327141),(796,62741156),(798,16246129318413),(799,3258105088579217144344),(800,31988416048),(812,13235378614194697),(813,8175235813952665),(815,7048439057683078),(824,8142874722520726),(830,28367211157),(836,6673716230681),(841,16317441463973),(850,8812342414243501),(855,6673721997849),(860,4511848055746156715),(861,4566173758381447842),(862,19733113246222),(868,1681505342299592473624),(869,8918856801299117),(887,16042431721685),(891,33753517238),(894,8813030684322482),(906,17280321822925),(908,34020880053),(911,8917407642248365),(914,3418181942387214),(915,17350524261044),(916,33887201460),(918,17350247147173),(919,3139267522481819267157),(921,4087443216690736),(927,14680278366460442),(929,6676139490833),(931,16040145816196),(934,21592293275162),(945,51035564140),(948,8124490613296),(959,7009925527627107332),(960,3681984076846471689),(961,1996002440403147368584),(964,7516303143849202714),(965,8597651059927577),(966,24269793012744),(967,7444245549811274778),(968,4777833921411843106),(970,203529),(971,207625),(973,201485),(974,207629),(975,16791486149173),(978,16796194531993),(980,221969),(981,8602969194001),(982,16802672181),(985,6678156431897),(986,47270083097),(987,8601768061469),(990,4902700982944932366),(993,14387111087240),(1000,221983),(1001,923491852253352173572),(1002,4439684907247432345),(1004,11758256689549841),(1005,5316783586016496644),(1006,221993),(1007,211759),(1008,217903),(1009,17350243215509),(1012,4511953607518947994),(1015,3100699845734932),(1017,8601357005334),(1019,211767),(1020,16809257057),(1021,8116290993690),(1022,8116290993681),(1023,211771),(1025,208745),(1031,222017),(1032,7506732203191432),(1033,32116120712),(1034,17418032355985),(1035,19094593553),(1036,7755158359740555),(1039,215881),(1040,28688944265757),(1042,213837),(1045,4404105247473181),(1046,211791),(1047,217935),(1053,4403127724828609172),(1056,16799511060),(1057,24199113355),(1059,215929),(1060,11842745355909),(1065,8602976021021),(1066,15965241806889),(1069,17411174394527),(1070,31858448555),(1071,92324381),(1072,6677205365785),(1074,185097),(1075,16383070511758),(1079,30914203279),(1081,17414668774036),(1082,15594727956),(1085,1750498175462418449),(1086,1792762621681473227908),(1090,8530935485400226),(1091,13036187167),(1094,6669688122388),(1099,15967658264617),(1100,15967658250281),(1101,7508385758213661),(1103,12736232770197),(1105,16867593112196),(1106,32812922551),(1113,2328656710101586766484),(1116,10106512654745114),(1117,15965644998809),(1123,1996074744839839223940),(1124,17418698454711),(1125,14870436729489),(1126,27431573569),(1127,24878082200),(1128,19254480744980),(1136,9999038878594073),(1137,25855331428889),(1138,2327141174671534258206),(1144,16808192580),(1146,24199113351),(1147,17413864519322),(1151,19664381688345),(1152,8917892577991317),(1153,12428680403104793),(1155,31726858317),(1158,586227236880787430946968708),(1159,14825289342807577),(1167,11842745355919),(1169,25814917649),(1174,7572182309449),(1175,27702433451),(1176,32931924617),(1178,3826349694823768708),(1180,13766353039497),(1185,26349670917),(1186,7984500742729),(1187,32005804257),(1188,16386428607149),(1189,7931148401453193),(1205,7190413071374861),(1210,1884671941094313310733),(1228,16860476166309),(1236,16313948932745),(1240,14038112418317),(1268,16386964689577),(1270,27562171049),(1273,19526681647645),(1284,8562883862291606),(1285,28672819223069),(1286,4006810747158736015),(1305,29980982458),(1315,6674118883860),(1319,4902736442195976712),(1321,19522378803217),(1332,6415946448926260),(1338,50625584),(1382,31734472397),(1389,8072368540183188),(1391,6676534274060),(1394,8178673267856036),(1400,6669957606417),(1406,1182384330036077824388740),(1409,1191995191926022710045844),(1415,8881056112503360),(1416,25817574976),(1421,26130210412573),(1422,16248049338513),(1423,50527005784),(1444,3258105088372381596184),(1457,59076688),(1461,16796194523781),(1465,4294759097229713034),(1470,1607304971511320275890261),(1473,27835847321),(1477,15349182973993),(1478,16246439517901),(1479,29975201837),(1480,26217633418),(1481,5922471102452356),(1482,8178123499659817),(1483,8810758510844570),(1484,17417757629130),(1485,31733925933),(1486,7894516211720841),(1488,4547665054498375828),(1491,58545197),(1493,15489719176334),(1494,14181885351046),(1495,14179201261190),(1497,3100697958820872),(1498,4510297532946265237),(1499,8600685085300936),(1500,24471752335),(1501,28672829438484),(1502,34021137051),(1503,45406763),(1505,22962928652814),(1506,1144993555721692127790242),(1507,2309812874721429871664),(1508,8597448950100628),(1513,14114385123985),(1514,15970754441873),(1516,141381953524299882552780919300),(1517,15346766516265),(1518,15691170269833),(1519,31317904009),(1521,27690344069),(1524,8175440747319817),(1525,30254925972),(1526,13837351069831),(1528,15972892756009),(1529,15971963998916),(1530,4403127721062910612),(1531,4545973177483808797),(1532,8597655513553577),(1533,4826937134191172),(1534,31316856454),(1535,16723036162692),(1536,12529534795304),(1537,16867604926632),(1539,32793749549),(1540,29973568013),(1542,14524534249997),(1545,15418168754239),(1547,31452124807),(1548,28501420679),(1549,24471752329),(1555,32125833383),(1557,50496324151),(1558,8176061522465416),(1559,17419646114477),(1563,19662099986958),(1565,16383070518923),(1566,4006810747158736009),(1567,55617600),(1570,12668707825173),(1571,605626386224710296318588054),(1573,66427587),(1575,58542125),(1576,16861147254949),(1577,8175441837377580),(1578,3319439701553984017),(1584,17416687291012),(1587,6838365632402564),(1588,4185825808144715817),(1590,37595394580),(1592,32808217284),(1594,2255218755442063889),(1599,16868808159909),(1602,23381421627977),(1615,2093335458927380488),(1621,4457805617201508002),(1622,4758656093816885766),(1626,17281662946454),(1627,61949997),(1628,8354807197827756),(1630,56524821017),(1631,31320001161),(1638,6486163254958635),(1642,16796192172697),(1657,11772274744966),(1658,16378089726506),(1663,16786641706559),(1678,4401999415700646442),(1680,6484100997982221),(1682,16791486146613),(1683,16792291452981),(1684,8605529291284),(1690,31326309001),(1692,25549696675),(1693,3418942029992462),(1694,33887211220),(1695,31720032301),(1696,6673716230673),(1698,7332188635869832),(1699,14312722932233),(1701,26213949583),(1702,15968867010696),(1704,30914203273),(1708,13766481745545),(1714,8916104796272287),(1715,53575756),(1716,16249252304548),(1719,32931145365),(1720,300133809801981360538639487126),(1721,12392635386505),(1728,1750639056306319889),(1730,16035842444965),(1732,3429222240861104264),(1734,47270107721),(1735,896327230292134994446),(1741,16386434642598),(1742,8248834239844517),(1747,14525359287986),(1756,8423386415454379),(1763,3970782161138700453),(1765,7332601490135211),(1768,16042559885449),(1780,8530729735639207),(1783,28501420683),(1802,16654588274325),(1803,24202295128593),(1804,5984198490590290444),(1805,38400704026),(1806,92324437),(1810,7933291039),(1811,11056491107476509),(1812,30247264304),(1813,3098358543817736),(1814,5437168300552),(1815,32126883466),(1816,16247378778820),(1817,17418838718651),(1818,16935246204054),(1819,4403127722137700997),(1820,2134605751262758644777),(1822,2153160793249573589142),(1823,5984022775561750540),(1824,4406031011837469),(1825,1996089831567819815441),(1826,17209454072986),(1827,174877),(1828,213845),(1829,13041429021),(1830,3970782160059717797),(1832,32936921749),(1833,6836922121784452),(1835,8847113526539938),(1836,33733826186),(1837,217929),(1841,15349993795253),(1842,31858448015),(1843,4511425704485265035),(1844,2328115890291692876436),(1845,4511425704489727115),(1846,32939009701),(1848,27295045803),(1849,26486067365),(1850,16861283575442),(1851,3100489519739412),(1852,515661654481832986809348),(1853,8177095005516424),(1854,16247378223755),(1855,4439367835568378503),(1856,28506688165),(1857,27432946341),(1860,17350251342003),(1861,16860746438821),(1862,15147331818117),(1863,8668436978553479),(1864,4758337853920645636),(1865,8354875116201114),(1866,32130567823),(1867,26488164517),(1868,2272956331818542517910),(1869,4241209726855632538),(1870,17205419666067),(1871,16249398599851),(1872,6486454134972040),(1873,6838640511356036),(1874,4277587889658874921),(1875,8530935482505890),(1876,8670639898856598),(1877,53310635),(1878,8916307591383705),(1879,7085755747341444),(1880,11565310743172),(1881,8178677569393288),(1882,16861149882002),(1883,14872049150485),(1884,31452124815),(1885,37587528712),(1886,32808217236),(1887,32932193941),(1888,8670640303840903),(1889,1163753641890538370178698),(1890,15417615613499),(1891,3806589404092940),(1892,4511425704497862283),(1893,8918855859934362),(1894,15583687176),(1895,14664815898137),(1896,4512127327263090858),(1897,164639),(1900,7984492853785),(1901,213789),(1902,8177645299010696),(1905,7982888030761),(1906,4087445892379668),(1908,89440853),(1909,3700107475337940100),(1910,7984500730397),(1911,74760789),(1912,6673178833428),(1913,19662509981206),(1914,213885),(1915,8177645703238280),(1917,14938079588021),(1918,34022971563),(1919,47395929136),(1921,27296102066),(1922,15971963998729),(1923,26130208831547),(1924,13081847360170),(1925,15695473642133),(1926,38400704017),(1927,8597056272921),(1929,19322528609300),(1930,19528694905364),(1931,220001),(1932,16797136956100),(1934,32805067465),(1935,16797136956052),(1936,16796599294612),(1938,215833),(1939,6678151705108),(1940,6697905983154854),(1941,215863),(1942,4404720629986329),(1943,12735286940294),(1944,16035842445477),(1945,1154671860811227216408),(1946,6784962295826240017),(1947,9998691795745297),(1948,566865534806481813436712090),(1949,34013014681),(1950,26217633425),(1951,42966742583),(1952,4902630614204955153),(1953,61960237),(1954,6677614837277),(1955,13033553437),(1956,19252869607958),(1961,50530151512),(1963,25819966607),(1964,16796194517652),(1967,83919419),(1968,23381421603353),(1969,45666839060),(1970,29712021170),(1975,66167488),(1976,16247378249883),(1977,8811239547181722),(1978,9997656972077073),(1979,17419644021429),(1980,13700725567154),(1982,16809247285),(1983,25146769038),(1984,3843905110712587398),(1985,566865395950230019691320454),(1986,7614145052117001),(1987,7755223312453797),(1988,4406030335505968),(1990,8739634713),(1991,16797136153241),(1992,62496963),(1994,15418982740111),(1995,34022746317),(1996,1466518283259347250729497),(1997,42966744105),(1999,31998186126),(2000,3844364161122124954),(2002,16249252305572),(2004,12666426124821),(2006,42966740528),(2008,92570160),(2009,45656336925),(2011,215793218582516340243727624745045),(2013,34010927812),(2014,38150093332),(2015,17411173078170),(2016,8914863407519773),(2017,4403547941873735848),(2018,12426411586630673),(2021,9857678891561489),(2022,30913940105),(2023,970258039749507813892),(2024,6674118883865),(2025,5532744849849584644),(2027,3027142944476187890246),(2028,32676090024),(2029,31730801348),(2030,27686674053),(2031,6037608085953190924),(2032,30252831917),(2033,28944880646681),(2034,6333614273046),(2036,50493173815),(2037,8122882373712),(2041,31058633358),(2042,34021169307),(2043,8918925657080994),(2044,50496836137),(2045,33216122038),(2048,4510367901828070554),(2049,66158689),(2050,8812479994746011),(2051,8670227180917398),(2053,16807674427),(2054,50496319543),(2055,38400704029),(2056,17005043355816),(2057,10915272581729305),(2058,16247379041997),(2059,6677204315144),(2060,3970675989006332553),(2061,4169151857939541654),(2062,50496302617),(2063,22861137960),(2064,47270109209),(2065,19662106279450),(2066,8354667478227141),(2067,8602976022041),(2068,27955367951),(2069,917894588507876527248006),(2070,26130208814621),(2072,4402704618604292756),(2073,4403268462850435732),(2074,23932512403),(2075,4187095888103035525),(2076,11758256690334734),(2077,3970782161138690180),(2078,12599998097555),(2079,3970782161138707109),(2081,6677217972756),(2082,11635638981159),(2084,3418935574932494),(2086,3419218111118865),(2087,19657938711054),(2088,4545970145615165977),(2090,37595394568),(2091,14252096430734),(2093,1551522721221557243621896),(2094,32123213455),(2095,760359852176637618333185562),(2096,6486386625819269),(2097,13081841052814),(2098,4006951489215751851),(2099,6697905848408223),(2100,31595798214),(2102,1097585026607238968054920),(2103,8319690472528580),(2107,7514824228755220492),(2108,16245767606917),(2109,98625559),(2112,33743280836),(2114,7047339143139972),(2116,19657938709521),(2117,7050432593597062),(2118,28101914768),(2119,8389854532038313),(2120,17418830579885),(2121,25009673871),(2122,11979535153146436),(2123,9575650931513352),(2124,15902169204872),(2125,27836125838),(2129,17418838718667),(2130,19252876425753),(2131,2143431677812311924868),(2133,8597861941205673),(2135,28507736741),(2136,13699912116360),(2137,23380216818244),(2140,17345950353049),(2141,9812333087),(2142,3970641080187719812),(2143,3735817411837107844),(2144,16247379040923),(2146,19529358653972),(2147,16383207118025),(2148,8706511870202504),(2149,17351061129396),(2151,14320815146638),(2152,16247378249867),(2153,15488912020104),(2154,33887211188),(2156,14539611208171025),(2157,8177094996856965),(2158,8595174071757341),(2161,19662099986966),(2163,38401752601),(2164,10919478579195414),(2165,854655586436763584166915609),(2166,10068163423644689),(2168,50493156889),(2169,38401752593),(2170,38401752590),(2171,2310066133483815524511),(2172,53303467),(2173,9575653216887304),(2174,3418733584072218),(2175,5987717959264772620),(2177,4548157635707626644),(2178,1968278351810740695684),(2179,4187377981426866377),(2180,31998188174),(2181,56569916953),(2182,16866929109171),(2183,38277495321),(2184,8602976008729),(2185,16799513113),(2186,6803458964674719),(2187,3500820990655270020),(2188,6672910397974),(2190,27552717960),(2191,26130210404437),(2192,6486454134968454),(2193,16808192571),(2195,15967659051017),(2196,19246962976785),(2197,15212957494965),(2198,9857678894709273),(2199,15145852557969),(2200,15971963998856),(2201,19533124090380),(2202,23377663519257),(2203,2236207379969595496098),(2204,31452124805),(2205,6697905174951050),(2207,30112542304),(2208,24467533336),(2209,62490257),(2210,8881054492453392),(2211,14662395310739),(2212,11428719129),(2214,24465436176),(2215,15833180768905),(2216,8213862748890262),(2217,30120423513),(2218,25005948471),(2219,16860476164740),(2220,32928516757),(2221,16867335973044),(2222,44648493),(2223,66411172),(2224,23380213668425),(2226,27029230225),(2227,25009932431),(2228,7468995528636954),(2229,16802674229),(2231,19662099986969),(2233,47771164),(2236,17411578094746),(2238,8811378326978195),(2239,6673185126937),(2241,6672910924313),(2242,8142461599575702),(2243,32945055924),(2246,55446355485),(2247,17205822317727),(2248,8847524773337796),(2249,6768549738926750),(2250,47270115353),(2251,3500750621911618697),(2252,28642218644),(2255,4006810749037784198),(2256,14389802781329),(2257,29712021162),(2258,4403268670215762066),(2259,4403268670215775896),(2260,4548157707245400724),(2261,15418302214288),(2263,8600477307580562),(2264,17350255041204),(2265,17350253701299),(2266,4547559569832896152),(2267,14664815956625),(2268,37587528724),(2269,15971561345672),(2270,8668230820129439),(2272,15147331832453),(2273,16797136145029),(2275,6675601568273),(2276,28642218613),(2277,3735817413582200452),(2278,4566278279367595162),(2280,14871242822280),(2283,33215337142),(2285,12874877315219),(2286,32126884011),(2289,181009),(2290,20841569926),(2291,2309849960702898413190),(2292,28494080647),(2293,28494080651),(2294,7048439730082438),(2295,15767015101109),(2296,6678160376382),(2298,1750639124755791386),(2299,16386971770513),(2301,3500503850672786564),(2303,6351137682297994766),(2304,31328406153),(2305,30791802573),(2306,31058927306),(2307,16860746704530),(2308,11758256689549838),(2309,14389802781321),(2311,16313947084453),(2312,14321487269511),(2313,7507833735439524),(2314,14179207298191),(2315,7508108479124121),(2316,16450977083016),(2317,32122162831),(2318,32132126375),(2319,2310156276534588028047),(2320,58556560),(2321,13219823701662),(2324,32126883471),(2327,19246962977809),(2328,15347572885544),(2330,12674015933009960),(2331,16793897839152),(2332,29968110729),(2333,14179204931206),(2334,27690343953),(2336,8605794605641),(2337,12252776573075),(2338,31602348200),(2339,32122162822),(2340,32122162825),(2341,13215362743867),(2342,15350263277227),(2343,3826102565609973824),(2344,25146241683),(2345,15284766076054),(2346,30106267665),(2348,59023408),(2350,8598675024415),(2354,15973171958408),(2355,21244223109),(2356,8602961850900),(2359,23377663519252),(2360,24743593620),(2361,2328711316040910203034),(2362,33887213268),(2364,17350255012005),(2366,7048441742037636),(2367,7984502551060),(2369,26130198591021),(2370,8605529321531),(2371,6677217972789),(2372,469947991542374593680974980),(2374,16792295909427),(2377,17350255041236),(2378,47393291793),(2380,16860475116164),(2383,16310720350852),(2384,24202298039885),(2385,8602967620121),(2386,14665084392072),(2387,8177645701632135),(2390,5921439236297348),(2391,33887213236),(2392,17351061132474),(2393,14937676148402),(2394,16310719302276),(2396,31722920617),(2397,1163494918183323412534404),(2398,88739),(2399,6486522854449799),(2400,16311525660298),(2401,8670639898832007),(2402,8562883862291624),(2404,47270113309),(2405,7931148401453188),(2406,7825802244214951),(2408,16655125145237),(2409,33888783034),(2410,8597448279011988),(2411,16310720350869),(2412,32927468181),(2413,15692915100309),(2414,10877042234505),(2415,15417615613471),(2416,27836124302),(2418,26216582790),(2420,12668317542453),(2421,2254513485435387414),(2422,34004621993),(2425,3465286153940585112),(2428,9858297366852113),(2432,4566279105339288226),(2434,7612422758410376),(2435,8601363321385),(2436,16315023724741),(2437,2033040465122312136837),(2439,12389929216021),(2451,16799525401),(2452,16794282527),(2453,50493172277),(2454,47277458008),(2456,47270113307),(2459,2309849960703853955738),(2462,45673151061),(2463,92338785),(2465,11773486375055),(2466,9998689912501265),(2471,17413864512145),(2473,31729223825),(2474,51035548219),(2478,4186567089708147336),(2480,7261820015943306),(2483,16802687547),(2485,4404720226808332),(2487,14664815964853),(2491,16317309628629),(2492,17418834518715),(2493,53828260),(2494,3243013714489876),(2496,49903267),(2497,14592695611925),(2499,30254901365),(2505,34021153467),(2506,19536353981981),(2508,1792708824983379710598),(2510,14592735267477),(2512,13041429017),(2513,8600133716494996),(2514,11976244269723733),(2515,595841864647958121852769412),(2519,566856016033880803338175642),(2520,4903334301642531342),(2521,14114784106122),(2522,8812479994763946),(2523,10075536682925585),(2526,7084519738125460),(2527,31733161677),(2528,28368792755),(2529,75299425),(2530,24274784540764),(2531,8604455579707),(2532,31998186697),(2535,16383207119502),(2536,8602969206303),(2537,7612422758410375),(2540,15146256004269),(2541,14110350187659),(2542,8530729728574626),(2543,42966733343),(2544,6486386625827476),(2545,8670293209736358),(2546,19664390602262),(2547,33215340214),(2548,5444223105891843601),(2549,19662099984910),(2550,12425591528131598),(2551,7328118302055433),(2552,31733160643),(2553,25947037732),(2555,15692245060245),(2556,12392769592971),(2557,8883330574543013),(2559,15145852572333),(2560,47270105617),(2561,20028899925),(2563,30244110380),(2564,31854777999),(2566,16310720088708),(2567,16449637537418),(2568,12390349482628),(2569,47270107665),(2570,33737496747),(2572,16861146204804),(2574,16318107055770),(2575,30254885397),(2576,14511451804038685),(2578,17273598334602),(2579,7327705597223432),(2580,7261744984563337),(2581,2254563524284368098438),(2582,31455794831),(2585,16035841395332),(2587,24274767985172),(2588,6853402574468740188),(2590,6669957606414),(2591,1995876232958808756356),(2593,27687461007),(2594,6676131623953),(2595,984109663875323186975876),(2596,8116290993693),(2597,38407007775),(2598,10774465299375634),(2599,27566103185),(2600,31316856463),(2602,3970782161138690185),(2608,8670639495410329),(2610,1182384384219665763208324),(2611,16655125669509),(2613,4439367835569164935),(2615,32808217109),(2619,8883323588662437),(2621,4404720637328921),(2623,9575652813709832),(2624,4402105128591884),(2627,11686650724760081),(2628,11757019067589134),(2630,20031259221),(2634,14827767981174297),(2635,16797807241881),(2636,4159739194014737),(2640,6673179359761),(2641,16802687508),(2642,4440104917597777558),(2643,8562884265209494),(2648,34002206764),(2649,1792709247195574504580),(2650,7048441475699334),(2652,17418833472196),(2654,15146924716692),(2657,16792295131189),(2661,15490522110117),(2663,17414667448980),(2666,8175235813952648)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s31991,get4 s31991 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s31991 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (q (packedGroup 6 0x28092321048e3609a441311186a618b826b753a571097c26a09e809a57a817a1789989026c09a09742cb426a67d09ac27a09783da4ce425f0f6948505bc27a0f6948e0268f6a426909e42b9c924239e4a3d495a617a80d2917997a7b080ca83d9686280a3925a240cb279949d026cb1a2ec8bea0d98e9e63aa50a3da82d69b58dfe425909a096826a097817a05b86aa3ff880e77a86063b39c4e1da8c761048d2235890d23bf85ba0b280ca16d809a2a988722438f1d523d33a521cf6a4269dea4258ffe2c68bb20d98e9e0b5a6d68168ece0968dfe1aa86061da8562521930d09ec3da4b0a67e425909a3ff9dea09e93ea521cb162eca0160b5988a521427b4faa67e4269db62c58bb23a798ea79b8279521c3663a78ece5df876951fcf6a2c68e6a76c8dfe515547737f825a1ad5457427908e875a1e13c7cbca3c752bf2eb92bd499cb3249944372f4843550fc91a9d947a720687a53e3cbce3e354031529245062c4da0624d4b3ae8d49387c4e638753f779d9d59126c42212653efa0a978d4f3e7e25e240ff03fa0551e9c7a6882539f1329f9d0cac06e0ca4c132ea8c114e0c4b27524a572f38a5538ccbca9a244172948e3210553770bf850e7bf42fb1f284468909d420be449f5dc849e0bec2fa831429b2cf82994d7d34e27996b93a6d3e63a6404f8dca0aa70e804d4d6d44609c93a94d5cd8e28c8fd9490d1a600392413fcd65a00394910b0c2c25124f4b2eb92be3fc8d5a3d295514d1c00e52a53371ef81514cad2ce4cb532336c8dd919ce12619c85354bcd56200394412eecb767b8452344e96d10b5e86e996427b4f192f257c42670978521054c3663a78bea523a59294290964268c7e0788ffe2ee827a099a1c61d99c4e054a89a0b59fa5470cb029274fbb108a22e43e4e9b11083664704a4f3ee9105148c7b6425909e3fb8ffe4239e4a3a687661488a4d4c5d7fa3765313035a0b5293e1e282a97b2474480f2038a4e3c74bbb2928bba3c452f33fc8f4b37f8e123d28a014b3cbca7e2a67d45cc0d627aa0b50dac36a45ca1cd4b1e7a25a452bf9e2a67d4abe56678c52a799f941642652a399fa01627a80d6427903e792a0b54a7d61a4c493ce62a96154a5cc2a8ad429b1c982ee0a6811e0d54f1f3a783663c74b4f4a58b4e03693810c6c31a57b52970c280d22d3528358b940a787957149ec5ea56c52670cda8a948ec25a8d4522f0da9499457c7228de49fb2ee915d10dc43636e89f947dc00e51da4ba47d52270a3a485482e29e3dd51fb2fd97d64a588ca754519b466923947dd55e003943d47cd2f200392c53c5d4824e482b23c551e70d79549477d9da65082066e251db51f8f164e34bbf0b1835e2ef82727899e91475dda69f551d339aa025473e6524b3517f769a7c92c1c00e2c144f321084f145bc91a7f0516b36e9f21458db76663820a63c515f2f096e9454d4fe453e652520513b00394fd44ac20a652482b0858829449cbba88f44874458486448c00e52551170039391444cb260b1976543cc9e253350e300392e5436d0c633d90d700394cd432c00e51b4b0f2c395b9431c00e51750b333d96ad41bc2c62c6a0913e7cf9e41b50a330a8c3e368508b34c85763289b3941cc296439455b15698ad41bdbfa64588a66fa455b639855a631506741b906641c507f15499b941ec816206a19d41bd06e654507367c81f66d8504734c904642e506f662820266e506708381f268550535f098221599749411ceb235c4063018982140ed96266d8a666724d5735598ee662820a6d845c3378a4f1165c5961704d0b3429b4133bccee6a198ee1359b653e2c3c69a14e973a58f8a63b503730a8c2e60b84a5359e832020869696c8d6540bc54a14f4d53354902d405cb9e1dc81627174f8b3e29b61400c13e3fac0a273f4e0b0248e093f9dd2e390a15d3f8c46a1198c2e89c4e2b2dc8e293f6cb76860479f356879d3f5cf0e7614f9f3e79bee22a99113e7c89e22899193e3cb2a6e34f8b07f99f13e0c12e0fd4f7f4e480d65334f770d3832e2be4f73009801604f4f63741971a7404ea73d885ee17992c9355cea63554f6351485ea4b647e71f994bd14ec54a14e4f4f0b18fe53c3cbfe9d34f0b0bc83c93a9c21208199b93a8ccc23258d191bae45234f9d561ba4e976a3991608098b9387c0725c9419b6338711065c08225e400706580060664e0b01280e9018c0625d24d6763fa99e1d44d5762b820e6454d5335498ae07c98b9354c1fa0819951342dbb21369901165d9ea16685966874cef33b98c61369aa933bc4d21339919315c892217418b22981892d8c0b25d7418b0158c6e74890ca91a400b0128f3a3cb800a0624b5b139a491002c00a6564b533cd90652d3d2ca4dd80d65154aaf2ab949a1ed94892d1d4c22c1c7a252a4aaf1e887aa5214aa3350a859266dd8a5a6494b4af93ee03693b1236c8da06881b24d148db4bc81aa556488f5378822533480b34c9d5676485451f9ce1220a460f7559d35) (packedGroup 6 0x9b3876224489fe2c3887336197311d8c09a15c800e2eca6ce303909e40f909a76d934e2c39e6e36195ee5ab96c222e8cb11b4c00e5ab45b71cf9fd633d95b115cc3ce00743a7026800e0e9836600385710e9ddb6426934ea0996b909fe6ce591409b0f4801f0268c020078405026cef202640d71138c5d026c27e3da909e792909a76d8b1a02686d20dd87ca03583a659192b24ad826e89694a6894967a58095d20bf872a075855e16d46179c0876116dc66a0c48d0e113a24d0e9c0d60079371035c27e95188721b4827e3da909e792908e4269c92412809a2ec9ec228085b658b92a605f95de035960a8e3a5f282a962a56580c62cba3a2185a1fe58c40d7279817e48492161f283763da90ae3d482fe7bf819e392821a17a80c6035959658a880234581d66a6855e0e945b709f8f6a4269c9202686d221c9ec2280921248587ca0dd909e0079f4258c85b627695de2a9899676c9609265d09e48592120dd9f4258c89da2a98d8e7bf89969398caa162499758c81aa42b8f52425905a78e962aa1480d69d8899616b99312a9cbda792903e37f9e3a4c4962921cc27e007809a95193191b4c27e02686d2828969d1b4c27e007809a1b4a5463da909a77a9db62c68bb2584a22263a82d679ba05a280962e09695de37f8bda44d8a96363a77e58a881e6c096311b4d33a35793190e3ca525cb427f3bc838e09f94223d693dd09fc38e09f83760079efe06792c250890a642f9efa3858a02425909a2d78b563a49776294905aa22825a5028bda8cc9ee6501a91250343a7113866909fd3ea3bc838e8b5942109adc96280422709f8bb27779e29007c2260f6809a0078b1a3da909e7928269089c3da0268bfe2ec800e0078f6a425909a4169c9208983767bf819e071843a09b83a63ac96c288ca26a93f8ab65b28dfe81c9d965ae890678ea4125ab43a7003a5465b4422700783da0268225007c3da007438f02693d509ac00e589a25a597422700396263579681026c8721b4809a09a83a6085822642d8aa509ac872026800e09a838e4f8964a2c68f6a0b38e6a76c90964279de237f8fee4239e4a096a1e282a8cea0318c7618186ca7cc847aa6a95a131dc6b297986a90e3c09a30084061b48872026826a0898d8a1f5838e0858e422f79eee30e977a3ab9f4a9d1825a1608aa20f282be446426b026826a105c00e5a0426b1b4887236282fe0268bfe00382263da909e09a8c76085924e49584165ab997a32ce57256c4c773da909a7249db60d9800e2f982722128dfe207a12215ccc766b3426b1b4822621c8d8a0bf809a2ff8bb2003861e0e382167bb8eae7d2841a111841609a438f3da909a7249db64278d8a0d98bb20038be609c838e2128dfe207858a84884466b395b224ea08625096ae7f1857228f84da6e14c777ba934d30ee89e20d97a52c3c00e5b446fb74186f921cc8720dd800e0268bfe24382263da90963fba0063ac8aa60858a522f79eee4119f7e1e386061e6965e0b396221b14aa73da909e792800e852965d243c7d283348731b48226026800e3da96824269db600395ee4f98e9a3908bde6b38d863baa82a15546d3026a00509ad5b23d996ad089c00e4ff809b3bc8226026826a243942109ac6d2089873602687ce0bf9a72075827a4ad82691b4cef2089809a1b48872243d67a1cd947d21cd6022eca22a0f6969e4dca21e79b46d3026942109ec62e50442273bc809a50883da2ec95d24dc80d217a8f6608985725b896f2096827209e449f30b845e3609f4909ee332280422770ba3c6032416f7398649026c09a1f2a7020dd822609e87360f68f6a42690ae7248f521279ec251f8a0205b82fa48a932e03193da59989e605f821a06781aa831966a2b48af29708b6e2489d1a3c2416f089809a1f2827a1cd8f6a4269c927b08a021278446427908e0f68b1a4579e128559df67bf9e52189816e3988dfe2d8a4260088e7a33a97e6853449f1f287363da909a72483da9c0837688a9ec251f8a02579922a4cb941616d96667d0966909ec09a1f2937612782262eca67e426909e42b904a724908e7928f527b08a020f686d2878a0aa09e8cea031930a2c39d9e2cb95c2185a262279817e2079c7e57146d3792959e65e932e59885ea89480d209680ca8cc9665104c8026d0427b82a80c68788cea2009131089c09a1f2827a1cd83da99f909642690ae3fb8f5246192c205ba2824f7841221c940a279941605f93c60be80c6086822606781aa16885aa831940e0af8af29708c3a1b448731f283da4b091869c083767d0940e16d93da4f145b706a89da2ec817a178821d104cec2003882a16da9462d7825a4b384124f145b799f909a77a800e4498829104c4461bd974109ec09a1f2937612793de4ef847e0f692c217a88026b0425f05f89e62c58e4a32c821905bc73602687ca9c08ec2003a22a85585321578dfe20aa806459409b200827a05b809a097947e593425f05b827a0268f6a4269c921f382fe69c81d60979ec2)) (q (packedGroup 6 0x32ca0242980c905cca0272580cb0ab964628080ca05c8b022ec8b5505cc1720abca022c080ca0ab87620078bb256089db30390960789e1a59e47630ab87621ce89da18987c60bb8bb609ea20609687c678480ca0078626781a2562808b022ec8c0e43a909a37f9c921a98a2e29b908a207897a560835e43d96f10abcbb228080ca0ab8b022d5cbe630342af1d889da2808b022ec8c0e427908e0ab8b56384a0192d5c01e55142af2c08c0e4269c921ce86261f183a696282ad276ccb25a78b562764cb30328a022c08bb230389da2f9d09e4238e12068a0f68244b5f3039096078a76d2d5ca022c08bb282680c9276c9da2c3c01e56049db2768a012a9c01e38c8b5e3d249db007a6ce5554763032826b300801e92a40cb3bc826a0328a028a29dda032931a09ac26a3bc8a0203283e6987a94659141730079531032ca0203281721d889da0d79c3a42581e209f873a1f182ee09e8ef2459825aa519371276c17200792fd0abe67a459417303283e605c8ef22809c3a4279e4a4269c9242581e20d78bb20ab899609c9ec26369679265dc364f742af1f182ad209ca3e7c241733bc83e6280801e20987c605c4827280801e2ec82ae05cc1723848be64eb42af2808b021899df61c79e527319b4e303909a72483a6397a58a459a3d201e84a60ab82f63384763300801e0fd46d34229f9a719869e02243a71c7862639787c67848282283803a5c8431b27d926905cc01e05c427f70d932d032c0ca280933a3bc969e0f99c3a4269c927b093e9089c79a7e893e9087c01e55540cb3bc80ca280822609f40cb3bc80ca28083e60e98e124dc40cb3bc80ca28086561ef8319032cef2280801e03283e608740cb0079c3a4269dea9aa80ca4ea44177e893c90e9dc824dc431b0d98b0287e81537e8942245e9182054425f70d931d087e6ce4be41734d693aa7789541035c01e4bb8d5e4ae40cb0d990c1025dd4e35280d5007c00e007809a025841603283ce0dd8b3229482e62ff9256493821e7d08b1642f8eb276596ba4d7909a427891e0c6908e37f8e3a38ba01a317a30a59740cb2a984160dd801e0258b320268bfe003924e08796c242f8bde3ac9d9627690964268906416904a3ec96ae08f96ba05fa90e2078a8a09695bd025c096026800e5b29c965894097003809a032821e2a990be42b8f524269c9241281ea2c5801e0b98bb25a096ca0dd80965b091ee5ae935e05f825e067a0c60e9873e5c181725ab95ee208a086a3f9c3209680c6241a16297043a7032809a003968200780965b0837647b825e06796ba42d90be42b8f5256c83a617a96ae2cf8761097c09a00381ea4d7825e1b4a5da56c409706a89da003809a032968242d9622494924a42f90ae3d4909a4129096416801e0c2825e2658dfe3818e1a9c996ba05fa90e304a0725e1821a76388263478cba3c88095265d0be427908e2c58e81097c09a00380ca5a090b659790be42b8f52427908e2c5a01a0978dfe9c996b9105c0ca02684150e3c38e2219ca5214cd9a83c885122fc7d29c0417336281711b4cbb200395ee4919b1d0c6cbde00386d21af83191e9e7ba77b47632798a0a392949e06780c67cf8dc277b46d32cc8a8ea5c825a207a0ed16dc2e61f485731c9862609ea205110cbb272143a727a800e59795b2265847e5aea21227f984e6bb41731119f6d032c3660268bb2003857205c80ca0e9914242fa88a426923676da72a8cc43a70328172026801e08f8aa60d9a88a6b3423f2888bda20d87a625b421f026a005032c09a003924e0328572026800e1b49625032c23e2a9844200781722cf857202682e600383a65ae825a9de817e00390be42b8f52427908e2c58bb259795b217a821e7f480ca5b08cea7824443003809a2a98bb242f909a76d9e6e57b9c9216d8b1605c892e1108a223629f7638a881e84a985d08fc5b62c5801e05c8b3e15c836602682e62ec800e1c9823e0a6934e42f909a42b9db67248f5279b95ee1d89ace2799eea096a77a02280c649e949d1d8cbb224b8a2262584421d880265f6a74aa2347633628a226259dd65cc421f27685ea06a821d16dc5720d9809a8b4a6ce2c341730078762003809a2ec90be4269db6427908e16d8b1605c9622589a2d678a8b0e0969ea62a345b7003809a2a98bb242f909a76d9e6e57b909e40f908e00787622cc836622f89ea16da2d678aa88a0968b0e2f78d8a2a38a8a37f881e79a8b569dfa8aa98295ad2d5c25a56c96c25fda60922fc00e02696ad1d8c57216d86d342f909a72483667d9a2d116dc09a10e817305c809a15c801e2cc9e760a88bb200388be588876237f99aa7909d0609886b61b489ea16d4763026876122fc01e0a88b321c988be37f99aa790a06122fc09a0079e761d8e0162c3417302681722a9800e0268bb24708c0e4269db679b95ee427903e00783661d890f609696ae4a288be37fa5aa56c4763003809a1d896b92a9c00e02685724d3499717a9e811d8c09a00391c224b8442) (packedGroup 6 0x45286f64f5a32a41b909606781e20d18c721719fe6753a3ed1bdcdca1624567016827e159a4f2271a589159dd2e300801e0fd8c620d787622a4914a9d18ace2b48afe2cb8b6e8d18716996852e907927242581e215985ba8fb85c628b861334293bd171d3d647f963116ecdc690ea42292345673259bd1105c79a1f1826b0d782690b2ddb60b242bf9c08582162852a14b844a31798ce075427f0d7805a1d8821e08883960f9a67e42581e20afa04609f92ce10543971ce82a29388b32189a2562ed808a1a895b614c97b90afc35e4ca95e5088c21e1ce87620a8805a0e582be08845631db85790afc3e699f909e423909607887620a8a5aa37f835e09f81a283da879088c762016821e0a8873a0e583e60d782be1e6a67e42581e208883a90afc762016821e0a8873a0e58a522cc83e61278e36391a67e42581e2807858e966a67e427908e42581e237f82be0cba4a6158959e71c912e39d98062348f75158c0c699f90ae3d4858e938a4a2116a8ee14a852e15d8046317a8d68a88cd237689c24cb959e17aa1f50afcb160d7801e85883560afa87a871819e600913233a8dd63708e7a26ea29a8769669127e4a20a88b327c799aa1ad86aa2dc8812116825e5f682d50e5c7c6189a7c205342271ad82261aa4223068827d087c22208782670d78265088c8020878222300801e0d79e5a2eca32a4269db641b819e0fd84160ab80c60e544171f095e50e5db420e58566154856e6a49b166eda23a90742230078c020fd821e0168bb208880c60ab422341b819e0d1835e796879a9c0a4d209682222eca32a42581e241b835e79691fe1f085c616a966a2d09ac1088c446616a7c21bd8dca340863608842d79c0a8c90abcb1a0b18f1a8ca426b79682679e18995097c68641d8a91089c6865fa421f0078c020fd805a99f909a1d8871e1f186261c19e129c0815279e8532424903611b9f8641086a1054c7c61c7a70205385328a18dba95c414f1898706053802e972414f784852e14a862603880d61a886a60a982963919219035de1214a9cc69c0845a11798ce6b8408f1c787c61899e06784a7028958a328979e7a25b8532739a425016c05a2c3814e0f9808e01680d65bc8e864dc414f023805a29b408f5a7805b0168152053801e8b59531016c1523a7836605380d60078b1680592be99f82d637f8d4e425909a0968ffe76da266023805a1ce86aa18183e61da856282f92e9016cc022c582d699f909a76da2660168bea2ec9096203825a8058e023838dfe3a792be007821e250893224f8f1e61c986620083f628fa061087c36600791ba4e9826654e408f0548e9e4afa67e4269db689983664258ffe8058dfe2c582d60968cbe181876a1589c4e1c78d4e007a0be0234153087814f054830a089814e1d88a62007825e99fa2d69e894d231f425f1d8830a29886ba79941530548226053801e10541531ae82262c5a2d61ef8151089c7620978b32035968a0f98225097c14e32c42271109339053c14e089830a1d88a624b1a67d089c226053835e2ec8b1699f909607883e62d7825d089c14e0c286560d780d61ae83e609a82aea22915a45582250abc6ba0c2865649d927e089426b1d8814e0a88b3202280c60f980d65a2a67e42b8f524ce89e605fa12d089cb164cd414f05387be0e8414f007814e4fa82ae7e8414f09a90be426941642581e20078c021c7822669c85ba4fa9fa28278806023819e184849e0fd8a1a4339fe626d8af2247814d201c8065a345bb1c79a724fa923257a91fe5a38dba1278daa36b8c5e7d2862e111a58909ac0d65a2414f09e8c5d035c5ba5a785ba05380d61d88bda09a835e42f9efa4b3909686c95ea5a38d8e9df426b16e826a58445bb22b814d105e2d69e894d2105414f0079556007958216e814e1d845bb09a80d61d88bda00791368b595264a8939909ac26a5a785ba22bda8203545bb2c3826b09a87622f69f1e37f80d62ec88ae80585ba035826a1d890be427903e22b8b162cc8bda0a88a8a207808a03189d227a88b22ad95e1274c26a1d882a22f69f1e37fa332805968522bc7620a88bda2cc8a8a207a3327c78dfe007a01655390be27a909a42788ae76d8cf62a995024f6951509ac26a03545bb2c58b5d035c5ba03583e64ce45bb1d880d62cc8b162f983e64dc414f2cc8b162f940d705380d6087933a7e890be42581e282787621e68bda30e85d216e85aa4fb9b0d053d3ea035ccba3da9096078a1ce2c38cba3da9096078a1ce1d88b1632e82d60968bda8058dfe3a792be353a77e2fa8f6a42591364279e4a4238d5e24b801e05386063448d1e20086aa035952254a8a3218889d26124d1f54988021aa4d13181953232fc71e1aa4cbb5088b161d88a6232e92c69644cbb00793ad053cb160b583662ec90be4269db60e5805a4258ffe8058e0e3a792be1da814e1589cf132cd3ea95196112f9c2d675ba5092d5c56e6d84a6f344942128bd2063da47633bc817100ac02a32f42af8aa964d))) (q (q (packedGroup 6 0x4cb87c24bf40cb03588020af844609a80ca0bf87ce09e9a7295c876a0e1cdd245a40cb14380ca01682fb26683a109ac50e03280d60af805a6098446200936e32f83863e4a1e655f40cb0af80d620080ca0f487ca09a9e5277d9e121579efe123852a07682d230d802220486090b4c7ca200855e9c0844622c426b0af80d6032850e026a27e20082fa03182d20f4837611196764aa941e159826a0b3a0aa37f8d023d797f21418fee874456759d9d9a50740cb0af80d620080ca1f186267949a7278483f6830848e14a8592a5940cb0fd80d614382be159861611188020b4858e032461711188021d8858f0a8856315886a1032d7420968a0259d9ec6032a31a41a45670af80d612780d60af850e05c8a0211188020b4974209683366168cea185449f16388022948b321278e4638d85666168cb604188070cba33d185cbca3849ec629c906a2ae8e6a078953e84493250afc50e2f9850e0af809a05d42bf035861614383f605d88021f187628a38592201829e0af8eb639b9d1e0b54593205881a03b9a9697042bf0bb81d669c9d4e16482bd201cb328a3a60a120a7a60468b720b54747201874620391491d1cb328a382ee07588061138222159848e309a7a5185c50e05d850e00783f6185960a4c6801ea509531185c7623d68b324cb844200790be7be9546599909686c8d8e2f6a77e59a450f53e86160358746143499395e844620087c6189a15677da7c237f825a43a8a020a88532038a42639182a603b860b15997e6182474795e844620092e646c874652a8f5651282fe1f3827a22cc76a95c4747200862614ca7c2a468a01185d4fa185850e03586cf20094961b39391185d4fa0f492e6512949694a88b1143d4fa186880229e850e1f380d60bf81d6157837646c8615143d4fa1d1850d186cb6652a450f4b9861a14347471d183f651280d620087c64b982ee075a57a46c94820688e16201880e452809653981de26499fe68948070bb8806394a28e274851604681060cd82d62dc8481274cd0e393a94a15948074529a4e0cd88051d1ca7a53e46cf2c9a67e39a909e8859455186cf5652a42239c0844e1128745035c0d65748ef618680d627480d634480d61b383f618688021f1873a573930a542876208890be2cc95964268442385977648e95c11b3cef6035959e035861a1b389d302695cd1b3c0d618695ce4c2a942542461b035945d143d442511942a8b59431104c35e2c340d73bd80d509ac7ca9c09cae19a86368c740d735780d6026880209a9b41035c412035982653a826b17a936d035c80209a87c60fd84121ce82ee35781761638bb66b880d63608589104c26a0fd880210486ce4bf441335790be427908e1d88b320bb84122c5805a1f1880269c92b64dc81a217aa09267b8aba1439ff25b84413357805a1f188021d8814e10490be427908e0e88b1617a85aa4c68c3a824426b357826a0168802186426b357880209a861b89f9676348a8924bd85ea1ff9b4509acd5e0fd87fe1d8880242f8b16427908e186826a17a932d09acb322949fd209a8cea60d972a966461b1ff90be427908e2c587622cc8a52200981e966826a5518b16274861909adfd28068cea37f826a44b4d5f20086ce4b947a720087c61ce814e18980d63978a01143c8021f1873a14381de9fc8a0a1e1a5ba1e94d2396f957d347c05a2d748af39a88ad344d45e01695cd32fc05a5a6426b127826932ed45e05c95cd32cce6a3fd4c7f55e87625114c73244a5c1032d58255f80ca5124c3b385a0f52f9c05a05d4b678b594812d7d4961ed94a901fc07e1be4b431a4a7452c3cb267154aa72578589086c0d20864a7b5258f5a5204a6f4eb95468bf9531276e27ea249675274cbb2088891d265d3ae2e3953124ce30650848d360d8b65186d0be427908e42581e22ec8b1624788d22aea87a186a1c5234cb163a08e16234491f2769371234d31a3fe960922ce67e53f441701b883109acb32105826922bc47e1b2465b6a9865a6e646f753e94963d694fd184c01e1848b1a0078bb2303909e423861209ba2327788aba4719541184cd924ea441774ba5b294c8a8a006a40e7b2426b2cc9d2e20b8a927b2829e5ff9c29099c05a105827e0998c02007805a0fd826a09f87621bd8612203858a203a57e9c08d82372a4e69cc8515203e702113844a27185c286595fa1c346139c0914a184876a16248071458d0e159476b37295ca7534613452a702113844a1849086a0898ce0758669184c44e45286120af46f70d1819e41b9185184cd8e15da3469d145679c08dd63708dca3409f22317866a72b852e802426b016841609f8566099c35e099826a28b85c71f09609159c05a09f8566171a5b21da45c747a8c0200783f69c0876245285c61bd8c728a1858a3749d4e201a3da184a05241b480739c90862cb887a23b8a7a01fa34e95d45c774b807a0aa883218e8b724ab4567016827e15985c61dac73a8d885891cec63e96245c7300801e0fda7022ec9a4e) (packedGroup 6 0x6d084d213384b66ec99026b58dca3339ba29a9920e0b642cb30082ca1cb83f50b2c0ca045946e1f1822330083f60bba94e2cc8ec2088a35209682ca18a41173b0861a3b081160f48416119872a153446703287c61d6846611a801230a84a6200897d105c1167bf80ca65ba8128ae42af056a1f272c8b9d045cec20ab872a0458416153c7467a145073b18e16520441703281162ac84161f182ae1ca8ec20bb8b320f9857ea53a4f22a4833631492e68d19d7235441170ab872a19d84161f180ca65b8c020fda57e69c8ec236e8dca8a1850614584920459d468aea83a1ce832236890863269a4e520441703284161b08c020fd87c63b087461e5854e157cab21108b72157480f2ac9b0a343897e9fb88151e5cab29a947470328ab21f1a53e005801a0c887828d18795105c6c230083f60ab872a1f180ca65ba57e69c8ec23748dba3729f2214185161248116751873aa0e8da2105854f2bf854e996473b69c8a522f68d7e35a910a72b87451b0c2ae1ca87c63b080ca0bb8b320f9a94e19d857e2aca4f22f68a920cd8c528d19d72354931a385936267246771f182ae1ca82eea538ec215ac72a0bb81d669c996e2cc8dd236e8dca8d89f22145910a04b83364d48a910abc8020ab454f42694164a042af03282ae0e69e850abc2ae135c56a6d042af19d880e20c945e4e4854e2c6a65a4279e4a1f18bae3b080ca3728d321ce8da232686c20ab97d213684d69f942af0c482ae7d4942920cc3e619d480f19d80ca0f9880e2ac875a6b9839a7988afe996a6a64269416342958a95193b5203c6760f987c6032873a203996d205ca8a2a48b76323a4e5203cec24288dca2038cee6a89381105cc9e326a6ee2dc84162a4480f3b097ed1ced96e2f68a522eb8ec23538d6a36ea2861ce8ac62bfa65a4269dea3b3a2ba3a48d711cec73a2f69a728d8910a39c880d1efcc020fd467730083f619d87c60bba94e0328b321d68ec265ba2ba372a36234c8da23278a920cd8cee0c8815a354930919dc7c669c8ec230083f60bba94e1efa17219d47bf2f687c60bba94e159996e85c8b320bb9a72294910a39ca30a1c5989e74c467719da36278e425f1a2825d1e9dce62e8479727182b91d1c63ea5387962ba8d7118ae18a7de9efa54342bb8e182b9157deca2718a9271b8831110cab272642db54695da78793c1099c05a51b422357c84424c341af0d795de28b93c5054c29e98540cb0998ef606b80ca3bd826605483da60983a1054c0ca08882da15782663bd83e60548216889941d0b6c55e09982223bd8802205862a55f967634882da8b78e6a2c98f9673b89da795825a57386c6181a7c118ac2660328ef60f9941d157cef653e826720582663bc855e08880ca0998ef20f9899605c81521da426709988d23bc805a16ec7be18a42672eb82223bd80ca20082660f987c618981527949e127818a028a99c3a4269c925be85ba8a187a5099c8d2099461728c9291099c2223bd8ef2200861609995464eba67e1d182ce76c9096542911a37f8fee096a51a22b4617512949618593911bdd45e512949685d94cd088cef6088817653e42233bc822259182222348ef220086f6007826654c46f752082233bc822201694fe3bc8222186c05a1864223234822220589963bc8932560422320588022348ef208882662e393ad088c81651288023bc8ef62eb88d2247939246b91b21bd8e168ca82ae1f1909e031908e4718a9e3988cea7478516144844a113849209e803208849973bc94fd247c9962478ef2149499724780ca3bc83e6265964642f909e7928ef20079422560826e468499703288023bc891e0f982660078995264c01e29b491f3bd94fa234945e3bc94fe520a67e4279e4a4238b162008e164e4a0f62a7831e1369b41234c3e603247bf51287be52a48b30d79fa281193c9205c3da032480f8d2a34e0bd870d1eed4961ee94491f3cbda20b476b59e95821f087691f2c8d244b443f4e4843e520476b5089fa2560474755f947e551462b52a9392a3d9449185c7c22c5921e3e5909e998a045184c1a206a9439183d1b21d892a9182d4820079641163c62a1c145672cc9d2e8e0a53220b45638e08589126c2eea538626784a4a238fa0c2126450f4b4801e4c9449f507809a4e442d34b987624db40cb3bc80c9035e2c251da085032cef616380ca1588566127850e03280d60fd89924a682d1159c0ca16380d6143849e158880292887c61899e122ed9a72794a0c2944449f16380ca127809a5c4449f0fd858e032849e158c05a5c4449f0329712035850e163844620087620a88562127450f3bd8566032850d159c5660329711159c5660fd80ca00794fd159c56603297120f480d620087c6032858e05c85921d19645159c58e05d858e15980ca0078bb22c5891e184952d163c0ca53f456703294fe05d8bb20f480ca5608b16247450f143855f01694fd143c17653d448f18385450afc10e953427b72b9d46011878a1908669032cef6032426b)) (q (packedGroup 6 0x3283a5120c4661208ef649544831839256119c00e46c443f46d800e4624417227992d100c9fe25b43a7313803a14f83410e5c5560e4c58209b435b3b78e510d0c58669f826d0c6c91674989690b6c72216342cb55587b25a042bb4049f590a7c74a144426f0ae946e09b852609b946e00395ee007829e5438ef251b800e57b815200795123d696010a7d46e00395ee05495e67a3946d09bc26e57f946e007829e547800e57b827e58042bb0a7946d0a6c29a0c6429f003a96109bd0caa03426723288e62be42275ac800e53542032f78d9507cc42289b4117246973100dce723108c3e0bb8b3279d8a5200d93f604581f21c58712080a2a2629a2ba1db8541080c2ee2948b3207c9716627958634098a507cce7233884921d0a461045c2ee2cc8a521cb811633886de1b68b7e2e0878a51941171cc80364fd8b322f7811607c820208997b65f8834223a8a89089c0364fd87329188115080d3f69188bde5ed8d8680c41f35cd95860d297b5045c73200d93f639c81160bb8b322f78a5280da2a22be8cd622281f265b958642a813a40aa03107cc0361cc8a522cc82ee8a88ede4fd8bde2948a8e0d090aa561996e411a03d00dce723108c2a0bb8b3279d8bde2948d8a00d9c662a38eea9688b7e33887121cca5b6162403736280ca31080361cc8d66162403700d80ca3628bde39c82ee79da2be160856612481d6926871100dcd8a1629e762f785662cc82ee2948ce21cc8e721c481d63628c4230f9e76160876e00d854506bc1ae07c820266941af682820e65341172cc8bde8e0a2be0a78bde0bb8b3204587322a3872e8e08ede65b81ad088c01e05d41af7e0946d054cef2026805a06b40e708d822a41ea32d026cef203987c603281520269e120889e7a2834223054809a1ca8221026c0ca0898ab2054872a02680e60f682ca58087c6099855e2bfa56653f863a2718bb259182ba3038bda426942276d826e862838a061956d089c09a53f809a054872a0b2826629480e60f680ca5808bb259194223da826e4269db60e4a18a0e2835a604818693f996e1b5956e1978dd287c877e2f68fd225b4153200809a03983da0b287c60328c02054862677da2567bc8222739822605c8a0231f938e5168ba60b18f66532882680b42231f186266d3a2567319e12032809a58080e61a886a60968dfe43a8a020238e46088415302682ca03281520b69ae67988d090b6c09a0b28152032846658042cb0f980e5099c17228082b239491d9054c15251640e70328c02039a22a09983f61f1871e1899b4e8959cc67949e1277d9e760bb8a023388b022e99c3a4269c920e986d2397426703980ca88a8c020fd80ca039809a0e5817253f40e73bc80e606bc09a53f40e70078c0203983f5054c01e56495068c193b9039c09a03284023bc87c61cb82eea5387622cc830a007809a032815215a8ab2203844293c87ce8d19c6e2a48462a06825a0cd8c269a195be66d98ae67080e6654415303287622cc875a1f1872e02681522dd8bda8d1996e372a83a36895d240d9381054c7c61cb809a1d880ca2cc875a120833665b8dca33b95d1045cb32054409b0268a023b081720458e122c08415045c1ae0268a020998e1203287c61c79e52784809a2808b022eb9c3a4269c920e9923e1898e5e0458ec205c90ea859825a4598c325ee823a88e8a3e22342672808ec205c8e124e4a70643a41af0f981173b081160268a022c081723848415045cec204583d20268a0205c80ca88a81ad045c0ca3b0809a05c946e30083f60bb809a2808e120268a020458b023b0817243a825a105871e58141af70e909a724843d045c09a2808ec205c9c3a4268e523849c9277a90ea859825a2078e12141a46e15b99c9026c0ca045809a06b82661f19e129c082ca79e8531099c0ca3b082650b2c09a032811606b871e0f683e61f1862689582261a8825a0b2942693493790b2cec2032827e54741af02680ca0b6809a0458ec20328c0209980ca0e583f5026c1ae0f6811606b80ca88a809a0f4939299f909e792903e4269dea2c5841652aa5065378dfe2f69e3a4b9917253342271e9816e95941af045822606b82ca0f985b9119db421359a9237284d26ec422704581ae0b282262c587be2cca42e0a884a609784665e44227045871e03287be0bb8b320a884a60d5822639197b9129c11606b82ca1c782a21ad8b16119cdfe105e50a52a42cb03287c6784a7020b2853279e85910b2c7c689586267319e121c78ec2032839677d8a521e986a639187be02382230888eba368996d088cd7234c996d06bc1161c78ec2032805a1f19df6189a2569c081ae2e887a6204853106bc6a61a88dfe0969a51045cec2032811606b805a51aa2d651841af045841603282220f981ae51b422304580ca51b82ca1ca811610587c6032822106bd0be4269db618a81ae577826e4e542cb045841603295860b29ae67988802342441703282db026946d0b2c1160b28802032946e03283e65619a92) (packedGroup 6 0x339821d03fc0fe2f88bd224b8d6506dc0ca3be40ff03f81b6006853e0c68c522768b922459d2e0e5a85a0f19d390c6c0fe06d801a14f836e29781c628c8bfe1da846e0c68c2a325932114fcca211b872906dca3210681be06d80460208d6225c40ff06d81be28c841a35880fe011808225c40ff1068d6228c80fe3768d02325853e06d81be00684760f18d3914fc1be06d8d62111845210680460db8bfe29782ae0e540ff35880fe1118223203839503fcda635881b606f841a25a890634d80ca11282f23448d023368cd20f180fe0f783ce1448efa1d2871a15a822253082222d181c61fa900a416898a14f94f253e93929d08609262d4fa533898a5394d1328c8d120718db134ec27a22c4d3728c89d225c496b28c8c522748969344c1b606f8d3a34d8d1135ccd720038d7700796cd35ccb4635b4d4b0f78d4935bdb5a66c85526c84d6705c8ef9358c3de0f68d5f3618ef9344cbfe8be841a3448045352c3da3be4d2336e8ce5344c08225b4c6f31b88a64e74cef9bb871d32fd73a08e46cf774a165152c54a1b3467715298a109bc67609b4cb71529df91abc54a1ab42af15282ad19cc54a19c4c7f1529f0d080c20209b47a715287a5158c56209b4023008826d185c61609b449b126826d110c54a110407f01f826d31de7fe09b427b09e826d318e57a09b4c5f8b3826d025c09609b4853214826d314e25e09b416f152816d2a9caa609b42d70b5826d053c14e09b40cb032826d313cc7609b46fb1be826d243c54a2434c3b95c826d30dd35609b4bb745b826d2ebc54a3f84ba715290352e8c54a4114b8315297b92ddc54a50f457f152857d2d9cd4a09b4b0fa6a826d186c61a09b46bf1af826d0a0c28209b460f183826d0c8c54a0c84b031529b392bfdfc209b4adf1529ae52b1cc6209b4ab31529b712a4c54a6e54a7b152a99529cc54a35c4a6f9a7826d299c54a9604a47152913d28bca4609b4593164826d289c54a7984a0f152a811276e89e09b49d31528ab1265c54a87b4993848826d25fc54a4cc4947152a84924cc54aa0a456b15a826d247c54a87c48eb9bd826d239c54a8ab48d3152a27522ce7b209b48af734826d20cc54a94f4827152a5ad206c54a42e481715297bd204c54a8ee480f152a0b90e6c54a0e647cb152a1251f1c54a8ac47bf8af826d1e7c54a7e147971529d711dac54a739475b1529ce11d1c54a42447431529d151cec54a72c427f09f826d112c44a09b445b116826d11dc54a11d457715d826d14bc52e09b4447111826d11ac54a11a446f152846d14dc54a14d472f35b826d1cacd8e09b471f1528da1162c58a09b444f113826d1c5cd8209b445f117826d15ec57a09b452b14a826d1c4d85e09b46d7367826d1b4c2fe80d46c3032826e2a486c11b3cba211046c319b8a011add80e91b903a1549a3e2999b2519dc4461c886a119be46e40e856e6989bf22999c1107ccd3e087402300881f1126c022126427b0088279025c022025438f008838d19ac0228e542d700882d5197c0223ee44f300884f118ec0223f5419b008819918ac0223c3461f0088f09186c02219a40bf00880bd04cc02204c460f00895f9171c02244240ff00880fd16ec02265545930089d4d163c02285f4587008a6010bcc0220bc45830088a0d15ac02219b455f008a855155c0229ee454f0089e71150c0229d7453f0088a2514cc0226334507008a3f5135c02275144d30089fed044c02204444b70089f01127c0227c143a30089cad0dac02243e427f0088d75087c0223174047008804505cc4a6023c08e3bd971253f801e0f981521da408f3bd817253e85260f683e63bd941e55f94fa8898a020f98ef650780ca09b836a5a6808e96f83a105ccef60f981724e4849e05493ae4f7821e3d693d505ccbea054827e13484b605c8f6a007909642795464239e4a767a1e255a8cf6188950a1cd983d134c3e6054899212dc3da512427f0f981522eba32a42581e209f8a7a95185c622c427f2eba32a4279e4a0f9815209f9496636a04e0968a028cc94ce3d986ce51744a73bd83e650296ee53796f2951801e58b827e55c44939238dd9120c342162853d119c0ca65c443f0088aea2b780ae7519cce01143a712c87c90e1da3a0e183a5100cbda8d88a950e1c6620e143a7690995d026d80202695cd0e1d99a6cf4347362826d03bc422106a57a8ae826d013cb728c84043008842288b403b75fa5a237d8ee900bc2ce013402301080220d791b1008c0223bb802e3bc92422c5803a2ea80423039096078834606783aa1ec9255010c02e18780223bc843d00ec0223bc9896466402f00b84820088c4e00e8546251859100bc3860e54023119925603b8022032826e3138c36368802e4a691a61e7926d00bc482204a9960e940232c58022010803a00b815210091aa488801e7a291c9100c49246c40ef12080ee204881a100449312080ee204881a12484032f68401124c01e032826e0088c4e30d8da2124847609f879e46f4493)))) (q (q (q (packedGroup 6 0x2da0d2a16a4ce96e8c962fd8422a19807e7ec81f200896e63318b86307863901fcb361558d8a463405f2848bf610887e20848362056807e01781d296ea4ce02d80ae834902e091840a370858a5b98b861208b363458a062318556a1f918e0fc8de2a4b44830d8807e0178a12056821210287e237096e62e58b922e1824607480b6834902e1628c96a1680ae9a18eee96e8312067800e2fd84820088d028a88ea62ce86e1120e4ce1be83121f89fb213e8446120914a1f78d7d120c9c6170988d102cc1a0d8815a084807e017a5ba932824628481d202da0d2a16902e1f88eee93383120038bf6108858a37686fa36b89a6102844611380960e88a5a40584824b891ce47c448317b9161102c00e1f88ea64368409091c3620568a12084807e01781d202da0d240ba68696e800e15d8dca1ac407f0d8815a2848bd22448afe0c8a029017c3ea091805e372858a3bb807e08483120d8819e003848239484f212884fa3c544a343185e61b844830848362128805e0918c1e372858a325815a2fd842230e845a346a02216388822978afa14c87f5091c362056832240b805e128996e92284fa7a1407f01784a20d882121f88a123bb8dca01f868229e996d01fcb2a2f38dde5db815a1088562162858e1bea07681f8f8e13a89c617091460918242358a196623405f0d881c20568a12108807e0178bce2ca8eee2a298e208a84b6358a55e40b851a120a3ee1588caa26984d6150451b0d8815a2848eee957902e86a82120c4800e1f8842215d8716243a3661e883a22e589a2781a00271a86fe1ac405f0d8815a284805e2038322376405f08483120d8819e1f8851a108805e15da3ee369a45236b8eee08a83ea4458a2e9f58f9a3f085d617685e611e90c62c385120258e524528749017c07e084836228483ea0c4819e01786e300393921fc91d628b405f08a83121f885e64318516142a446017407f12883627418682317807e1628b2a9844683741815a0c8996d01fc4a27418362084831200387e2284842201f86fa1ef858a01d8716984a04a2f3976e24389a22ae8e3616486e278186261a0a06e1bd46e31f7876e8c286e29094abb2e58b9200387e22fd87a28d98afa781a0021bf86e214290aa974944d243e40a1648e36223800e28ba4ba53f488f0039481128c362070815a08487e2108878640ba85a08a87862cda4ca2818c921558cfe12880821fbcdca16244a309e84a21f746b314290aa51744f300387e247d94ed0d8c51a0848362284891e26d831236987e20b085de0038a121fb900a3efa7d24b983ea4e486b244443633bb821200387e228484f22bc8aee22188760b094fe21483622448afd0d8c00e53384220d8890e4b983ea4e49f1a52a852a2238aba53c488f533888e38490824789dc6096a2e6336945d2aec4b647e8239243c5ee06889e267d485300387e245382c11fdc00e1bd4767112858913cc2122848eee26e8dba0c4800e1f884f20c28a2e0fc876630e91511d9c2c6003945e7cd90127929d761acc0c608e44f30848a125d589ba36e800e1f882c24e483620fa92e617b81a267d99fa24f99490c4c7e21ec82c1084ceee0f583de00392e644e82122c186b20bf8a122c186b2755a40a003851a108939252a8e9e7af900a40390123ff9dea79287669aa8b4a53c9e0ea1c8dfe09698e20c484f23df46b317b800e8b9939252594aa2c98e668918dfe3f7a8de53c421344e87561218a121089efe0bf815a07382122948b2a04c85ee00393925208b263858ed21fd8e622ae90128039e4a3df9d7504cc55e3918131084c2123849efe07387d20dd800e10893929939082520825a24386268ed8cda14b9eca78180425178542902845a21490de1ac83623448c8e3299dc65f994cd084c00e53c41ef07b8211322cd32322871d362c3f2360ce36a4b405f66c9bd66a9805e6f64d7f66899066f18f026f04d6709486a9299ca6615d471b11d88321c64d631089d56717854626d89ae93aa55e02d84b65f54d4b05688d21f24d3b1b589711e4c4d61e44d132b3a7c5330d746606985107cccc207c4adf13d8add336c62609b4a2f1f882c1279c6261c986a1262d65a007948925ac1e24258f9a417a5422a6a071241cdf63af47eb0cd84051edd3664cf88224d046d32ff86d11e8c3461ed440b23d9b826659b7e3c098f9017c20e0178c8624e840a3e98fae0038f3a00141ff5ba936627989ce5bd41ef07f81ed084e7de08491290b2c2ca1e8a4951edcde28d845870ce83f915add26327871d099d6463da909a5058171095c25601141ef6a3a7de07b999106dc7b659f41176b69a061689b4503fc56a03f83de06d40ff28c856a1ca8e2a03f823a1fa89da1068bfe2f881165cc82f22e189162419d2e7bb8eea28b9d021618cd2099490715a8c3610680fe28c87ea1ca8116187823a27680e604a84fe740902a4808396a07a06915ac0fe28c8d4a361823a9a98e2a274876a7bb85691fac07208e471b3258dd915ac12a740431b) (packedGroup 6 0xe58d6e1e0878e20c8dba1a286262e4980e25b881e102882a0e287e609c93fd102c5fa32042db3bb814a3bd83d607281ea28a8d5613d8e1e02780c60e683b60f1823e2f4880e010871a8ed82da74e825a2e4896e207838a17e9b410e2c82a4ff838a52287e6766438b05e838a72388490e6c14a0f18ef628a8d5613f839a056880e299928d0e6cd6e2d1817a5009989072c1ca0a9c1ea7ee424701c8d5508fc1ca07a9fba2948bd22fd823e2e78916091a2ba29e8fd20e542472948bf629c423f07a8a2a05283d62f48b9225b88368428d55072c14a0f581ea2f48a2a24481ce072896e20da11635541cb05281ca08f89122f48a2a80a896e0c8883e740a2b908fc9122f48a2a08fa179052c14a24481ea0918afe28a803e08f89129028bd280a896e8ae9d0215f8d8203b85c508fc87610d418f1958525052c18e0528eee3bd96d1063ceee44e814b07a81de052800e18485ee67c414b07a8ef6236818e07782a60b094c23bd8eee0d7924e08f96ca2c28e123db814a58996ca772825a22b95b217a99f10a9cef65ab8ef607a88da5b081de28a89d6685418f3bd81ea0fc414b17899f1050c9da74088e9034c00e28a945e05080d20f7831208e85e606786e1034c1420039392034945d050c00e4e4945e06394ce0508bd2052872a58e88ea3078a86740418f031800e4e4945e28a814a063872a83c9d6227d94e60a98a2e0c49c590a9c00e52a83de7bf84864b9418f0038eee53f87564e4826205282a606340d300392e6034800e4b985fe63b42a72c1800e1f894aa7cd9f1a40382c277a82a69aa81429b794f10a9c0fe23a418f43185e66d0414b003945e0a985f20038a2a24b8c026d89a8610c996e8ae998a36e9b6e283906667c814a261818e2d489ed0a9ca2a01c82971da853e25c42630a98296098944e3bd875251c85f26d042630a582a60988ef61d49a9210b945d0e3da4e5f58e510a9c26228a8eee032872a1d489720a982ef10e94810a9c2a63f18ca6744a5d10a9da4ea6182b2092a35d0a5cc0205d426328a9d2e098872a25c426374b839a25c40df0378949069c77e069421309892e502bceee02b41f75ba89e25a941f35ad89e25aa40af01f8e520178ef600f83d60ac80ad01fc03e2848bf61088a522f38b2a3bb83d607ca0d201f81f60bf8afa02f8e6e9bb8a56421902e16285c232b98e107dcc020178eee00f8ef6284807e07d81f28348b2a0f58a522fd874a8da81ae073a3caa1683be0f181322be878a36b8ded07dc5264b6413326b89ba0f19e0501fca1207ca0d22ca8bce00f807e0f58ef6294805e2fd842208481f605681ce8f2a85a0ab83be0f184b6157854204c8afa781a3b65f58e368cf868a75a866a8eb884601d8b0e4d3829642c98d10a5d45256a95ae62a93b107dca1226e8dae1ba9efe07d42132848b2a2f3842256d8e460a582a6638866a32b821226e41f701f8a120f58bce3bd8a520178bf610882ee2ac86ea0848376111845e1d383a290f934e06bc1ae66199ee07d9b490bbcb2a2948bf626e98760ef8afa7fd81ce15742132ac8dba16241f32ca8bce00f807e28483d63bd8eee01784222bc8aee221887622082122e4891e35189a22489d568319efe1db84ae07c84b637e95b608741f33008b221d281f20bb929e51c41f314481f214042ef300838e3e3a986601840a1499451084c8822218af22ca8bce00f8a122948bf610882120bb83761dc8b9e0f283a226aa6ee377928d102ccf6634438f14994ad0bbc5467178d428f389b5084c8762218af200f807e28483d62f38b2a2948bf6108801600c815a81d865e27c90861dc8dba204a07e162407f2848bce108891225ba406902884e01f838e35083a214e8bb6151407f284891290284225d5a0d22a4815a073a85a0f1827900fc03e01f888610d407f284891267989b636e959900fc05e3bd803e5b2805e3bd94c23bd82c23bd805e4d38ef601796ba284817e068807e08499b901fca12017807e3bd82460bb8a522ce8bf6108a4ca5c197e6210a00e042987a56c80be679994611f965d0eacde29f3403f3bd8eee01796d22c28a620918b3a3bd8eee01f805e28489fa38482c253096ba4d381a2415835e05f962600fa90209696820bb840a41a81e280783aa597879a15c440b3848b0a29a990a20797e65ab42ef0b0934e06896ba0bb832e0ba87de597a4ca67987c20849a210d8c09e01042473bd83f101fcef601f40af5b494c25b2a1ba589407f3bb807e02b87ed084c9e25ab41d36de9c221699af902bcc8a65b407f3bb805e284807e24788162a4888621d9d0629e99e626d8e9636d93424d287b63569bf101fc21205681d202b807d084ceee0178a12300842207c821201c8dc200ac8e200a89f1084c05e2848e964d341f334584fe111852652c94ae4b681eea13407f3bb8a12108815a074a5ba02da0d2a16807e8698d0213e844602581f229681d202da4ce96e8c962fd863a170976e60c83560fc41f32ce83f101fca1205681d2)) (q (packedGroup 6 0x793f90d9c6820d991e51a0d22e50d466b1338fa5198d48a5269c4a50d447f11f948918ec162735461b38e8e2e00d821d184dc6600e460b01ca1b517ee5d21a8826517cc03639545eb3b58ebd176d6c24d389ce5ae45d71a98265128e3d688144636969a5e24e996100bcb161ea802d0adc10601140630ad80621188a528578b862da89d231d42b711880821288a5229786920ad458b034a15d128c462162876a128458b16285d61188a5285785da3458511176cb862da88de25d458b1758462294a15e2e18b6a31d8ad62b684661628d2234945d729484628578ad62b084ea1399db9128ca52128458f1898819162c4621da84663418d2515fc3f228e83f9128e15e2e18b6a31d446311884a21a4984115ec3463ba44a75d28c7a60844a30188463128807211888322b78cc1118ca5a294846232a8e55118c4a201c846295a84f6610446333e8b6a03284a201c841a2e28a5229783963ba84a6042804614a8461129c0ca2b58ac2128997e23b823684644a312880ca12944a32b08ad612888f9129cac22b588f223e8dce2b08ad623e877633e8b8a2948b6a0e58eea1298463624961e2978a5a1938461129ca5a3258cfe00844a33458a25118c4622234467602974a1549821118d79e624866260e43ef20680c90e1db2e1549b65061c38668e81861549b55061c38666b41830618d4e119857a3bc80ca1ab8282328871e34a81820fb83e620084a61ff8dd253f80ca0a0857224e8462020885e1e1857e2c994fa05489ca9e384a2528457f4e289ca4e14187353846615e8ef203286ae0a08ca21c78d2a06181831ff8181118db5e0b7c5526c9418303284620a08ef606081522c58802128a78e4b541830b794d606092dd15ecdba11999c6660859a66244a303287828d19da227186868198a0285786b5118c4a211894d9119cd321198ca215dc0ca20080cf033999d15cdb2a41f9b61061c186129455f1ad8a01156c4d60558506359838114dc2a2a5e45273bc808d140c9462e744f301e846d128c46206092e1126ce529398c32295448724787720e944831aba52511dcd32328871d0e9c91e24c9d9214d42ef2239471099c2ee3bd82650b6cd320b642670e9826612182ee032847627485021e0a3461d0849a120882e128447709982810e9c2ee3bc84f1099c2ee20082ee03283a6274849a1218bae1468266239847630a8c2e343902e00984ae1448336032866e1a386c1099c2ee03283a60998bae126860a12181ea0048016933811a40b8e9630f84ae3e1451b0c88016a0645031ff82ed0e9c49a12182ee03284821288a522cc80de627832237280260e99596890880645d44f30bb8be652044a30bb8762520449b182a4aa09944870bb8ef60bb8152120426709982ed120c17651e42674c68ef252081760f980ca09993d500bc2ce00387f2399900a404901a3fb908e7929e2e1b18e8a9968c6a00b43af24289ca1ec81b225a83ae8ff8ab69f6443b2c49fad10dc72612644330c494c110bdad20d040570158c6d102c1269ae439b1e9844105bc16e31f438b2dd80c9069cdf6069431f1cb8b650b6d02e03242838ae8579098c42637a821d082c7220a0400b0828009097e702186423f35ea7d5022c2a23608bce2cea07e499a5961a8808aa3341cb0e8892608740df65b8589034c0d23bb8ef614840d303481ca08f80de3bd94c256c8bca09783de559425f5308b260c28bd29be8bbe096882a8cc8b2a2a196ad037c0d2037825d08fc0d2037823e097cef64d341d736e8dca171a11e2bc81d508fc0d23bd94c22f281ca2c9830a0f782c29be8bbe08f825a9c3882908fcc023bb8bd23bd80d205294c22f281ca2c9830a28a82c69be8bbe096882a8cc8b2a5ab823e4239e4aa4a8a9e0c7965e22a87225b1423f2f2924e3e5911e827a2de8168ec63b2819e1e696823538e9208e9cfa74e80e5034c1ca0c28eee08f80d209787e2148831221485de6d0a3266d6425f0f7800e03792e508fc0de438872a1f881ca0c28eee0f785220348c3a21441cb3bd81ca00380de08f83ea4b9423f3bd9116072c0de4ff83ea4d3414b14994c1037c0de28a9065037c14a07a8bd228a83be0ed80de1ca8bb60728c621d9823e2cd8d160af93d20118a5ea218dae718a00e7b9883a02f8ded08fc14a0f180de07288ea1118bd228a88b2113872a1d98eee05283d607a8a2a566a8862bf89727818862271a35d072c14a0378a2a0f5872a072a0f275841cb0378afe2458a2a1ca8e2a05283d60988bb60f188ea106823e0979e0674e8636072425f037872a2bf89162ed85460e4423f037814a0f582620f188ea1178afe2e1872a28a89720ef8bf67408b2a0979c7a7818392914928d072ca2a2cd855683640df05283b63bd83d62f48a2a08f81ca0b69d620a580de8ae838a1088c3e3128d324f3438b1e5a2b9037e17a40c89160e281ea037800e2d3438b40b85590b6c2da65b8a0e8ae42db0e6814a07283b60f1823e3bb8ef60f58bd228a8d5603182da) (packedGroup 6 0x35b423306080ca08c84e635592e5016c0ca2068dba0608d6a328841a02387fe200805908ccca214f8b821da860a0918d0a3e79305016c0ca35b84665d3805a08c899a0bf87069598296506859508cd826016815208c42b7023880203285d603385f90a5c2fe26f870e39b821d08cc7ba52a402f39a802d044cd8669f811108bc65a69541fb30a8c4217c418b2228afa02e8ce5044c6d60d040eb1928b9d029cef6084409319e9e861178021001e4a20ad400300180021a1934e001800243840070019c0e3719b6a6ff820e67040076da86b2024991e6da800607e9a1a00080a61a640070019bb5029cf8a0e540076da80de00184e21ac400700180021a1930200392c9024db6a024859a6cc409302980926bd40a703780726da8002620988613980a6387a4fa2cf85b268680420b89879024db6a16785ce6f8889a686400702484b203a991e0019b6903ac0de00084b201ca55a027813a2cf98826219b6a0e580420b8987a6bd84c61b89c0502cc91e863409368685b26da404b224875d000c00202c804a04497fa12440030009bf2024991e3759c063719b6a703818a08c9a1902cc0026fc8092647804a02c9a1a03a8dd67018dc60a59b6903ac09201280b208e4003024804a044800203a9c06a288239000c00228f822d03accea012811203a9a1a90d8dd903ae052024c236024804a02981124c5409301280a6044a48d012daf6012991e1ae9b69012c04a1309b69012c002012809222480ea6fc822f74180dd03ac1ea01588a27018dd66ff404b01299c1024c09204481ea03a8f32401822e701805612f939e6fc9aae31a9d2e70486966ed422f1b89b69044c0de6da839612286c670181121389af616885a6686880e703411308b991e12283966da800233a85120449a1a08e8a3e74184161a84113203811108bc48a0e59b6a13984fe6bd85a2686880e08b8dd9122db6a122991e1399af61aec5a208a9a19122c44e1d999c26da84b200081ea12286023f28f2a6ed84b213e84e27019af61b08e09122d9c2012844e1d980ca6da84b200081ea6ed84fa1389c066bd86c2168848a68686ba1ea9eae6f846c71b19b691b8cdc21699c0d1b0c892229885e6fc46a36fc82970629c0d044c23231980dd000c0de03480fe0a581126da80021a842970a5876a9a944db4f48d1690c9cf69de828e75742970a58a3262098860e5a6a63f6841688e808237693d224d8bda0ab429703f80d20a581221a8429701c8a320a5411303f841a28c80d22768c361118e2a13686c2701a4022f69eee1a89cfa7c789c60a8a48604446c303f84da6da83962768a320348cea37686c268685a29249af51b0c09e05681e61a897aa3d844db6da99c20328a326ff81ea647a23a01280061369c0637688aa90d9af6122859e1ae87de6f844db370a8a21b0400713084da6bda8a270140030c28a326ff892e07a8d362b199c212c812264786c670188aa0008f263cb8f363f3800600386011b1cdc213a86c370386b31699af51a8c6860fe469b16b9be11a1c8026ed447703484750e2ce26700435b374838a25b40cf1a180ce1a68359033c7c603346871f1828234c8ede3748c9a1c790526278a8229fa10229c44432f79d9672287fa110971d194c4e6192cada0c6462f0348ef9108c42226b89f22218041171c2c67f245bf3788e55163c3fa03f8405157cc4230c84d21c445032b3a191125c00e53c93923d382c10dec03224783a61ce837a2e742db03282da19b442728f88f208e808201044172039025100c7ae06dcaae003801e06d89890fbc3ee64a9c162299c1d0fbc3ee64988aa70643ef22884150e1c632011438313d8b810dcc75a14042d30b48c0a1bb42d33118c05075ce2e38e821d069c38666f40e71498181023cef21ff80ca15d82d21da855e19e8182109808e18b81d5023c576157867a03282d21da8182257896624b8dca3bd8dba35a80e6009803202389069e086523108df20fb974e1a88372055a79e12b851248281720fd408f15d855e0b48dca3bd8dba03980ca060868619e8402109863617181a60238181069c18235a896625780ca25581a635b9b1616f855266741a70df80ca1da81a67229e42740806221e89963e088fd039c18235a867a032876a02084260e0863618c85c6011888a1258ce61448af604180e6027a0c60fd438306080ca2418a669e0974e3f482520e083b616542d315d8182157864a1a180ca1008a021ad82d216380c90b4c57615786860328182100864a28086b61ac86c21db855e15d86860328182100864a28086b61ac86c219e83220328a021ad8dd23bd8dca0608026005815a1b183da0f4a0c62b48af223b81363a582d11b1c92e05c9ba641982691b0c65200c8a65192cbda19246b315786360fb455f0608576032840220c96d620989d2157851b14680c9100c7c637a868a3b7a7f627484011abd0861f39bdd1a9c07220c431b2b58a5a0c646a33f485691a4c886135448b0248fb6122468f36181811a0d37e))) (q (q (packedGroup 6 0x69286da467402b105806e01c8dba1c5831628480d200a816e8838136842888626e416f0348bce2ca816e81f8b2105bc0a67cf809e79796c6667820e6d0402b01b807203b8dba1058346034802a2f3834a0cb83364999d7a5f6a7922718b96248825500ac01201b807203b8dba10587160d183160298a12034a20e00a84460998e5205d800e05b85220e294f105dca1203b807200a844605d402b04e809e00a41770048c0205d94c101bc28201780ee36e84161c5872e0d1831602980c628480d23078c1a11d806e01d9d1a5f980ae00f829610383d60a184ee1c8882a039848220881d1120c0125ae40e7004829627880e64fc9d9a59444772848476027889a8f29cca01085422e49d3a02b44772849f3e26e888604d83d600f44172848dba3bb8c1e30680ee11d84168ae447703b8a120348bf632880721a9838211d871e1198d2e1e1a0d274989b681f88860ed8482156431728480d236e8eee0c58ca2122871e34b822a26d448b0c58dba0048eee0f78a1212285220fa885208a844631689ba221a969122c01201c8eee2848bf630083ea08a8c1e31689ba2bb8ad64008446052446300483de0b0431703b8dba284828234c84161c5822a0a0805e03b8eee0f780c62849fe626d8c1e0fa8c1a0879d561189d1a0c544630048a1226d8b9226e8aee0318c0227c86420528dfa0c5441734c902e283801600c89f10fec01211893f10c5c01220a82c2004852253093fe0b18315084c01208442f300482f2361862d0bcc0120bc8b9a0348fda0378a222748cae02088627bb8ef90bcc0120348d5e0bc43736cd9d650bcc01203480de27483f61fe82f225689522e783960048cb63be42f300480de27487fa0fd808210684160348e2a0bc80fe0e583fa32f812205684da7409eee2f69f1e0a890220dc89c6921843d0bcc01203483fe38a80de27480821068416034847a7cb97327bb87c62469d020bca77a0a3447b004862d105c76a105895e03744171da841662780de4148fd1105c76a0a08e2a03481f2206440713481850fdca520189d0105ac046135852a05a43e70048d76530412704982950f8cf9e0f6c8f60a543d314c87dd0f2c12e0a5439b08ea42a0a0427376d82727de8e7d0d6c1aa7ef886d0d0c44614543279229fb23338c9608742fb7418f9d0a5d0d60a542db00487d50a5c0125ab428f004840509ac01209a800e56c426b00490c651442476d898ee2289b5d07dc8a666f41f30048eb23be41870048ef9060c012125852105cdd560e5405b15b8dd66d980de28f9d066d7805a060800e05c94c5060c012016856e3759b660378a3e7419b5e5a88173229823663b405b037892e24f805a8d0815105bc00e43c80cd039c01207c8e1207d40cf00380d253740cb0b8828e0d5409b11e8b0d023c3fa004c7fe05b8011016c94215b9b5d004c18203388023bd805a0398576061817202387827b28ef2032809a004846e2e0879e2c0874693a9132021a489004c1720048ef601680e606080ce026880215d818602387827b28ef20f980ca30b8c323258ba640b91321288f722cb839905cc1823bd824615d416f3bc892e05c8011039c3da004c01215d407b1da8a4619d866d004cef601680ca0398ef21ff807a32a89c611b80160048376234401303980ca01e8caa11b80123bd805a1ff8ef22719eca2e087c606188021da83f614d9b128589a7a32e84aa44c8d1a3759a8901ecef61ff805a01e808e7b2407b3bd80e606187fe01680ca1da807a05b99aa78c87828d583f62b48d4a0f2407b28088023bd80ca039876a01e846e328826a19b8c960cd80e63bc8d0a32e426b03980ca01e846e3288c3230b8ef20238396128902d01ec07a02386a9039c7fe3bd80e5054c1526ff40e7061805a0b68b9a023878216082fa032829636e8dd235280e6419826a6f942ff0cf8c260c98ce10bec0ca0f883d2016808e8d5878235282fa20080ca36e9e850bec3e220080e66f29b5216a9a0d039c2fa03982450bec246016808e1e081860328ef23749eca060835a35382da350902e0098b9a3528eb63a4873616082fa0f4a0c61288ad220da1163a5850e4b0a92a44792e600796364da42fb091805a023878206180ca37482da2e68d4a160906609a9a1216c94e9091c1861cd82450b6c1861cd80ca016808e1e2837e1e083227a1408f061867a02382477a180c9061cef2091818628080ca2748e5a9ce86b6146866d061c0ca3bc82660918a0227482962098832005880239480ca0b68185091c2460a5c0ca2009e85091cef203289d201681822098bda2a589c61ff835a1e0423315b8001054cb5666e405b1ff8296032805a08c8245016c05a1ff8246033815260942b766f856e6d942970168395091c05a1ff80ce3bc8d1e0be42330bf8671033c0ca1a194ea15b99b1016c0ca08c8656200808e033868e27488320168dd237280721828f9e53340cf97480cea6142331a3818203288021ff808e0ad8d6a3748dca016852608c853a1c18b5e) (packedGroup 6 0x4e4402b3ac8aa1005c01600a80dd005cc1a01b802a2848dda017801600a80e6073839603480161bc8dae36a805e0258bf691480a602b405f025801601b802a0348bf6070a3ee3bb8daa36b86f20e5805e914807e029c41a117845a135854d025c01601b802a284803f0888dd9005c132029809601b802a2848dda005841a2fd83963a584a62ac891e1dc80722bc88860da803d04cc13e025806e00a8a123768daa3bb801610680d20e5823a017902e247812204a8c1e0df8542741854a115813104fc09601b802a2848dda04f8daa00a8a120e5823a2ac902e0fa88763dc413f025806e00a8a123768daa02983963a58ab240b88766ac4097284801602583de0f59efe02982ca04f81ad0b2c0960f7802a11180ae0e5401300482c9100c0121004453004858d110c01211041b700481b510cc01219843670048365109c01211f44230048681107c0121764417004857d0bbc0120bb440f00485210ffc0121fa414b00481490fec01216143f300492f10fbc01235c422700482250f4c012910438f00484310e2c012313437b0048ff10b0c0120b0430f004830d0cdc01255943270049f290c5c0122d1406700480650c1c0127b742fb0049acd0acc0121b942af004a0010a7c012588428700487f909dc0120ff426300483f1095c012597422f00496c1083c0125af41ef00493fd06ec01252e419b00494c1064c012493418b00487d905dc01254d416f00493a104fc0121d3413700487dd02fc01258940bb00496cd028c0125a0409701b802a2848dda36a801610680be113844a02589b21a48541025c01204d801601b802a2848dda36b841a02f8096296844e0e8844a1118daa3bb80d22fd8b96248899e04f8e5245287de1e2827a37c80a23078af9028c01202880ba0ba829d04fc012106976e170826271a83d2781413700480be01ba4ca04a86660fc40bf004806e00a8a123768dae36a801610680d202f88762cda13623ba15e32b9d2e08780e218d87de78140bf01b802a2848dda00580e60fa80123bb82960348f8e09a813604f8dae36a841a2848bf601fa96a1178a160878b8618d9e061f780be3078fe904fca1208e41370048eee00380ce148a60e53c40e700a803e0e5401701b8a1200a80d22fd8dda3bb8daa36b83961ba854675588122b5888621d80160588b9e958a5a65db80e628483de0f580a604d8e95039c0d2741802a0e5805e284803e08e83ea04f844604c406f28480e601b816e029817613f8e9505dcc963468ea233289b905bc06e0398c962849fe634684fe08e406f370816e01b80e62848bf600f80ae0ed81ce0f181762e4891e755845a74e82d505dcc9690289ae3468ad60ab844505bc02a0e5406f00a8a123bb83de0398bf60e5805e01b807d04cc0120998a12034852220a82760aca64e0fe407f0048c02052406f00481ba070841a01f8c9604ca022346a48a2c0a40aa16845a2e48b96010806e18c819a800413330e8452129891e0de8421039cc96284841a00a80d21e18cfe1558d1621d8b3637089ae26e8b9624883962479d56039822a0708426281801a01b8642219849e74b40e73708a1221d89ae00a878610685560e59d5600f80ae18d813101fc4ea0c9402b3728029014c41e10681d100ac0d2284802a93282960be805101bc01296d801a11ca83219ea07a9218c4d014c1762488b922e18b6e0348a1200aa4ca05b8eee2fd828240b880a1c581d201480ae08e83ea307806e8d8a1aa7448192781406f034976e984806d014c02a07481762db8bf62e182822e4880a24880d2284a4ca05b902e0178dba0a5807e22089ba33781ee5dc85161cf80e62caa61220a80522088481039ca1222089ba0399d3a06241ef284888226e8b861899e0630780e5074d0aa1428269062ca1222089ba2fd8afa06283be0c183ea00f40e700488820f187de39ca30a1bf8ce501fc1762db8bf62e182822e4880a24880d2284802a932816e40b80ee3bb8dba16486367818c1e064823a029807e07ba6120398051064c01206440e70048bf603981930f1819239b87dd039c0120a0805e932829628480d208e89ba029803e22183d67bf882a03984ae20884ba14295ad064c0122e189a206483c62be826a1f786fe142417703b802a932829628480d290281761c585920748de65dba6123e741d3284802a932829603482fa0048dba28489b605d871626b8ad62bc8aca9028eee00aa4ca0a580d22fd8c020a09cca064826a142851621686da1b787221e282660dd820e0149e1608b818e10c40530a0805e932829628481d2014420f2078f9d064c4b243790a9014c05264e98b263d99366328cf633c8191074c282017a4ca0a58a124a181d20838cf633c88aa6de99ce6ad82063e9420f0048a1293282960a0805e4a181d26749aba6df9c2608184ce16980a609a9afe0f7851691185ae0fb41d322888a66e099d66af8206321866905dc0d2284802a932816e3bb871e32783e105bc29634c82fa0a0406f3bb82660ac838e)) (q (packedGroup 6 0xfced618e402b00980dd001c02600180dd009c0020d140070008346741a15e2cb807632b98c290583f61069a6a0e5800604a8fe611c8eea719845a41c84d20d88eee376808e2d686d206d82da045400774188ca01d8cae630a41685783f669a80064988fe604382120e581ae0d8802a0e5815a37699e691c836e90f40072cb841a0008eea9d184d200182aa090996a3348dd9001c212116844695681ad000c002037805600183827a1400700080de32a805a000c0060008819001cdd215c8282328805601c846e00f8d863bb821205483ca0a3400301a80ee01580023ac806201c80b2001802603a879201ea6f103ac37e1a98286328807211b84e603b8d320598b9e2b68dbe0c640070188ca2015807211b86a603b800600f8eee0a340b30188ca2015807211b86a603b803e3bb80b2001828d02cc0b200f805611980621a98ca20a183823ac8212000837e2e7815e06b40b301580621a98286328807211b84e63ac806a03b80020c8816202c406b015800201a4063000813d00fc03e372806101ac81604f4063018800204f803d018c03e32880ea0898eee03a806200f8ca203b80023b68ede3618a3e18288f6140823a20c846e857828605190722cb8b9e0578069051c2860ed808e2cf873e051855903ac03e374829600f8ca2015838203a82c9074c3b208840eb00f82f24d440b33288d320598dba03a403f037805a32a81d202c8a3e00f860a08e812a11b40b33bb805a07480de02c897e274a2c902cc0de205805a00081d23b587c608c839612982861a58e4285781f608e80b24978b9e0ed808e2cf8f0507dca3e074c0de08c8296741820e07481f6081405b0168395074c89e07442330bca6a5089c12a2e042230ed83ba0da41ff0a7800e8b9407b1a288e5016c00232d8ee9000cee62f78be2016a15e00081fe01e8296081889e083d9b608c9b5d081db6608c99bd01ec0020168ee607f805601e8b6e08a89c204a8b8230a8c2e82b932107fc05a07dc816015407b3b98bde2f8805a85780022708bd608481520a5828e3b88b3e01e881632588f221d81fe34584f219b407b08481520a589c2857828e2cf88f623b812e21d81fe01e9e85054c9ea2788225016cee603740033b980de07d8bd63b98ee22f78be2054805685782060168001081d36221583fe19b41533b9815107dc1f60848ee6037998a17d826a01584f67a141f73b981d3054823601541a7300818505dc3ea084416f2cf8295055d42e0038175046c2f284040070468005050c8fa0a540ff083800e5384093108816d015c0fe015800205081560248296069a6a60168dd607d99b5069c0920a581560158002050815209188a215b99b5024c05603781560af83e232580fe0e5823a02c8d1684c846a11b839605680de40b87ca5f18c4a0ed83c60248d4902cc80e02c415703f815628f815601580de1da80fe08e8d1600f415701580de0bc9d05015c1d20a081560b78ae60b7829607482b6069805608188a608842df05582bf28f80fd0adcdce055427b33f8295088d8ae15498e5081c2de66d415737280fe08e81d20a08ca2119974e03b83e202089d20819d0685785022cb9d66051822205590e614184b60578441055c1d20a08ca208183e28579d062cb84665d380fe08e85020519dee1c781567498bce061415705583b607942232dc8d2a1348ced081c2f20f841d308180fe37481d1081c0fe2838dce08e40ff084827a0e582060848d5235589fe2d880fd081c2be037839600082120888d523558dd603f82b62d88a0a08140ff03f80020888d56375805213282b5081c2967418056229820666d42bf084827b3748d55088cd560508dd200041cf2888295015d8ee0c49b65014c0523748dc627080de015821235480fe07382226dba4b217280666d6422308185a667141cf63b85a6648405707a8a3228f9d060a581ce088805616998ed015c5a66d980566d7414363b856e62b40ff6379ac60819975014c3e2014841203b823a03f814200f8dba32781d20a08082741a15e1da89d20dc8b2e144873e0af867a0c9840602387920fb41d308e8a0e00f41430f8805210480fe08e80ee09a850a32b8082741a15e8dd8b2e75982be0508dda0e5815a914975a09e4143014834606140ff09a82f2185872a0e5823a05688ea03f85120748142023840a5eaa6c1074c2f223a80fe0fda36e2f68c522de9d2a02383fa1cc9eb20eaa8c1014c3e2034805274181d1116c6962d040530f884120748c1a0fa83de034a15e32b826a0148b3623f887e2b59d663bb80162fd823a11583960798032055815e15a8b9e74984460e8a5628d24457005a475104cd5608443132299b5d0b2dbaa6eb889e6ec42236489bf62299c09073d8de6ba88a66bc41c328f829504fc28262790522e8413377fa041039cb360a540af4678511029e92a3e5a895025c0727e6987a30a828611c407f539800e08b406f03183ea0f7805e00582c208b819a07b81b2104405f005800e28b83125399c5a) (packedGroup 6 0x72c0a20724133277925a5e185b21748131046ce2a046872907de7ca09b81e209a900a9ef40f73848a4a39aa03a76691e243b80c6225881e03d886a04541eba4a82b9079c1920f641df3298121076d0964278fee42391d2822a1e1072c11e3a3811504ac1ea04a41c707a81d9070c1ea09d41bf07a828d06dc1ea09841930708211038c0e208441270498211063ca32084418b286821105fca42084417b0f7821105ac1be0844163071821103ec0fa08441570f38211025c4e6025415307ea1a9052cde617a4147000855d04fc00234e413b000899104bc0021b5412b2248139048c892218411f23f8295045c8f20a5410f2378295042c8360a54103230829503acd160a540e304a8295035c8420a540c3235829502fc10a0a540b3047829502bcb2e0a540a321f8295024c0ee087408744581ed01ed12209540734d180a101bd0b616d405b000818500ec4f613884fa014401f2e48b96497878d003c0720b0807a00380ba01e8186021805a2fe8072007800e064803a1c9873202f826a725987e2948b3202282b2004818a0a2403b0008bb2021805a0d78072007800e42f909a4279c9240f803a0848a6e0be806e067809202f9e760a6987e0a5a0864a289de035825a37f84461aa826a1898cf6004a3ea10e409342f909a724800e064808601680720079f6661f808a004818a6e9408b00d80023ac9192080831e087406f42f9096078800e01b808500ed0be42581e2021800e068a1e600e40870c3807b005805b016807d01cc05a01f801601c405b016807a069405b01680ad01ec05a00383e602e82c22c581b20c3a59242581e201be1ea00ed86e00e80a1016c06e3bb840e24b8c02007800e063826601e8296021821205f805a0f081ee61f8b3a1c982a22f3a07e2798089021c07a0a5808606c8461021c06e00397864188fa20f783ea0b0a09e07b407b01b8eee1038c0206382662428bc62fd8bee260801e0038b3628d807a06483de0b0835e0fa81ee30691fe3e48f960788272505908e61f8a52021a3dea1080a218980e202480b23988aaa7608f120798e9214a879102cc22a02c80b621e81e613581c902ccb2658f88fd024c62602483020bd860e2e48169024c0e21898a5280d83a2008879278481029618702030407b01b8a36084817e27399b901bc00e0348481007c09200783d60b0801e01b898202483ea077813608480d2003807a1f09e1a3e6905e12081aa273886e688809b28d8295024c09a02440af00380b9026c00e01e80ba19f806d01ec00e095406f01b829601e807e007800e024835e095970632c8269024c0720b0406f01b807b005807d01dc122084406f01c800e02e82560b08b127a2405b05f8359007c07600580d201b83de084807a007800e09581ee120841e01f817e06a890a024826a3bb805a05240930868f423d1905a792898e2a69f95016c00e0348482005807e242821205f8bc61078c3a353894e016904d01ec07601b83de08485e2084817a662407701b807300383e5016d08e792805a80ea83e636406f0238eee098840e2f2800e01b830e0248b8e05583f22c682ce793826639a8f6a76c825a425909e37f8fee4239e4a878a0aa33a80c6015838a1819f321b2809a09a406f0b0800e0d7806e09a8cb2095406f0348c02103800e01c82962c7829e063826601b8cea343807643b8e7a37f8e125db821501dc00e078a01e095406f0058a4201d806e01584460e6407701d806e015407701b8b0d01ccd1604a841601589022c380ad016c30a003a14a20a403f287829500ec00e1e68002300803a10d87c2095403b099818600e819a00f800242f9c96427987e4238bde1af8dfe615825500fc39e0d9840210c90be42581e2811825500ec26600e819a725987d00ec186000834600d803a3ac919208080220e4403b06180362cc8bde000834609980ee016803e37fa9722a38eea00e84d232b8f3d016d10278b90be066403f066839e42f9096078a0f6004a1c500ac002134827e3ba4007741800600a8d163f9402b0208cae630802a000857900add06001841a3ab8eaa1554007106a15e7418b2e001805a3b7802a75981d674f839500add0600a8eee00f405b857808232b98c2741802a00180020d1805901ace96018c23a084405b1068eea1348b2e7598c222cb9d6600fca3e0a3402b00180820fda15e7418cae630802a016a7462cb841a01883565f68aea0b8804600f8395018c0828579d0632b98c279d85662cb80622b891960f44063001841a0208cae0fda15e74198c279d856600aa746016839638b8b2e982806a34fa7ce018406b001841a0208cae0fda15e74198c279d856600aa746016914613883322cba60a37688c2a309ff630f83962cb8ed618e8c22952919624a9d9609d81d20ed80c1018cfaa075405b3b7a74500ae15e79d808232b98c21599d06345a15e7289e760208cae63085660208cae63083f610680020d18eea2df82fe134400701d800600a8cae8579d066309e7604b8565))))) (q (q (q (packedGroup 6 0x74b8cae0208c5603a80620039d2e32b808231583ca001840e099819a026811e05da16238580927289c01018c00e74b8cae0208c560f28006103826606684b238580ea01882266ef9ca20d540630b982220708191001c01a001400f0198062857800e2f3845a0f58176308801602482c2068a47a68240670188065003c062857800e06f8bce11696c6024c01602480ce273807d024c482273822d003c06200181860fd8cae020806285780063158092003807205e814202bca2e7c68085003c44609a80b2023800e053879a0058142017ca2e021807e7cd82c645f400f02c808e04d80ae111828609aa59a0809ada6d1800e130805d02cc17a0614093018a15e0208446a0c8cae96d9d7a019c00606140630348452019806204380d20248082111841a14f811a25d8fda24680b2489868a7cb818502ac4de2938e89018c09232b80820489f1e37f844679d80d201980c601880720a183f6207826a1038cf602a80b633d8b1e0318f7621a993d02dcb1e3988e7a05590ee43f91020789cb678b88b699f8ab602e9de60fc40ab09a8cae0208cf62c7819a0a183f604a8fea02780aa3988e7a43f910272d9e2e22ea80231c80fd019c0d20248cae020819a11182860fd841a14f806602d812203c80c2032804618e839502dc1ce0198446020853e02480623f682860fd81722e740670208cae066806602d8122111808214f81ce38a40b711182a203c83560b981c1024cbd22f88185018c0d2111808214f80b632b819a01880920a183f607083760e580fa256a66d03ee4a203e834a0d881ad03ec0fa0f1806903ec2e60dd976a1e2867a0d540b701880d206f406302d8446020806214f839614a80d2024841a03e80460c99d3903ec0b601880d205a808d02dc4460248062034818e020853e0e580fa14b8fda0a18cae0fd841a049819a928804205580b6760811e09e85ba0878df20ab40fb0208cae10681222f680fa066a4a20a880f20d8843e0d540fb0c9808e74e83be05a865d018c18e01840f3a0ca5b679040c30208cae06682ea7c782a21a58355018c446020806214f80d23f6845202482860208cae0fd841a049a4a203e81220b580460308bda0598771030c7929ed8385024ceb211e40670638119009c026061400f0038425002c00e00240530038315013c00e53c404b00394f900dc1f21e2402b0398b2a04840230348186006c02a0068d02008401b006813e04b8872085802a4a58a76213891a2de8b8603b83963769c5e3348cd618a8afa054853204d9e0500ac01a2f8812e03b8036051a7267cb802a3ab804e32b842d00dc01a04b80ee00d813e21c891607581de02080dd00dc03603a802100dcbe2006812e37680369df8db100fc4b201440370068be204ba30e042a0dd008c01a04b813e74b80dd006c01a09a803637f80d2073818e27f8cf62a7851e44080f203f401b044818e00d802204b80022f8803e25e89122e58b7a868844a32a801a0128eee06f404b03b8106011a4860a4929639588ce3788329008c1ce2f8812e052800200f897a24481023bb8cea01289162e58b7a868802200d8caa37f801a03b81c20b9806603082fe0cf8091030c00e070844a187879a2c780c20d49b4217b8141040c14a000803e012812e2f8897a24589122e58b7a868844a008803632a801a03b8c2237581c2019861e1e681020d49bb1040c1c20b98dfe03b81020bf8093075809260c8195040c00e2c780c3982a2e6a4c8141019cb96019a2f2755404b30881bd00fc002112802200d8caa27080ee254804a00f812229d80d20088dfe03081be000844a00881062f881c22ff81d28e640c30038b1e06fa60a0709aca01c80c28b98e81030c00e440910678b901e30581ba79f837900fc03e030810a04081be0708bfe0b985be2be404b00d804a073419b05b8b3204841973788abe2be4037073803609a8cf6003818e3759b6617f819900dc0d2073818e00382ee7cb8b7e2e2812e7faa726052801a2f8800200d9a4a1238aa61ab403704b82169c980ee0518be20008196113813a00a812208a80362a381bd00dc00e0c5908600d82da0ce9ba508acbe204b814a7cb8b7e2e29fea9c9848d089c4e2014415303b824e14ca40d008cbe204b8b860fd8979006c022006825273a877a052c12e0e5402300680223ac8eae0524023034802225481527658bfe070818d054c01a329a219008c226371801a04b802273680dd008cdea2f8812e00080ee38e8a8a1589d7e0929ade0aa815218680229da4227034801a37a82263958b3206f818d089c01a32a811304b80dd006cbe204b80ee051a7267cb864e1918eae0068226044802a2b28dd6371a11e11c842d089c1ce2f8812e1849e3e03b81469c9864e00681120488139050c00e066411300c811232b8139044df2e3aba726151811102fe16205040b302c80bd088caf20cb811d086c0e203a834102fc0be01142172dba145084cca22e0420f37480dd081c0a23fa811d080c00e0e341fb1e08071) (packedGroup 5 0x20780bd001c00e0be80120019b1a425905a0098132021402700480066c690ae407802601e87aa7d6807e0048c026c6909e792908e4258fee277808e2fa818a058808618891d21689781009c0060148012300808e2c580660678162003807e69d82f9001c00e0148012300808e011819200b80060198096006819e0be805a304802a369802637680de325827a00d803a087402f0048c0202380520018066058807d001c00e0048b160be807a0218baa00b87aa30385de179826a03881da03a8006079405f00382c20eb82f9004c04a05d817a0b08016021807e0048b2a2f3805e0298079017c04a050817605e82c23bb801600380860b1807e0be840e0808852975805e06c826a08f8722086401300381420128176021805205f817a0b082c6005807e0be8eee1038bf2004804e09990820968072008820297581f501cc00e0be807a07fa48203980f500ac02a1cb8395014c00e01c8052050804a2c582fa2eaa3e101cc14205e817602b4013003840e27e818261f81ee1718335003c0d20618002003812e004401f0078071022c08a01c403700d807102ac49a01c409f8ed8071025c8be01c40831d58b05014c756014406f097807101ac20a01c40677bf8071018ceb601c40470dd807100ec63e01c40231898071006c7d201c400f008800e1ca9fb62ee81ce00e80d20708bfe06f8396037842a0c1801a2f89e760118446868848e01b8b1e09a81fe0368cf602a85fe0504047006869e04e4023015820e10680223748395008c03a083881603481c206f82e601189620848d323288dbe1948021011c03a08380d206f89fe00281c20b9834e129809637182d1008c91e2ff83a6121a0ca0dd8d4a008403b063803900fde1201c403b034805a1ca801100ac52e01c40130048971008cbfe1dca0c5004c006037400f001820d002c15a02781c5001ccae020803e00e8006026803d001c00e00f8012002800674b80d2103826638580926f384f64774013004803e008800a06d8c1a32b808200a8bf6003800674b83f61068a821c285c2865a06a00e80ea08181d20118b9e057906500ec0d23154013162803d002c00e74b84b200e806200380061038266385803e05e9d2e32b808200a8bf612c83f61069bbe6d096c666785c2744a1960348c560388206640806a00284563f38792180801292e8a2d018c00e74b84ea6d09ad61698dc26ee403f00380060614023003802232b8082315800e74b80620f284fa138803d018c00e)) (q (packedGroup 3 0x3983d6306808600481ea01e9a160a9801a0029d620a084f6714401b01583d60f183b600680826f6401b0038a520398bf60078b9e018801a0718032056803e8d2908602a401b2949d820288e7204580d601b4013003800202683d602180e6005807e2fb80ce3bb840e2f085ee0138e128a480724209f12099801a019825a00881fa0a9809e0d881ca010400700085ee00380020be9f62a094003050800e00181560048b16014805e03b807e0be82c22ea910e303807a426909e42b9c92423901e9ef826a01d87320698002022804e01a8266388a4de995a50e1b3825a33a816e) (packedGroup 1 0x17b809201f81aa002a47a30899f5002c002005807e06a80ce17b800a21b90623d48f7a0f58085002c00e000801601f81aa3bb809217b809a))) (packedGroup 0 0x508006012800e0058002)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h28 h30 h60 h63 h64 h70 h78 h87 h88 h94 h120 h124 h127 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 7 0 [6,23,39] (by decide)
  have Xac:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xad:=zu 11 1 [9,3,27] (by decide)
  have Xaf:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xag:=zl 12 1 [13,14,8,4,28] (by decide)
  have Xah:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xai:=zu 19 0 [18,23,3] (by decide)
  have Xaj:=zu 6 1 [7,2,38] (by decide)
  have Xam:=zu 3 1 [1,7,11] (by decide)
  have Xan:=zu 7 0 [3,23,39] (by decide)
  have Xao:=zl 11 0 [10,9,15,3,27] (by decide)
  have Xap:=zu 17 1 [19,25,1] (by decide)
  have Xar:=zu 21 0 [20,23,5] (by decide)
  have Xat:=zu 18 1 [19,26,50] (by decide)
  have Xau:=zu 9 1 [8,11,41] (by decide)
  have Xav:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xaw:=zu 3 0 [7,11,19] (by decide)
  have Xax:=zu 19 0 [17,23,51] (by decide)
  have Xay:=zl 6 1 [7,4,2,14,22] (by decide)
  have XaB:=zu 3 1 [7,11,19] (by decide)
  have XaC:=zu 20 0 [22,28,4] (by decide)
  have XaD:=zl 11 0 [9,15,3,27,43] (by decide)
  have XaF:=zu 21 0 [20,5,53] (by decide)
  have XaI:=zl 18 1 [19,16,22,26,50] (by decide)
  have XaJ:=zu 6 0 [7,14,22] (by decide)
  have XaK:=zu 9 1 [11,25,41] (by decide)
  have XaL:=zl 14 0 [15,12,10,6,46] (by decide)
  have XaM:=zu 19 1 [18,17,27] (by decide)
  have XaN:=zl 6 1 [7,2,14,22,38] (by decide)
  have XaQ:=zl 3 1 [2,1,7,11,19] (by decide)
  have XaS:=zl 17 1 [16,19,25,1,49] (by decide)
  have XaT:=zu 21 0 [17,5,53] (by decide)
  have XaU:=zu 9 0 [11,13,41] (by decide)
  have XaX:=zs 19 (by decide)
  have XaY:=zu 6 0 [14,22,38] (by decide)
  have XaZ:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xba:=zu 7 0 [6,5,23] (by decide)
  have Xbc:=zu 7 0 [5,3,23] (by decide)
  have Xbd:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xbe:=zu 17 1 [19,21,25] (by decide)
  have Xbf:=zl 20 1 [22,16,28,4,52] (by decide)
  have Xbg:=zu 5 0 [13,21,37] (by decide)
  have Xbh:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xbi:=zs 3 (by decide)
  have Xbj:=zu 19 0 [18,23,51] (by decide)
  have Xbk:=zu 6 1 [7,14,38] (by decide)
  have Xbo:=zu 3 1 [1,7,19] (by decide)
  have Xbp:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xbr:=zu 21 0 [20,23,53] (by decide)
  have Xbs:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xbu:=zu 9 1 [8,25,41] (by decide)
  have Xbv:=zu 3 0 [7,11,35] (by decide)
  have Xbw:=zl 6 1 [7,4,2,14,38] (by decide)
  have XbA:=zu 3 1 [7,11,35] (by decide)
  have XbB:=zu 20 0 [22,28,52] (by decide)
  have XbD:=zl 17 1 [16,19,21,25,1] (by decide)
  have XbF:=zu 21 0 [23,17,5] (by decide)
  have XbG:=zu 9 0 [8,13,41] (by decide)
  have XbJ:=zl 18 1 [19,16,22,2,50] (by decide)
  have XbK:=zu 6 0 [7,14,38] (by decide)
  have XbL:=zu 9 1 [1,25,41] (by decide)
  have XbM:=zl 14 0 [15,12,10,30,46] (by decide)
  have XbN:=zu 19 1 [18,17,3] (by decide)
  have XbO:=zl 6 1 [4,2,14,22,38] (by decide)
  have XbQ:=zl 3 1 [2,1,7,11,35] (by decide)
  have XbR:=zl 20 1 [21,22,16,28,4] (by decide)
  have XbT:=zl 17 1 [16,21,25,1,49] (by decide)
  have XbU:=zu 21 1 [20,17,53] (by decide)
  have XbV:=zu 9 0 [11,25,41] (by decide)
  have XbY:=zu 19 0 [18,17,23] (by decide)
  have XbZ:=zu 6 1 [7,4,14] (by decide)
  have Xca:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xcb:=zu 19 1 [17,27,3] (by decide)
  have Xce:=zu 3 1 [2,11,35] (by decide)
  have Xcf:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xcg:=zs 11 (by decide)
  have Xci:=zu 17 1 [19,21,1] (by decide)
  have Xcj:=zs 21 (by decide)
  have Xcl:=zl 9 0 [8,13,1,25,41] (by decide)
  have Xcm:=zu 3 0 [2,7,11] (by decide)
  have Xcn:=zu 19 0 [18,3,51] (by decide)
  have Xco:=zu 6 1 [4,14,38] (by decide)
  have Xcq:=zl 14 1 [12,10,6,30,46] (by decide)
  have Xct:=zu 3 1 [1,11,19] (by decide)
  have Xcu:=zs 20 (by decide)
  have Xcv:=zl 11 0 [10,9,15,27,43] (by decide)
  have Xcx:=zu 17 1 [21,25,1] (by decide)
  have Xcz:=zu 21 0 [20,17,5] (by decide)
  have XcA:=zs 9 (by decide)
  have XcB:=zs 12 (by decide)
  have XcC:=zu 9 1 [11,1,25] (by decide)
  have XcD:=zu 3 0 [7,19,35] (by decide)
  have XcE:=zu 19 0 [23,3,51] (by decide)
  have XcF:=zl 6 1 [7,4,2,22,38] (by decide)
  have XcI:=zs 17 (by decide)
  have XcJ:=zu 3 1 [7,19,35] (by decide)
  have XcK:=zl 17 1 [16,19,21,25,49] (by decide)
  have XcL:=zu 21 0 [23,17,53] (by decide)
  have XcM:=zu 9 0 [11,13,1] (by decide)
  have XcP:=zu 6 0 [7,22,38] (by decide)
  have XcQ:=zl 9 1 [8,11,13,1,25] (by decide)
  have XcR:=zl 14 0 [15,12,6,30,46] (by decide)
  have XcS:=zl 3 0 [2,1,7,19,35] (by decide)
  have XcT:=zs 7 (by decide)
  have XcW:=zl 3 1 [2,1,7,19,35] (by decide)
  have XcX:=zl 20 1 [21,22,16,28,52] (by decide)
  have XcY:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xda:=zs 18 (by decide)
  have Xdb:=zu 5 0 [7,13,21] (by decide)
  have Xdc:=zl 21 1 [20,23,17,29,5] (by decide)
  have Xdd:=zu 9 0 [13,1,41] (by decide)
  have Xdg:=zl 9 1 [11,13,1,25,41] (by decide)
  have Xdh:=zu 3 1 [2,7,11] (by decide)
  have Xdi:=zu 19 1 [17,27,51] (by decide)
  have Xdj:=zu 7 0 [6,3,23] (by decide)
  have Xdl:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xdn:=zu 7 0 [5,23,39] (by decide)
  have Xdq:=zu 9 1 [8,11,25] (by decide)
  have Xdr:=zu 19 0 [17,23,3] (by decide)
  have Xds:=zu 6 1 [2,14,38] (by decide)
  have Xdw:=zu 20 0 [21,22,28] (by decide)
  have Xdx:=zl 11 0 [10,15,3,27,43] (by decide)
  have XdA:=zu 9 0 [8,11,13] (by decide)
  have XdD:=zl 18 1 [19,16,22,26,2] (by decide)
  have XdE:=zs 6 (by decide)
  have XdF:=zu 9 1 [11,1,41] (by decide)
  have XdG:=zs 14 (by decide)
  have XdH:=zu 3 0 [11,19,35] (by decide)
  have XdI:=zl 6 1 [7,4,14,22,38] (by decide)
  have XdK:=zu 17 0 [19,21,25] (by decide)
  have XdL:=zu 3 1 [11,19,35] (by decide)
  have XdM:=zu 20 1 [21,28,52] (by decide)
  have XdO:=zl 17 1 [16,19,21,1,49] (by decide)
  have XdP:=zu 21 0 [23,5,53] (by decide)
  have XdQ:=zu 9 0 [11,13,25] (by decide)
  have XdT:=zl 18 1 [16,22,26,2,50] (by decide)
  have XdU:=zl 14 0 [15,10,6,30,46] (by decide)
  have XdX:=zl 17 0 [16,19,21,1,49] (by decide)
  have XdY:=zl 3 1 [2,1,11,19,35] (by decide)
  have XdZ:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xec:=zu 18 0 [19,22,26] (by decide)
  have Xed:=zu 5 0 [7,13,37] (by decide)
  have Xee:=zu 9 0 [13,25,41] (by decide)
  have Xeh:=zu 6 1 [7,2,14] (by decide)
  have Xei:=zs 10 (by decide)
  have Xej:=zu 3 1 [2,7,19] (by decide)
  have Xek:=zu 19 1 [17,3,51] (by decide)
  have Xem:=zs 47 (by decide)
  have Xen:=zl 35 1 [33,39,43,51,3] (by decide)
  have Xeo:=zl 23 0 [21,19,31,7,55] (by decide)
  have Xep:=zu 39 1 [38,37,7] (by decide)
  have Xer:=zu 33 1 [35,41,49] (by decide)
  have Xes:=zu 39 1 [47,55,7] (by decide)
  have Xet:=zu 27 1 [31,19,11] (by decide)
  have Xew:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xex:=zs 38 (by decide)
  have Xey:=zu 25 1 [24,27,57] (by decide)
  have Xez:=zl 28 1 [29,30,24,20,12] (by decide)
  have XeA:=zs 39 (by decide)
  have XeB:=zl 26 0 [27,24,30,18,58] (by decide)
  have XeC:=zu 30 0 [26,22,14] (by decide)
  have XeF:=zl 47 0 [46,45,39,63,15] (by decide)
  have XeH:=zl 24 0 [25,26,28,16,8] (by decide)
  have XeI:=zu 39 1 [38,47,55] (by decide)
  have XeK:=zl 24 1 [26,28,16,8,56] (by decide)
  have XeL:=zl 27 1 [25,31,19,11,59] (by decide)
  have XeM:=zc 4 (by decide)
  have XeN:=zs 35 (by decide)
  have XeO:=zu 22 0 [23,20,30] (by decide)
  have XeP:=zu 25 1 [27,17,9] (by decide)
  have XeQ:=zl 41 1 [40,43,33,57,9] (by decide)
  have XeR:=zl 28 1 [29,24,20,12,60] (by decide)
  have XeT:=zu 35 1 [34,51,3] (by decide)
  have XeU:=zu 39 0 [38,35,47] (by decide)
  have XeW:=zu 30 1 [28,26,14] (by decide)
  have XeY:=zc 11 (by decide)
  have XeZ:=zu 33 0 [35,37,41] (by decide)
  have Xfb:=zu 39 1 [37,35,55] (by decide)
  have Xfc:=zu 27 1 [26,25,19] (by decide)
  have Xfe:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xff:=zu 25 0 [24,9,57] (by decide)
  have Xfg:=zs 41 (by decide)
  have Xfh:=zl 28 0 [29,30,24,12,60] (by decide)
  have Xfi:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xfj:=zu 35 0 [33,39,3] (by decide)
  have Xfl:=zu 30 0 [31,28,22] (by decide)
  have Xfm:=zs 45 (by decide)
  have Xfn:=zu 23 0 [22,21,7] (by decide)
  have Xfo:=zu 39 0 [37,35,7] (by decide)
  have Xfp:=zs 31 (by decide)
  have Xfr:=zu 37 0 [36,53,5] (by decide)
  have Xfs:=zu 24 1 [25,28,8] (by decide)
  have Xft:=zu 39 1 [37,55,7] (by decide)
  have Xfu:=zu 27 1 [26,19,11] (by decide)
  have Xfw:=zl 37 1 [36,39,33,53,5] (by decide)
  have Xfx:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xfz:=zl 35 0 [34,33,39,43,3] (by decide)
  have XfA:=zu 22 0 [23,6,54] (by decide)
  have XfB:=zl 38 1 [39,36,34,46,6] (by decide)
  have XfC:=zl 25 1 [24,29,17,9,57] (by decide)
  have XfE:=zu 30 0 [31,22,14] (by decide)
  have XfG:=zl 35 1 [34,33,39,43,3] (by decide)
  have XfI:=zs 32 (by decide)
  have XfJ:=zl 47 0 [46,45,43,39,63] (by decide)
  have XfK:=zs 36 (by decide)
  have XfL:=zs 24 (by decide)
  have XfM:=zu 39 1 [38,35,47] (by decide)
  have XfO:=zu 33 1 [35,41,1] (by decide)
  have XfP:=zl 37 0 [36,39,33,45,53] (by decide)
  have XfQ:=zl 39 1 [38,37,35,47,7] (by decide)
  have XfR:=zl 27 1 [26,25,31,19,59] (by decide)
  have XfU:=zl 21 1 [20,17,29,5,53] (by decide)
  have XfV:=zl 41 1 [40,43,45,33,57] (by decide)
  have XfW:=zl 28 1 [29,30,24,20,60] (by decide)
  have XfX:=zu 39 0 [38,37,35] (by decide)
  have XfY:=zl 26 0 [27,24,30,10,58] (by decide)
  have XfZ:=zu 30 1 [31,28,26] (by decide)
  have Xgc:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xge:=zu 39 1 [38,47,7] (by decide)
  have Xgg:=zu 37 1 [36,33,53] (by decide)
  have Xgh:=zs 25 (by decide)
  have Xgi:=zs 28 (by decide)
  have Xgk:=zu 35 0 [34,33,3] (by decide)
  have Xgl:=zu 22 0 [23,20,6] (by decide)
  have Xgm:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xgn:=zu 25 1 [27,17,57] (by decide)
  have Xgo:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xgp:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xgr:=zu 39 0 [38,35,7] (by decide)
  have Xgs:=zu 26 1 [27,24,30] (by decide)
  have Xgt:=zl 30 1 [31,28,26,22,62] (by decide)
  have Xgv:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xgw:=zu 24 1 [25,26,28] (by decide)
  have Xgx:=zu 39 1 [37,35,7] (by decide)
  have Xgy:=zu 27 1 [26,25,11] (by decide)
  have XgA:=zl 33 1 [32,37,41,49,1] (by decide)
  have XgB:=zu 37 1 [33,45,53] (by decide)
  have XgC:=zl 28 0 [29,30,20,12,60] (by decide)
  have XgD:=zu 35 0 [33,51,3] (by decide)
  have XgE:=zu 22 0 [23,18,54] (by decide)
  have XgF:=zu 30 0 [31,28,14] (by decide)
  have XgH:=zu 23 0 [22,19,31] (by decide)
  have XgI:=zu 39 0 [37,47,7] (by decide)
  have XgJ:=zu 26 1 [27,18,10] (by decide)
  have XgK:=zl 45 1 [47,41,37,61,13] (by decide)
  have XgL:=zu 33 1 [35,37,41] (by decide)
  have XgM:=zu 37 0 [39,33,53] (by decide)
  have XgN:=zu 39 1 [35,47,55] (by decide)
  have XgO:=zu 27 1 [25,31,19] (by decide)
  have XgR:=zl 37 1 [36,39,45,53,5] (by decide)
  have XgS:=zl 25 0 [27,29,17,9,57] (by decide)
  have XgU:=zl 35 0 [34,33,43,51,3] (by decide)
  have XgV:=zl 38 1 [39,36,46,54,6] (by decide)
  have XgX:=zu 30 0 [28,26,22] (by decide)
  have XgZ:=zl 35 1 [34,33,39,51,3] (by decide)
  have Xhb:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xhd:=zu 24 0 [25,26,28] (by decide)
  have Xhe:=zu 39 1 [38,35,55] (by decide)
  have Xhg:=zu 33 1 [37,41,49] (by decide)
  have Xhh:=zl 24 1 [25,26,16,8,56] (by decide)
  have Xhi:=zl 27 1 [26,25,31,11,59] (by decide)
  have Xhl:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xhm:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xhn:=zu 25 1 [24,17,57] (by decide)
  have Xho:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xhp:=zl 28 1 [29,30,24,12,60] (by decide)
  have Xhq:=zu 39 0 [38,37,47] (by decide)
  have Xhr:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xht:=zu 30 1 [31,28,14] (by decide)
  have Xhx:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xhy:=zu 39 1 [38,55,7] (by decide)
  have Xhz:=zl 26 1 [24,30,18,10,58] (by decide)
  have XhB:=zl 33 1 [32,35,37,41,49] (by decide)
  have XhC:=zu 25 0 [24,17,9] (by decide)
  have XhE:=zu 35 0 [34,51,3] (by decide)
  have XhF:=zu 22 0 [23,20,54] (by decide)
  have XhG:=zl 38 0 [36,34,46,54,6] (by decide)
  have XhH:=zu 25 1 [27,9,57] (by decide)
  have XhJ:=zs 30 (by decide)
  have XhL:=zu 39 0 [38,47,7] (by decide)
  have XhM:=zu 26 1 [27,24,18] (by decide)
  have XhN:=zl 30 1 [31,28,22,14,62] (by decide)
  have XhP:=zl 33 0 [32,35,37,49,1] (by decide)
  have XhQ:=zl 36 1 [37,38,32,52,4] (by decide)
  have XhR:=zu 24 1 [25,26,8] (by decide)
  have XhS:=zu 39 1 [37,47,55] (by decide)
  have XhT:=zu 27 1 [26,31,19] (by decide)
  have XhV:=zs 34 (by decide)
  have XhW:=zl 37 1 [36,39,33,45,53] (by decide)
  have XhX:=zl 25 0 [24,27,29,17,9] (by decide)
  have XhY:=zl 41 0 [40,43,45,33,57] (by decide)
  have XhZ:=zu 35 0 [39,51,3] (by decide)
  have Xia:=zu 22 0 [23,30,6] (by decide)
  have Xib:=zu 30 0 [31,26,22] (by decide)
  have Xid:=zu 35 1 [33,51,3] (by decide)
  have Xie:=zu 23 0 [22,19,7] (by decide)
  have Xif:=zu 39 0 [35,47,7] (by decide)
  have Xig:=zu 26 1 [27,18,58] (by decide)
  have Xih:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xii:=zu 24 1 [26,28,8] (by decide)
  have Xij:=zu 39 1 [35,47,7] (by decide)
  have Xik:=zu 27 1 [25,31,11] (by decide)
  have Xin:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xio:=zu 25 1 [24,27,17] (by decide)
  have Xip:=zl 35 0 [34,39,43,51,3] (by decide)
  have Xiq:=zl 38 1 [39,34,46,54,6] (by decide)
  have Xir:=zs 26 (by decide)
  have Xit:=zu 30 0 [28,26,14] (by decide)
  have Xiv:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xiw:=zu 39 1 [38,37,47] (by decide)
  have Xix:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xiy:=zu 31 1 [30,27,63] (by decide)
  have XiA:=zl 47 0 [46,45,43,63,15] (by decide)
  have XiB:=zu 24 0 [26,28,56] (by decide)
  have XiC:=zu 39 1 [38,35,7] (by decide)
  have XiE:=zu 33 1 [37,41,1] (by decide)
  have XiF:=zl 24 1 [25,28,16,8,56] (by decide)
  have XiG:=zl 27 1 [26,31,19,11,59] (by decide)
  have XiH:=zl 34 1 [35,32,38,50,2] (by decide)
  have XiI:=zu 22 0 [23,20,18] (by decide)
  have XiJ:=zl 38 0 [39,36,34,46,6] (by decide)
  have XiK:=zu 25 1 [24,9,57] (by decide)
  have XiL:=zl 41 1 [40,43,45,57,9] (by decide)
  have XiM:=zl 28 1 [29,30,20,12,60] (by decide)
  have XiN:=zu 35 1 [34,39,3] (by decide)
  have XiO:=zu 39 0 [38,37,7] (by decide)
  have XiP:=zl 26 0 [27,30,18,10,58] (by decide)
  have XiR:=zu 30 1 [31,26,14] (by decide)
  have XiT:=zs 33 (by decide)
  have XiV:=zu 39 1 [37,35,47] (by decide)
  have XiW:=zu 27 1 [26,25,31] (by decide)
  have XiY:=zl 33 1 [32,35,37,49,1] (by decide)
  have XiZ:=zu 25 0 [24,17,57] (by decide)
  have Xjb:=zu 35 0 [33,39,51] (by decide)
  have Xjc:=zu 22 0 [23,18,30] (by decide)
  have Xjd:=zu 25 1 [17,9,57] (by decide)
  have Xjf:=zu 30 0 [31,28,26] (by decide)
  have Xjg:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xjh:=zu 35 1 [33,39,3] (by decide)
  have Xji:=zu 23 0 [22,21,31] (by decide)
  have Xjj:=zu 39 0 [37,35,47] (by decide)
  have Xjk:=zu 26 1 [27,30,18] (by decide)
  have Xjl:=zl 30 1 [31,26,22,14,62] (by decide)
  have Xjn:=zs 37 (by decide)
  have Xjo:=zu 24 1 [25,26,56] (by decide)
  have Xjp:=zu 39 1 [37,47,7] (by decide)
  have Xjq:=zu 27 1 [26,31,11] (by decide)
  have Xjt:=zl 37 1 [36,39,33,45,5] (by decide)
  have Xju:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xjw:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xjx:=zu 22 0 [23,30,54] (by decide)
  have Xjy:=zl 38 1 [39,36,34,46,54] (by decide)
  have Xjz:=zu 30 0 [31,26,14] (by decide)
  have XjB:=zl 35 1 [34,33,39,43,51] (by decide)
  have XjC:=zu 23 0 [22,31,7] (by decide)
  have XjD:=zu 37 0 [39,53,5] (by decide)
  have XjE:=zu 24 1 [26,28,56] (by decide)
  have XjF:=zu 39 1 [35,55,7] (by decide)
  have XjG:=zu 27 1 [25,19,11] (by decide)
  have XjJ:=zl 21 1 [20,23,17,29,53] (by decide)
  have XjK:=zl 37 1 [39,33,45,53,5] (by decide)
  have XjL:=zu 25 1 [24,27,9] (by decide)
  have XjM:=zl 38 1 [36,34,46,54,6] (by decide)
  have XjN:=zl 26 0 [27,24,30,18,10] (by decide)
  have XjO:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XjP:=zu 30 0 [28,22,14] (by decide)
  have XjR:=zl 35 1 [34,39,43,51,3] (by decide)
  have XjS:=zu 23 0 [19,31,7] (by decide)
  have XjT:=zu 39 1 [38,37,55] (by decide)
  have XjV:=zl 15 1 [14,11,7,31,47] (by decide)
  have XjW:=zu 31 1 [27,15,63] (by decide)
  have XjX:=zu 3 1 [2,7,35] (by decide)
  have XjY:=zl 19 1 [18,17,23,27,3] (by decide)
  have Xka:=zu 26 1 [30,18,58] (by decide)
  have Xkb:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xkc:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xkd:=zu 37 0 [33,53,5] (by decide)
  have Xkf:=zu 24 1 [28,8,56] (by decide)
  have Xkg:=zu 18 0 [22,26,2] (by decide)
  have Xkh:=zu 5 0 [7,21,37] (by decide)
  have Xki:=zu 41 1 [33,57,9] (by decide)
  have Xkk:=zu 35 1 [34,33,39] (by decide)
  have Xkl:=zu 22 0 [20,6,54] (by decide)
  have Xkn:=zu 14 1 [15,10,30] (by decide)
  have Xkp:=zl 19 1 [18,23,27,3,51] (by decide)
  have Xkq:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xks:=zu 33 1 [37,49,1] (by decide)
  have Xkt:=zu 37 1 [36,39,33] (by decide)
  have Xkw:=zu 11 1 [15,27,43] (by decide)
  have Xky:=zl 5 0 [4,7,1,21,37] (by decide)
  have Xkz:=zl 38 0 [39,36,46,54,6] (by decide)
  have XkA:=zu 22 0 [30,6,54] (by decide)
  have XkC:=zl 26 0 [24,30,18,10,58] (by decide)
  have XkD:=zu 15 1 [14,11,31] (by decide)
  have XkE:=zu 47 1 [39,63,15] (by decide)
  have XkF:=zl 7 0 [6,3,15,23,39] (by decide)
  have XkG:=zl 24 0 [26,28,16,8,56] (by decide)
  have XkI:=zu 17 1 [21,1,49] (by decide)
  have XkJ:=zu 37 1 [39,45,53] (by decide)
  have XkK:=zu 9 0 [8,13,25] (by decide)
  have XkL:=zu 22 0 [23,18,6] (by decide)
  have XkM:=zu 38 1 [36,34,6] (by decide)
  have XkN:=zl 25 1 [24,27,29,17,9] (by decide)
  have XkO:=zl 3 0 [2,1,7,11,19] (by decide)
  have XkP:=zu 35 1 [33,43,51] (by decide)
  have XkQ:=zu 26 1 [27,30,10] (by decide)
  have XkS:=zu 15 1 [14,31,47] (by decide)
  have XkT:=zu 17 0 [19,21,1] (by decide)
  have XkU:=zl 33 0 [32,37,41,49,1] (by decide)
  have XkV:=zu 20 1 [28,4,52] (by decide)
  have XkW:=zu 7 1 [6,15,39] (by decide)
  have XkX:=zu 11 1 [10,15,27] (by decide)
  have XkZ:=zu 5 0 [4,13,21] (by decide)
  have Xla:=zl 25 0 [24,27,29,9,57] (by decide)
  have Xlb:=zu 28 1 [30,20,12] (by decide)
  have Xlc:=zu 14 1 [15,12,10] (by decide)
  have Xld:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xle:=zu 19 1 [18,27,51] (by decide)
  have Xlf:=zu 23 0 [21,19,31] (by decide)
  have Xlg:=zl 39 0 [37,35,47,55,7] (by decide)
  have Xlh:=zu 26 1 [24,30,10] (by decide)
  have Xli:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xlj:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xlm:=zc 5 (by decide)
  have Xln:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xlo:=zu 3 1 [2,11,19] (by decide)
  have Xlp:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xlq:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xlr:=zl 26 1 [27,24,30,18,10] (by decide)
  have Xls:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xlu:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xlv:=zu 11 1 [9,3,43] (by decide)
  have Xlw:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xlx:=zu 18 0 [22,26,50] (by decide)
  have Xly:=zu 38 0 [39,54,6] (by decide)
  have Xlz:=zu 25 1 [24,17,9] (by decide)
  have XlA:=zu 13 0 [12,9,5] (by decide)
  have XlC:=zu 35 1 [34,33,51] (by decide)
  have XlD:=zu 22 0 [18,30,6] (by decide)
  have XlF:=zu 14 1 [15,6,30] (by decide)
  have XlG:=zl 19 1 [17,23,27,3,51] (by decide)
  have XlH:=zl 7 0 [6,5,3,15,23] (by decide)
  have XlI:=zl 24 0 [25,26,28,16,56] (by decide)
  have XlJ:=zl 26 1 [27,30,18,10,58] (by decide)
  have XlK:=zu 17 1 [19,25,49] (by decide)
  have XlL:=zu 33 1 [41,49,1] (by decide)
  have XlO:=zl 11 1 [10,9,3,27,43] (by decide)
  have XlP:=zu 18 1 [19,2,50] (by decide)
  have XlQ:=zl 5 0 [4,7,13,21,37] (by decide)
  have XlR:=zl 13 0 [12,15,5,29,45] (by decide)
  have XlS:=zu 19 0 [17,3,51] (by decide)
  have XlT:=zu 35 1 [33,39,43] (by decide)
  have XlU:=zl 22 0 [23,20,30,6,54] (by decide)
  have XlW:=zu 15 1 [14,11,47] (by decide)
  have XlX:=zu 33 0 [37,41,1] (by decide)
  have XlZ:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xma:=zu 11 1 [10,9,15] (by decide)
  have Xmb:=zu 25 0 [17,9,57] (by decide)
  have Xmc:=zu 41 0 [33,57,9] (by decide)
  have Xme:=zu 38 1 [36,54,6] (by decide)
  have Xmf:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xmh:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xmi:=zu 35 1 [33,43,3] (by decide)
  have Xmk:=zu 15 1 [11,7,31] (by decide)
  have Xml:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xmn:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xmo:=zu 7 1 [3,15,39] (by decide)
  have Xmp:=zu 24 1 [25,28,56] (by decide)
  have Xmq:=zu 11 1 [9,15,3] (by decide)
  have Xmr:=zu 5 0 [7,1,13] (by decide)
  have Xms:=zu 41 1 [43,33,57] (by decide)
  have Xmt:=zu 28 1 [30,20,60] (by decide)
  have Xmu:=zu 22 0 [20,18,30] (by decide)
  have Xmv:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xmw:=zu 14 1 [15,12,6] (by decide)
  have Xmx:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xmy:=zu 7 0 [6,5,39] (by decide)
  have Xmz:=zu 23 0 [21,19,7] (by decide)
  have XmA:=zu 39 1 [38,37,35] (by decide)
  have XmB:=zu 26 1 [24,30,58] (by decide)
  have XmD:=zl 15 1 [14,13,11,7,47] (by decide)
  have XmE:=zl 31 0 [29,27,23,15,63] (by decide)
  have XmH:=zu 7 0 [5,3,39] (by decide)
  have XmI:=zl 26 1 [27,24,30,18,58] (by decide)
  have XmK:=zl 37 0 [36,39,33,45,5] (by decide)
  have XmM:=zu 11 1 [15,3,27] (by decide)
  have XmN:=zs 2 (by decide)
  have XmO:=zl 18 0 [19,16,26,2,50] (by decide)
  have XmP:=zl 5 0 [4,7,1,13,21] (by decide)
  have XmQ:=zl 13 0 [12,15,9,5,29] (by decide)
  have XmS:=zu 35 1 [34,33,3] (by decide)
  have XmT:=zu 22 0 [18,30,54] (by decide)
  have XmU:=zu 47 1 [45,63,15] (by decide)
  have XmV:=zl 7 0 [6,5,3,15,39] (by decide)
  have XmW:=zu 37 1 [39,33,45] (by decide)
  have XmY:=zl 28 0 [29,30,24,20,12] (by decide)
  have XmZ:=zl 2 0 [3,6,10,18,34] (by decide)
  have Xna:=zu 18 1 [26,2,50] (by decide)
  have Xnb:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xnc:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xnd:=zu 35 1 [33,39,51] (by decide)
  have Xne:=zl 22 0 [20,18,30,6,54] (by decide)
  have Xng:=zu 15 1 [14,7,31] (by decide)
  have Xnh:=zu 20 1 [21,28,4] (by decide)
  have Xni:=zu 7 1 [6,3,15] (by decide)
  have Xnj:=zu 11 1 [10,9,3] (by decide)
  have Xnl:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xnm:=zl 28 0 [29,24,20,12,60] (by decide)
  have Xno:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xnp:=zu 38 1 [34,54,6] (by decide)
  have Xnq:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xns:=zu 19 1 [18,17,51] (by decide)
  have Xnu:=zu 15 1 [11,7,47] (by decide)
  have Xnw:=zl 17 0 [16,19,21,25,49] (by decide)
  have Xnx:=zu 33 1 [35,37,49] (by decide)
  have Xny:=zu 37 0 [39,33,5] (by decide)
  have Xnz:=zu 11 1 [9,15,27] (by decide)
  have XnA:=zu 41 1 [45,33,9] (by decide)
  have XnB:=zu 28 1 [24,20,12] (by decide)
  have XnD:=zu 19 0 [18,17,3] (by decide)
  have XnE:=zu 6 1 [7,4,38] (by decide)
  have XnF:=zu 22 0 [20,30,6] (by decide)
  have XnG:=zu 14 1 [15,12,30] (by decide)
  have XnH:=zu 23 0 [21,31,7] (by decide)
  have XnI:=zu 26 1 [24,18,58] (by decide)
  have XnJ:=zl 15 1 [14,13,11,31,47] (by decide)
  have XnL:=zu 3 1 [2,19,35] (by decide)
  have XnM:=zl 19 1 [18,17,27,3,51] (by decide)
  have XnN:=zl 36 0 [37,38,32,52,4] (by decide)
  have XnO:=zu 11 0 [10,9,3] (by decide)
  have XnP:=zl 26 1 [27,24,30,10,58] (by decide)
  have XnQ:=zu 17 1 [19,21,49] (by decide)
  have XnR:=zu 21 0 [20,23,17] (by decide)
  have XnS:=zl 37 0 [36,39,45,53,5] (by decide)
  have XnV:=zu 11 1 [15,3,43] (by decide)
  have XnY:=zu 18 1 [19,26,2] (by decide)
  have XnZ:=zl 5 0 [4,7,1,13,37] (by decide)
  have Xoa:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xoc:=zu 3 0 [2,11,35] (by decide)
  have Xod:=zu 22 0 [18,6,54] (by decide)
  have Xoe:=zu 15 1 [14,11,7] (by decide)
  have Xof:=zu 47 1 [43,63,15] (by decide)
  have Xog:=zu 3 1 [1,11,35] (by decide)
  have Xoh:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xoi:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xoj:=zu 17 1 [21,25,49] (by decide)
  have Xok:=zu 21 0 [20,17,53] (by decide)
  have Xol:=zu 37 1 [39,33,53] (by decide)
  have Xon:=zl 28 0 [29,30,24,20,60] (by decide)
  have Xoo:=zu 38 1 [36,34,54] (by decide)
  have Xop:=zl 19 0 [17,23,27,3,51] (by decide)
  have Xos:=zu 15 1 [14,7,47] (by decide)
  have Xot:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xou:=zu 7 1 [6,3,39] (by decide)
  have Xov:=zu 11 1 [10,15,3] (by decide)
  have Xow:=zu 5 0 [4,7,13] (by decide)
  have Xox:=zl 25 0 [24,27,29,17,57] (by decide)
  have Xoy:=zu 28 1 [30,24,20] (by decide)
  have Xoz:=zu 6 0 [4,14,22] (by decide)
  have XoA:=zl 9 1 [8,11,13,1,41] (by decide)
  have XoB:=zl 25 1 [24,27,17,9,57] (by decide)
  have XoD:=zl 3 0 [2,1,11,19,35] (by decide)
  have XoE:=zu 19 1 [18,27,3] (by decide)
  have XoF:=zu 7 0 [6,5,3] (by decide)
  have XoG:=zl 39 0 [38,37,47,55,7] (by decide)
  have XoH:=zu 26 1 [24,30,18] (by decide)
  have XoJ:=zu 15 1 [7,31,47] (by decide)
  have XoK:=zl 31 0 [30,29,23,15,63] (by decide)
  have XoM:=zu 33 1 [35,37,1] (by decide)
  have XoN:=zu 11 1 [9,15,43] (by decide)
  have XoO:=zu 41 1 [45,57,9] (by decide)
  have XoP:=zu 28 1 [24,20,60] (by decide)
  have XoR:=zu 19 0 [18,17,51] (by decide)
  have XoS:=zl 35 0 [33,39,43,51,3] (by decide)
  have XoT:=zu 22 0 [20,30,54] (by decide)
  have XoU:=zu 14 1 [15,10,6] (by decide)
  have XoV:=zu 7 0 [6,3,39] (by decide)
  have XoW:=zu 26 1 [30,18,10] (by decide)
  have XoX:=zs 43 (by decide)
  have XoY:=zl 15 1 [14,13,7,31,47] (by decide)
  have XoZ:=zu 31 1 [30,15,63] (by decide)
  have Xpc:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xpe:=zu 11 1 [10,3,27] (by decide)
  have Xpg:=zu 9 0 [11,1,41] (by decide)
  have Xph:=zl 14 1 [15,12,6,30,46] (by decide)
  have Xpi:=zl 7 1 [6,5,15,23,39] (by decide)
  have Xpj:=zu 3 1 [1,7,35] (by decide)
  have Xpl:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xpm:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xpn:=zu 5 0 [4,13,37] (by decide)
  have Xpo:=zl 7 1 [6,3,15,23,39] (by decide)
  have Xpp:=zu 11 1 [3,27,43] (by decide)
  have Xpq:=zu 3 0 [1,7,11] (by decide)
  have Xpr:=zl 7 1 [6,5,3,15,39] (by decide)
  have Xps:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xpt:=zl 11 1 [10,9,15,3,43] (by decide)
  have Xpu:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xpv:=zs 4 (by decide)
  have Xpw:=zb 28 1 (by decide)
  have Xpx:=zp false [29,39,57] [] 0 0 (by decide)
  have Xpy:=zb 59 4 (by decide)
  have Xpz:=zp true [14,19,28] [] 0 0 (by decide)
  have XpA:=zp true [21,41] [32] 0 1 (by decide)
  have XpB:=zp true [21,61,62] [] 0 0 (by decide)
  have XpC:=zu 57 0 [56,59,61] (by decide)
  have XpD:=zp true [38,61,62] [] 0 0 (by decide)
  have XpE:=zb 0 1 (by decide)
  have XpF:=zb 35 3 (by decide)
  have XpG:=zp true [13,14,47] [] 0 0 (by decide)
  have XpI:=zp true [7,31] [16] 1 0 (by decide)
  have XpJ:=zp true [14,26,61] [] 0 0 (by decide)
  have XpL:=zp true [31,47] [32] 0 1 (by decide)
  have XpM:=zp true [25,47,62] [] 0 0 (by decide)
  have XpN:=zu 57 1 [61,41,25] (by decide)
  have XpO:=zp true [7,31,37] [] 0 0 (by decide)
  have XpP:=zb 42 0 (by decide)
  have XpQ:=zp true [13,25,62] [] 0 0 (by decide)
  have XpR:=zp true [11,62] [32] 0 0 (by decide)
  have XpS:=zp true [14,61,62] [] 0 0 (by decide)
  have XpT:=zu 53 1 [55,49,21] (by decide)
  have XpU:=zp true [37,62] [32] 0 1 (by decide)
  have XpV:=zp true [28,31,62] [] 0 0 (by decide)
  have XpW:=zl 59 0 [58,57,63,43,27] (by decide)
  have XpX:=zp true [13,31,62] [] 0 0 (by decide)
  have XpY:=zp true [14,41] [32] 0 1 (by decide)
  have XpZ:=zp true [19,37,62] [] 0 0 (by decide)
  have Xqa:=zu 55 1 [54,51,63] (by decide)
  have Xqb:=zp true [7,11,62] [] 0 0 (by decide)
  have Xqc:=zp true [31,38,62] [] 0 0 (by decide)
  have Xqd:=zs 61 (by decide)
  have Xqe:=zp true [11,21,37] [] 0 0 (by decide)
  have Xqf:=zb 31 2 (by decide)
  have Xqg:=zp true [11,41,47] [] 0 0 (by decide)
  have Xqh:=zb 61 0 (by decide)
  have Xqi:=zp true [14,21,26] [] 0 0 (by decide)
  have Xqj:=zp false [3,29,33] [] 0 0 (by decide)
  have Xqk:=zp true [25,62] [16] 1 0 (by decide)
  have Xql:=zp true [25,28,62] [] 0 0 (by decide)
  have Xqm:=zu 57 0 [59,61,41] (by decide)
  have Xqn:=zp true [47,61,62] [] 0 0 (by decide)
  have Xqo:=zp true [13,19,31] [] 0 0 (by decide)
  have Xqq:=zu 53 0 [52,61,37] (by decide)
  have Xqr:=zp true [26,31,37] [] 0 0 (by decide)
  have Xqs:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xqt:=zp true [13,26,47] [] 0 0 (by decide)
  have Xqv:=zp true [13,26] [32] 0 1 (by decide)
  have Xqw:=zp true [19,25,61] [] 0 0 (by decide)
  have Xqx:=zp true [41,62] [32] 0 0 (by decide)
  have Xqy:=zs 60 (by decide)
  have Xqz:=zp true [11,13,62] [] 0 0 (by decide)
  have XqA:=zb 14 1 (by decide)
  have XqB:=zb 53 0 (by decide)
  have XqC:=zp true [19,61,62] [] 0 0 (by decide)
  have XqD:=zu 55 1 [53,63,39] (by decide)
  have XqE:=zp true [31,61,62] [] 0 0 (by decide)
  have XqF:=zl 61 0 [63,57,53,45,29] (by decide)
  have XqG:=zp true [11,25,41] [] 0 0 (by decide)
  have XqH:=zp true [11,61,62] [] 0 0 (by decide)
  have XqI:=zb 61 4 (by decide)
  have XqJ:=zp true [14,25,26] [] 0 0 (by decide)
  have XqK:=zp false [3,29,54] [] 0 0 (by decide)
  have XqM:=zp true [26,61] [32] 0 1 (by decide)
  have XqN:=zp true [25,31,61] [] 0 0 (by decide)
  have XqO:=zu 57 0 [59,41,25] (by decide)
  have XqP:=zb 3 0 (by decide)
  have XqQ:=zp true [13,21,25] [] 0 0 (by decide)
  have XqR:=zp true [14,31,47] [] 0 0 (by decide)
  have XqS:=zl 53 0 [52,55,49,37,21] (by decide)
  have XqT:=zp true [35,62] [32] 0 1 (by decide)
  have XqU:=zp true [26,35,62] [] 0 0 (by decide)
  have XqV:=zp false [9,29,53] [] 0 0 (by decide)
  have XqW:=zs 58 (by decide)
  have XqX:=zp true [7,37,62] [] 0 0 (by decide)
  have XqY:=zb 11 1 (by decide)
  have XqZ:=zb 47 3 (by decide)
  have Xra:=zp true [13,28,38] [] 0 0 (by decide)
  have Xrc:=zp true [13,41] [32] 0 1 (by decide)
  have Xrd:=zp true [19,28,31] [] 0 0 (by decide)
  have Xre:=zl 53 1 [52,49,61,37,21] (by decide)
  have Xrf:=zp true [47,62] [16] 1 0 (by decide)
  have Xrg:=zp true [11,14,31] [] 0 0 (by decide)
  have Xrh:=zb 14 5 (by decide)
  have Xri:=zc 9 (by decide)
  have Xrj:=zp false [3,18,51] [] 0 0 (by decide)
  have Xrl:=zp true [21,26,41] [] 0 0 (by decide)
  have Xrn:=zp true [7,13,61] [] 0 0 (by decide)
  have Xro:=zp true [35,61,62] [] 0 0 (by decide)
  have Xrp:=zp true [11,28,31] [] 0 0 (by decide)
  have Xrq:=zb 25 1 (by decide)
  have Xrs:=zp true [7,11] [32] 0 1 (by decide)
  have Xrt:=zp true [14,25,62] [] 0 0 (by decide)
  have Xru:=zp false [3,30,57] [] 0 0 (by decide)
  have Xrw:=zp true [28,62] [32] 0 1 (by decide)
  have Xrx:=zp true [25,38,62] [] 0 0 (by decide)
  have Xry:=zu 57 1 [56,61,25] (by decide)
  have Xrz:=zp false [20,29,53] [] 0 0 (by decide)
  have XrA:=zb 41 2 (by decide)
  have XrB:=zp true [11,41] [32] 0 1 (by decide)
  have XrC:=zp true [14,37,62] [] 0 0 (by decide)
  have XrD:=zp true [37,61] [32] 0 1 (by decide)
  have XrE:=zp true [26,41,62] [] 0 0 (by decide)
  have XrG:=zp true [7,61,62] [] 0 0 (by decide)
  have XrH:=zb 11 5 (by decide)
  have XrI:=zb 48 0 (by decide)
  have XrJ:=zp true [13,31,37] [] 0 0 (by decide)
  have XrL:=zp true [13,62] [32] 0 1 (by decide)
  have XrM:=zp true [19,31,62] [] 0 0 (by decide)
  have XrN:=zl 54 1 [52,50,62,38,22] (by decide)
  have XrO:=zp true [61,62] [16] 1 0 (by decide)
  have XrQ:=zb 59 1 (by decide)
  have XrR:=zp true [13,41,62] [] 0 0 (by decide)
  have XrS:=zu 51 0 [49,59,35] (by decide)
  have XrT:=zp true [21,37,62] [] 0 0 (by decide)
  have XrU:=zp true [7,14,31] [] 0 0 (by decide)
  have XrV:=zp true [37,61,62] [] 0 0 (by decide)
  have XrW:=zp false [18,29,51] [] 0 0 (by decide)
  have XrX:=zu 63 1 [61,55,31] (by decide)
  have XrY:=zb 26 1 (by decide)
  have XrZ:=zp true [11,35,62] [] 0 0 (by decide)
  have Xsa:=zb 59 5 (by decide)
  have Xsb:=zp true [14,19,61] [] 0 0 (by decide)
  have Xsc:=zp true [25,26,41] [] 0 0 (by decide)
  have Xsd:=zu 57 0 [56,59,41] (by decide)
  have Xse:=zp true [41,47,61] [] 0 0 (by decide)
  have Xsf:=zc 3 (by decide)
  have Xsg:=zp true [13,14,61] [] 0 0 (by decide)
  have Xsi:=zp true [7,31] [32] 0 1 (by decide)
  have Xsj:=zp true [14,26,62] [] 0 0 (by decide)
  have Xsl:=zp true [31,61] [32] 0 1 (by decide)
  have Xsm:=zp true [25,61,62] [] 0 0 (by decide)
  have Xsn:=zu 57 1 [49,41,25] (by decide)
  have Xso:=zp true [7,31,38] [] 0 0 (by decide)
  have Xsp:=zb 44 0 (by decide)
  have Xsq:=zp true [13,26,28] [] 0 0 (by decide)
  have Xss:=zp true [11,62] [32] 0 1 (by decide)
  have Xst:=zp true [19,21,62] [] 0 0 (by decide)
  have Xsu:=zu 53 1 [55,61,37] (by decide)
  have Xsv:=zp true [38,62] [32] 0 1 (by decide)
  have Xsw:=zp true [28,35,62] [] 0 0 (by decide)
  have Xsx:=zl 59 0 [58,57,51,43,27] (by decide)
  have Xsy:=zb 13 4 (by decide)
  have Xsz:=zb 51 1 (by decide)
  have XsB:=zp true [19,38,62] [] 0 0 (by decide)
  have XsC:=zu 55 1 [54,63,39] (by decide)
  have XsD:=zp true [31,41,61] [] 0 0 (by decide)
  have XsE:=zl 61 0 [60,63,57,53,29] (by decide)
  have XsF:=zp true [11,21,62] [] 0 0 (by decide)
  have XsG:=zb 23 1 (by decide)
  have XsH:=zp true [11,41,61] [] 0 0 (by decide)
  have XsI:=zp false [30,33,39] [] 0 0 (by decide)
  have XsJ:=zb 61 1 (by decide)
  have XsK:=zp false [3,29,39] [] 0 0 (by decide)
  have XsL:=zu 51 1 [55,35,19] (by decide)
  have XsM:=zp true [25,62] [32] 0 1 (by decide)
  have XsN:=zp true [25,31,35] [] 0 0 (by decide)
  have XsO:=zp false [6,29,39] [] 0 0 (by decide)
  have XsP:=zu 57 0 [59,61,25] (by decide)
  have XsQ:=zp true [7,25,61] [] 0 0 (by decide)
  have XsS:=zp true [14,28,62] [] 0 0 (by decide)
  have XsT:=zp true [31,62] [32] 0 1 (by decide)
  have XsU:=zp true [26,31,41] [] 0 0 (by decide)
  have XsV:=zp false [9,29,30] [] 0 0 (by decide)
  have XsW:=zl 57 1 [56,59,49,41,25] (by decide)
  have XsX:=zp true [7,35,62] [] 0 0 (by decide)
  have XsY:=zb 9 4 (by decide)
  have XsZ:=zb 47 0 (by decide)
  have Xta:=zp true [13,26,62] [] 0 0 (by decide)
  have Xtc:=zp true [13,31] [32] 0 1 (by decide)
  have Xtd:=zp true [19,25,62] [] 0 0 (by decide)
  have Xte:=zu 53 1 [49,61,21] (by decide)
  have Xtf:=zp true [41,62] [32] 0 1 (by decide)
  have Xtg:=zp true [28,41,62] [] 0 0 (by decide)
  have Xth:=zb 14 2 (by decide)
  have Xtj:=zp true [21,25,26] [] 0 0 (by decide)
  have Xtk:=zu 55 1 [51,63,39] (by decide)
  have Xtl:=zp true [7,13,28] [] 0 0 (by decide)
  have Xtm:=zp true [35,37,62] [] 0 0 (by decide)
  have Xtn:=zp true [11,25,62] [] 0 0 (by decide)
  have Xto:=zp false [33,51,54] [] 0 0 (by decide)
  have Xtp:=zb 61 5 (by decide)
  have Xtq:=zp true [14,25,35] [] 0 0 (by decide)
  have Xtr:=zp false [3,30,33] [] 0 0 (by decide)
  have Xts:=zp true [26,62] [16] 1 0 (by decide)
  have Xtt:=zp true [25,31,62] [] 0 0 (by decide)
  have Xtu:=zu 57 0 [61,41,25] (by decide)
  have Xtv:=zb 3 1 (by decide)
  have Xtx:=zp true [11,19] [32] 0 1 (by decide)
  have Xty:=zp true [14,31,62] [] 0 0 (by decide)
  have Xtz:=zp true [26,37,62] [] 0 0 (by decide)
  have XtA:=zp false [9,29,57] [] 0 0 (by decide)
  have XtC:=zp true [7,41,62] [] 0 0 (by decide)
  have XtD:=zb 11 2 (by decide)
  have XtE:=zb 47 4 (by decide)
  have XtG:=zp true [13,47] [32] 0 1 (by decide)
  have XtH:=zp true [19,28,62] [] 0 0 (by decide)
  have XtI:=zp true [47,62] [32] 0 0 (by decide)
  have XtJ:=zp false [17,29,30] [] 0 0 (by decide)
  have XtL:=zp true [11,14,37] [] 0 0 (by decide)
  have XtM:=zb 17 1 (by decide)
  have XtN:=zp true [13,38,62] [] 0 0 (by decide)
  have XtO:=zl 50 1 [51,54,58,34,18] (by decide)
  have XtP:=zp true [19,37] [32] 0 1 (by decide)
  have XtQ:=zp true [21,26,62] [] 0 0 (by decide)
  have XtS:=zp true [7,13,62] [] 0 0 (by decide)
  have XtT:=zp true [37,38,62] [] 0 0 (by decide)
  have XtU:=zp false [18,29,30] [] 0 0 (by decide)
  have XtV:=zu 61 1 [63,53,45] (by decide)
  have XtW:=zp true [13,14,31] [] 0 0 (by decide)
  have XtY:=zp true [7,14] [32] 0 1 (by decide)
  have XtZ:=zp true [14,26,31] [] 0 0 (by decide)
  have Xua:=zp false [3,33,39] [] 0 0 (by decide)
  have Xub:=zp true [31,37] [16] 1 0 (by decide)
  have Xuc:=zp true [25,41,47] [] 0 0 (by decide)
  have Xud:=zp false [9,17,29] [] 0 0 (by decide)
  have Xue:=zu 57 1 [56,41,25] (by decide)
  have Xuf:=zp true [7,28,61] [] 0 0 (by decide)
  have Xug:=zp false [20,29,54] [] 0 0 (by decide)
  have Xuh:=zp true [13,25,41] [] 0 0 (by decide)
  have Xuj:=zp true [11,61] [32] 0 1 (by decide)
  have Xuk:=zp true [14,41,62] [] 0 0 (by decide)
  have Xul:=zu 53 1 [52,61,21] (by decide)
  have Xum:=zp true [37,62] [16] 0 0 (by decide)
  have Xun:=zp true [26,47,62] [] 0 0 (by decide)
  have Xuo:=zp false [17,18,51] [] 0 0 (by decide)
  have Xup:=zl 58 1 [59,56,62,50,26] (by decide)
  have Xuq:=zp true [11,13,19] [] 0 0 (by decide)
  have Xur:=zb 13 0 (by decide)
  have Xus:=zp true [13,31,41] [] 0 0 (by decide)
  have Xuu:=zp true [14,31] [32] 0 1 (by decide)
  have Xuv:=zp true [61,62] [32] 0 1 (by decide)
  have Xuw:=zp false [17,33,39] [] 0 0 (by decide)
  have Xuy:=zb 59 2 (by decide)
  have Xuz:=zu 51 0 [59,35,19] (by decide)
  have XuB:=zu 63 1 [55,47,31] (by decide)
  have XuC:=zp false [29,33,54] [] 0 0 (by decide)
  have XuD:=zb 26 2 (by decide)
  have XuE:=zb 31 0 (by decide)
  have XuF:=zp true [11,37,62] [] 0 0 (by decide)
  have XuG:=zp false [29,51,54] [] 0 0 (by decide)
  have XuH:=zc 0 (by decide)
  have XuI:=zp true [14,19,62] [] 0 0 (by decide)
  have XuJ:=zp true [25,26,62] [] 0 0 (by decide)
  have XuK:=zu 57 0 [56,59,25] (by decide)
  have XuL:=zp true [7,19,62] [] 0 0 (by decide)
  have XuM:=zp true [41,47,62] [] 0 0 (by decide)
  have XuN:=zb 0 4 (by decide)
  have XuO:=zb 37 1 (by decide)
  have XuP:=zp true [13,14,62] [] 0 0 (by decide)
  have XuR:=zp true [14,28,31] [] 0 0 (by decide)
  have XuS:=zl 52 1 [53,54,60,36,20] (by decide)
  have XuT:=zp true [26,28,31] [] 0 0 (by decide)
  have XuU:=zl 57 1 [56,59,61,49,41] (by decide)
  have XuV:=zb 44 1 (by decide)
  have XuW:=zp true [13,26,31] [] 0 0 (by decide)
  have XuX:=zp true [13,14] [32] 0 1 (by decide)
  have XuY:=zu 53 1 [55,61,21] (by decide)
  have XuZ:=zp true [41,61] [32] 0 1 (by decide)
  have Xva:=zp true [28,37,62] [] 0 0 (by decide)
  have Xvb:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xvc:=zp true [11,13,47] [] 0 0 (by decide)
  have Xvd:=zb 51 4 (by decide)
  have Xve:=zp true [13,35,61] [] 0 0 (by decide)
  have Xvf:=zp false [3,17,33] [] 0 0 (by decide)
  have Xvh:=zp true [14,61] [16] 1 0 (by decide)
  have Xvi:=zp true [19,41,62] [] 0 0 (by decide)
  have Xvj:=zu 55 1 [53,51,63] (by decide)
  have Xvk:=zp true [31,41,62] [] 0 0 (by decide)
  have Xvl:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xvm:=zp true [11,25,26] [] 0 0 (by decide)
  have Xvn:=zb 31 4 (by decide)
  have Xvo:=zp true [11,41,62] [] 0 0 (by decide)
  have Xvp:=zp false [30,33,51] [] 0 0 (by decide)
  have Xvq:=zc 7 (by decide)
  have Xvr:=zp true [14,21,37] [] 0 0 (by decide)
  have Xvs:=zp false [3,29,51] [] 0 0 (by decide)
  have Xvt:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xvu:=zp true [25,31,37] [] 0 0 (by decide)
  have Xvv:=zp true [7,25,62] [] 0 0 (by decide)
  have Xvw:=zb 38 0 (by decide)
  have Xvx:=zp true [13,19,61] [] 0 0 (by decide)
  have Xvy:=zp true [14,31,38] [] 0 0 (by decide)
  have Xvz:=zp true [35,37] [32] 0 1 (by decide)
  have XvA:=zp true [26,31,47] [] 0 0 (by decide)
  have XvB:=zb 47 1 (by decide)
  have XvC:=zp true [13,28,31] [] 0 0 (by decide)
  have XvE:=zp true [13,37] [32] 0 1 (by decide)
  have XvF:=zp true [19,26,41] [] 0 0 (by decide)
  have XvG:=zp true [28,47,62] [] 0 0 (by decide)
  have XvI:=zp false [24,29,30] [] 0 0 (by decide)
  have XvJ:=zb 14 3 (by decide)
  have XvL:=zp true [21,25,37] [] 0 0 (by decide)
  have XvM:=zl 55 1 [54,53,51,39,23] (by decide)
  have XvN:=zp true [35,41,62] [] 0 0 (by decide)
  have XvO:=zp true [11,26,41] [] 0 0 (by decide)
  have XvP:=zb 24 4 (by decide)
  have XvQ:=zb 33 1 (by decide)
  have XvR:=zp true [13,14,25] [] 0 0 (by decide)
  have XvT:=zc 6 (by decide)
  have XvU:=zp false [3,30,39] [] 0 0 (by decide)
  have XvW:=zp true [26,62] [32] 0 1 (by decide)
  have XvX:=zp true [25,35,62] [] 0 0 (by decide)
  have XvY:=zp true [7,26,61] [] 0 0 (by decide)
  have XvZ:=zp true [13,21,28] [] 0 0 (by decide)
  have Xwb:=zp true [11,26] [32] 0 1 (by decide)
  have Xwc:=zp true [14,35,62] [] 0 0 (by decide)
  have Xwd:=zu 53 1 [52,55,37] (by decide)
  have Xwe:=zp true [37,41] [32] 0 1 (by decide)
  have Xwg:=zb 11 3 (by decide)
  have Xwh:=zc 10 (by decide)
  have Xwi:=zp true [13,28,62] [] 0 0 (by decide)
  have Xwk:=zp true [13,61] [32] 0 1 (by decide)
  have Xwl:=zu 54 1 [55,52,38] (by decide)
  have Xwm:=zp true [47,62] [32] 0 1 (by decide)
  have Xwn:=zp true [31,35,61] [] 0 0 (by decide)
  have Xwp:=zp true [11,14,61] [] 0 0 (by decide)
  have Xwq:=zp true [13,41,47] [] 0 0 (by decide)
  have Xwr:=zs 51 (by decide)
  have Xws:=zp true [21,28,62] [] 0 0 (by decide)
  have Xwt:=zp false [6,20,29] [] 0 0 (by decide)
  have Xwv:=zp true [37,41,62] [] 0 0 (by decide)
  have Xww:=zp false [18,29,33] [] 0 0 (by decide)
  have Xwx:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xwy:=zp true [11,28,62] [] 0 0 (by decide)
  have Xwz:=zp false [29,33,39] [] 0 0 (by decide)
  have XwA:=zp true [13,14,38] [] 0 0 (by decide)
  have XwC:=zp true [14,26,37] [] 0 0 (by decide)
  have XwD:=zp false [3,33,51] [] 0 0 (by decide)
  have XwE:=zp true [31,37] [32] 0 1 (by decide)
  have XwF:=zp true [25,41,62] [] 0 0 (by decide)
  have XwG:=zu 57 1 [61,49,41] (by decide)
  have XwH:=zp true [7,28,62] [] 0 0 (by decide)
  have XwI:=zb 41 4 (by decide)
  have XwJ:=zp true [13,25,47] [] 0 0 (by decide)
  have XwK:=zp true [11,62] [16] 0 0 (by decide)
  have XwL:=zp true [37,62] [16] 1 0 (by decide)
  have XwM:=zp true [26,61,62] [] 0 0 (by decide)
  have XwN:=zl 59 0 [58,57,63,51,43] (by decide)
  have XwO:=zb 13 1 (by decide)
  have XwP:=zp true [13,31,47] [] 0 0 (by decide)
  have XwQ:=zp true [14,37] [16] 0 0 (by decide)
  have XwR:=zp true [19,35,62] [] 0 0 (by decide)
  have XwS:=zu 55 1 [54,53,63] (by decide)
  have XwT:=zp true [31,37,62] [] 0 0 (by decide)
  have XwV:=zp true [11,19,61] [] 0 0 (by decide)
  have XwW:=zc 8 (by decide)
  have XwX:=zp true [13,47,62] [] 0 0 (by decide)
  have XwY:=zl 51 0 [50,49,55,35,19] (by decide)
  have XwZ:=zp true [19,62] [32] 0 1 (by decide)
  have Xxa:=zp true [21,41,62] [] 0 0 (by decide)
  have Xxb:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xxc:=zp true [7,14,61] [] 0 0 (by decide)
  have Xxd:=zp true [38,41,62] [] 0 0 (by decide)
  have Xxe:=zl 63 1 [62,61,59,47,31] (by decide)
  have Xxf:=zp true [11,31,47] [] 0 0 (by decide)
  have Xxg:=zp false [29,39,51] [] 0 0 (by decide)
  have Xxh:=zb 26 4 (by decide)
  have Xxi:=zb 31 1 (by decide)
  have Xxj:=zp true [11,38,62] [] 0 0 (by decide)
  have Xxk:=zc 1 (by decide)
  have Xxl:=zp true [14,21,25] [] 0 0 (by decide)
  have Xxm:=zp false [3,29,30] [] 0 0 (by decide)
  have Xxn:=zu 57 0 [59,61,49] (by decide)
  have Xxo:=zp true [7,21,62] [] 0 0 (by decide)
  have Xxp:=zp true [41,61,62] [] 0 0 (by decide)
  have Xxq:=zp true [13,19,25] [] 0 0 (by decide)
  have Xxs:=zp true [7,47] [32] 0 1 (by decide)
  have Xxt:=zs 53 (by decide)
  have Xxu:=zp true [31,62] [16] 1 0 (by decide)
  have Xxv:=zp true [26,28,62] [] 0 0 (by decide)
  have Xxw:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xxx:=zp true [7,31,62] [] 0 0 (by decide)
  have Xxy:=zb 44 4 (by decide)
  have Xxz:=zp true [13,26,41] [] 0 0 (by decide)
  have XxA:=zu 53 1 [55,37,21] (by decide)
  have XxB:=zp true [41,62] [16] 0 0 (by decide)
  have XxC:=zp true [28,38,62] [] 0 0 (by decide)
  have XxD:=zl 59 0 [57,63,51,43,27] (by decide)
  have XxE:=zp true [11,13,61] [] 0 0 (by decide)
  have XxF:=zb 14 0 (by decide)
  have XxG:=zp true [13,35,62] [] 0 0 (by decide)
  have XxH:=zp false [3,17,51] [] 0 0 (by decide)
  have XxJ:=zp true [14,61] [32] 0 1 (by decide)
  have XxK:=zp true [19,47,62] [] 0 0 (by decide)
  have XxL:=zp true [7,13,25] [] 0 0 (by decide)
  have XxM:=zp true [31,47,62] [] 0 0 (by decide)
  have XxN:=zl 61 0 [60,63,53,45,29] (by decide)
  have XxO:=zb 31 5 (by decide)
  have XxP:=zp true [11,47,62] [] 0 0 (by decide)
  have XxQ:=zp false [30,39,51] [] 0 0 (by decide)
  have XxR:=zb 61 2 (by decide)
  have XxS:=zp true [14,21,62] [] 0 0 (by decide)
  have XxU:=zp true [26,41] [32] 0 1 (by decide)
  have XxV:=zp true [25,31,41] [] 0 0 (by decide)
  have XxW:=zp false [6,29,54] [] 0 0 (by decide)
  have XxX:=zu 57 0 [59,49,25] (by decide)
  have XxY:=zp true [7,26,28] [] 0 0 (by decide)
  have XxZ:=zb 38 3 (by decide)
  have Xya:=zp true [13,19,62] [] 0 0 (by decide)
  have Xyb:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xyc:=zp true [7,62] [32] 0 1 (by decide)
  have Xyd:=zp true [14,31,41] [] 0 0 (by decide)
  have Xye:=zl 53 0 [52,55,49,61,21] (by decide)
  have Xyf:=zp true [26,31,62] [] 0 0 (by decide)
  have Xyg:=zl 57 1 [59,61,49,41,25] (by decide)
  have Xyh:=zb 11 0 (by decide)
  have Xyi:=zb 47 2 (by decide)
  have Xyk:=zp true [19,26,62] [] 0 0 (by decide)
  have Xyl:=zu 53 1 [61,37,21] (by decide)
  have Xym:=zp true [47,62] [16] 0 0 (by decide)
  have Xyn:=zp true [28,61,62] [] 0 0 (by decide)
  have Xyp:=zp true [11,14,26] [] 0 0 (by decide)
  have Xyq:=zp false [24,29,39] [] 0 0 (by decide)
  have Xyr:=zb 14 4 (by decide)
  have Xys:=zb 53 5 (by decide)
  have Xyt:=zp true [13,37,62] [] 0 0 (by decide)
  have Xyu:=zp false [3,18,29] [] 0 0 (by decide)
  have Xyw:=zp true [14,62] [32] 0 1 (by decide)
  have Xyx:=zp true [21,25,62] [] 0 0 (by decide)
  have Xyz:=zp true [35,47,62] [] 0 0 (by decide)
  have XyA:=zu 61 1 [63,57,53] (by decide)
  have XyB:=zp true [11,26,62] [] 0 0 (by decide)
  have XyC:=zp false [29,30,51] [] 0 0 (by decide)
  have XyD:=zb 24 5 (by decide)
  have XyE:=zp true [13,14,26] [] 0 0 (by decide)
  have XyF:=zp true [62] [16,32] 0 1 (by decide)
  have XyG:=zp true [14,25,61] [] 0 0 (by decide)
  have XyH:=zp false [3,30,51] [] 0 0 (by decide)
  have XyJ:=zp true [28,62] [16] 1 0 (by decide)
  have XyK:=zp true [25,37,62] [] 0 0 (by decide)
  have XyL:=zu 57 1 [56,61,41] (by decide)
  have XyM:=zp true [7,26,62] [] 0 0 (by decide)
  have XyN:=zb 3 4 (by decide)
  have XyO:=zb 41 1 (by decide)
  have XyP:=zp true [13,21,62] [] 0 0 (by decide)
  have XyR:=zp true [11,37] [32] 0 1 (by decide)
  have XyS:=zu 53 1 [52,55,21] (by decide)
  have XyT:=zp true [37,47] [32] 0 1 (by decide)
  have XyU:=zp true [26,41,61] [] 0 0 (by decide)
  have XyW:=zp true [7,47,62] [] 0 0 (by decide)
  have XyX:=zb 11 4 (by decide)
  have XyY:=zb 47 5 (by decide)
  have Xza:=zp true [13,62] [16] 1 0 (by decide)
  have Xzb:=zu 54 1 [55,50,38] (by decide)
  have Xzc:=zp true [31,35,62] [] 0 0 (by decide)
  have Xzd:=zp false [17,29,53] [] 0 0 (by decide)
  have Xzf:=zp true [11,14,62] [] 0 0 (by decide)
  have Xzg:=zb 59 0 (by decide)
  have Xzh:=zp true [13,41,61] [] 0 0 (by decide)
  have Xzi:=zu 51 0 [50,59,35] (by decide)
  have Xzj:=zp true [19,41] [32] 0 1 (by decide)
  have Xzk:=zp true [21,31,62] [] 0 0 (by decide)
  have Xzl:=zp true [7,14,25] [] 0 0 (by decide)
  have Xzm:=zp true [37,47,62] [] 0 0 (by decide)
  have Xzn:=zu 63 1 [61,55,47] (by decide)
  have Xzo:=zp false [29,33,51] [] 0 0 (by decide)
  have Xzp:=zb 26 0 (by decide)
  have Xzq:=zb 35 2 (by decide)
  have Xzs:=zp true [14,26,47] [] 0 0 (by decide)
  have Xzu:=zp true [31,41] [32] 0 1 (by decide)
  have Xzv:=zp true [25,47,61] [] 0 0 (by decide)
  have Xzw:=zp true [13,25,61] [] 0 0 (by decide)
  have Xzx:=zp true [11,62] [16] 1 0 (by decide)
  have Xzy:=zp true [14,47,62] [] 0 0 (by decide)
  have Xzz:=zu 53 1 [55,49,37] (by decide)
  have XzA:=zp true [37,62] [32] 0 0 (by decide)
  have XzB:=zp true [28,31,47] [] 0 0 (by decide)
  have XzC:=zp false [17,20,29] [] 0 0 (by decide)
  have XzD:=zl 59 0 [58,57,63,51,27] (by decide)
  have XzE:=zb 13 2 (by decide)
  have XzF:=zb 48 4 (by decide)
  have XzG:=zp false [3,17,18] [] 0 0 (by decide)
  have XzH:=zp true [14,37] [32] 0 1 (by decide)
  have XzI:=zp true [31,38,47] [] 0 0 (by decide)
  have XzJ:=zp false [17,39,51] [] 0 0 (by decide)
  have XzK:=zl 60 1 [61,62,56,52,28] (by decide)
  have XzL:=zp true [11,19,62] [] 0 0 (by decide)
  have XzM:=zb 59 3 (by decide)
  have XzN:=zp true [13,61,62] [] 0 0 (by decide)
  have XzO:=zp true [21,47,62] [] 0 0 (by decide)
  have XzP:=zs 57 (by decide)
  have XzQ:=zp true [7,14,62] [] 0 0 (by decide)
  have XzR:=zp false [18,33,51] [] 0 0 (by decide)
  have XzS:=zb 0 0 (by decide)
  have XzT:=zp true [11,31,62] [] 0 0 (by decide)
  have XzU:=zb 28 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u56 := (R u120 (zs 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk65.1.2.1.1.1
  have Xae:=bk65.1.2.1.1.2.1
  have Xak:=bk43.1.1.1.2.1.1
  have Xal:=bk65.1.1.1.1.2.1
  have Xaq:=bk1.2.2.1.1.1
  have Xas:=bk1.2.1.2.1.1
  have Xaz:=bk65.1.1.1.1.2.2
  have XaA:=bk65.1.2.2.2.2.2
  have XaE:=bk65.2.1.2.2.2.2
  have XaG:=bk45.1.1.1.1.2.2
  have XaH:=bk65.2.1.1.2.2.2
  have XaO:=bk107.1.1.1.2.1.1
  have XaP:=bk65.1.1.2.2.2.1
  have XaR:=bk65.1.2.1.1.2.2
  have XaV:=bk109.1.1.1.1.2
  have XaW:=bk65.2.1.1.2.1.2
  have Xbb:=bk107.1.1.2.1.1
  have Xbl:=bk43.1.1.1.1.1
  have Xbm:=bk65.1.1.1.2.1
  have Xbn:=bk1.2.1.1.1.1
  have Xbq:=bk1.1.2.1.2.1.1
  have Xbt:=bk1.2.1.2.1.2.1
  have Xbx:=bk43.1.1.1.2.1.2
  have Xby:=bk65.1.1.2.1.2.1
  have Xbz:=bk65.2.1.1.1.1
  have XbC:=bk1.1.2.2.2.1.1
  have XbE:=bk65.2.2.1.1.1
  have XbH:=bk45.1.1.1.1.2.1
  have XbI:=bk65.2.1.2.1.1
  have XbP:=bk107.1.1.1.1.1
  have XbS:=bk65.1.2.1.2.1.1
  have XbW:=bk109.1.1.1.1.1
  have XbX:=bk65.2.1.1.2.2.1
  have Xcc:=bk107.1.1.2.1.2.1
  have Xcd:=bk1.1.2.2.2.1.2
  have Xch:=bk1.1.2.1.2.1.2
  have Xck:=bk65.2.2.2.2.1.2
  have Xcp:=bk43.1.1.1.1.2.1
  have Xcr:=bk65.1.1.1.2.2.1
  have Xcs:=bk65.1.2.2.2.1.2
  have Xcw:=bk1.1.2.2.1.2.1
  have Xcy:=bk65.2.2.1.2.2.2
  have XcG:=bk43.1.1.1.2.2.1
  have XcH:=bk65.1.1.2.1.2.2
  have XcN:=bk45.1.1.1.2.2.1
  have XcO:=bk65.2.1.2.1.2.1
  have XcU:=bk107.1.1.1.1.2.1
  have XcV:=bk65.1.1.2.2.1.2
  have XcZ:=bk65.1.2.2.1.2.2
  have Xde:=bk109.1.1.1.2.2.2
  have Xdf:=bk65.2.1.1.1.2.1
  have Xdk:=bk107.1.1.1.2.1.2
  have Xdm:=bk1.1.2.2.2.2.1
  have Xdo:=bk1.1.2.1.2.2.1
  have Xdp:=bk1.2.2.1.1.2.2
  have Xdt:=bk43.1.1.1.1.2.2
  have Xdu:=bk65.1.1.1.1.1
  have Xdv:=bk65.1.2.2.2.2.1
  have Xdy:=bk1.1.2.1.2.2.2
  have Xdz:=bk65.2.2.2.1.1
  have XdB:=bk45.1.1.1.1.1
  have XdC:=bk65.2.1.2.1.2.2
  have XdJ:=bk65.1.1.2.1.1
  have XdN:=bk65.1.2.1.2.2.1
  have XdR:=bk109.1.1.1.2.1
  have XdS:=bk65.2.1.1.2.1.1
  have XdV:=bk107.1.1.1.1.2.2
  have XdW:=bk65.1.1.2.2.2.2
  have Xea:=bk1.2.2.2.2.1.2
  have Xeb:=bk65.1.2.2.2.1.1
  have Xef:=bk109.1.1.1.2.2.1
  have Xeg:=bk65.2.1.1.1.2.2
  have Xel:=bk107.1.1.1.2.2.1
  have Xeq:=bk43.2.1.2.1.2.2
  have Xeu:=bk45.1.2.2.2.1
  have Xev:=bk107.1.1.2.2.2.2
  have XeD:=bk45.2.1.2.1.2.1
  have XeE:=bk65.2.1.2.2.1.1
  have XeG:=bk109.1.1.2.1.1
  have XeJ:=bk43.2.1.2.2.2.1
  have XeS:=bk109.1.2.1.2.1
  have XeV:=bk107.1.2.2.2.1.1
  have XeX:=bk109.2.1.2.2.2.2
  have Xfa:=bk109.1.1.2.2.2.1
  have Xfd:=bk43.2.1.1.2.2.1
  have Xfk:=bk43.1.2.2.2.1.1
  have Xfq:=bk109.2.1.2.1.2
  have Xfv:=bk107.2.1.2.1.1
  have Xfy:=bk109.2.1.1.1.1
  have XfD:=bk43.1.2.1.2.2.2
  have XfF:=bk45.2.1.2.2.2.2
  have XfH:=bk107.1.2.1.2.2.1
  have XfN:=bk43.2.1.2.1.2.1
  have XfS:=bk45.2.1.1.1.1
  have XfT:=bk107.1.1.2.2.2.1
  have Xga:=bk45.2.1.2.1.1
  have Xgb:=bk65.2.1.2.2.1.2
  have Xgd:=bk109.1.1.2.2.1
  have Xgf:=bk43.2.1.2.2.2.2
  have Xgj:=bk45.1.2.1.2.2.1
  have Xgq:=bk109.1.2.1.1.2
  have Xgu:=bk109.2.2.1.1.2
  have Xgz:=bk43.2.2.1.1.1
  have XgG:=bk45.2.2.1.1.2.1
  have XgP:=bk107.2.1.2.2.2.1
  have XgQ:=bk107.1.1.2.1.2.2
  have XgT:=bk109.1.2.2.1.2
  have XgW:=bk43.1.2.1.2.2.1
  have XgY:=bk45.2.1.2.2.1
  have Xha:=bk1.2.1.2.2.1.1
  have Xhc:=bk45.1.1.2.2.1
  have Xhf:=bk43.2.1.2.2.1.1
  have Xhj:=bk45.1.2.2.1.2.2
  have Xhk:=bk107.1.2.1.1.1
  have Xhs:=bk107.1.2.2.2.1.2
  have Xhu:=bk45.2.2.1.2.1
  have Xhv:=bk65.2.1.2.2.2.1
  have Xhw:=bk109.1.1.2.1.2
  have XhA:=bk43.2.1.2.2.1.2
  have XhD:=bk45.1.2.1.2.1
  have XhI:=bk43.1.2.2.2.1.2
  have XhK:=bk109.2.1.2.1.1
  have XhO:=bk109.2.1.2.2.1
  have XhU:=bk107.2.1.2.1.2.2
  have Xic:=bk45.2.2.1.1.1
  have Xil:=bk107.2.1.2.2.1.2
  have Xim:=bk107.1.1.2.2.1.2
  have Xis:=bk43.2.1.1.2.1.2
  have Xiu:=bk45.2.1.2.2.2.1
  have Xiz:=bk1.2.1.2.2.2.1
  have XiD:=bk43.2.1.2.1.1
  have XiQ:=bk107.2.1.1.1.1
  have XiS:=bk109.2.2.1.1.1
  have XiU:=bk109.1.1.2.2.2.2
  have XiX:=bk43.2.1.1.2.2.2
  have Xja:=bk45.2.1.1.2.2.2
  have Xje:=bk43.2.1.1.1.1
  have Xjm:=bk109.2.1.2.2.2.1
  have Xjr:=bk107.2.1.2.1.2.1
  have Xjs:=bk43.1.1.2.1.2.2
  have Xjv:=bk109.1.2.2.2.1
  have XjA:=bk45.2.2.1.1.2.2
  have XjH:=bk107.2.1.1.2.2.1
  have XjI:=bk107.1.1.2.2.1.1
  have XjQ:=bk45.2.1.2.1.2.2
  have XjU:=bk1.1.1.1.1.2.1
  have XjZ:=bk107.1.1.1.2.2.2
  have Xke:=bk65.2.2.2.2.2.1
  have Xkj:=bk109.2.1.1.1.2
  have Xkm:=bk107.1.2.2.2.2.1
  have Xko:=bk1.1.2.2.2.2.2
  have Xkr:=bk1.1.2.1.1.2.2
  have Xku:=bk65.2.2.2.2.1.1
  have Xkv:=bk107.1.2.1.1.2.1
  have Xkx:=bk45.1.2.2.1.2.1
  have XkB:=bk43.1.1.2.1.1
  have XkH:=bk1.1.2.2.1.1
  have XkR:=bk107.2.1.1.1.2.2
  have XkY:=bk43.1.1.2.2.2.1
  have Xlk:=bk43.2.2.1.1.2.1
  have Xll:=bk1.1.1.1.2.1
  have Xlt:=bk65.2.2.2.2.2.2
  have XlB:=bk109.1.2.1.2.2.2
  have XlE:=bk107.1.2.2.2.2.2
  have XlM:=bk65.2.2.1.2.2.1
  have XlN:=bk107.1.2.1.1.2.2
  have XlV:=bk107.1.2.2.1.2.1
  have XlY:=bk109.1.2.1.1.1
  have Xmd:=bk109.1.2.2.2.2.2
  have Xmg:=bk43.1.2.2.1.2.1
  have Xmj:=bk107.2.1.1.2.1.1
  have Xmm:=bk65.1.1.2.2.1.1
  have XmC:=bk107.2.1.1.2.1.2
  have XmF:=bk107.2.2.1.2.1.2
  have XmG:=bk1.1.1.2.1.2.1
  have XmJ:=bk1.2.2.1.2.1.2
  have XmL:=bk43.1.2.1.1.2.1
  have XmR:=bk109.1.2.2.1.1
  have XmX:=bk107.1.2.1.2.1.1
  have Xnf:=bk107.1.2.2.1.2.2
  have Xnk:=bk1.1.2.1.1.2.1
  have Xnn:=bk109.1.2.2.2.2.1
  have Xnr:=bk43.1.2.2.1.2.2
  have Xnt:=bk107.2.1.1.1.2.1
  have Xnv:=bk43.2.2.1.2.1.2
  have XnC:=bk109.2.1.1.2.1
  have XnK:=bk107.2.2.1.1.2.2
  have XnT:=bk65.2.2.2.1.2.1
  have XnU:=bk43.1.2.1.1.2.2
  have XnW:=bk45.2.1.1.2.2.1
  have XnX:=bk1.2.1.2.1.2.2
  have Xob:=bk109.1.2.1.2.2.1
  have Xom:=bk107.1.2.1.2.1.2
  have Xoq:=bk43.1.1.1.2.2.2
  have Xor:=bk107.1.2.2.1.1
  have XoC:=bk43.1.2.2.1.1
  have XoI:=bk107.1.2.1.2.2.2
  have XoL:=bk43.2.2.1.1.2.2
  have XoQ:=bk109.2.1.1.2.2.2
  have Xpa:=bk107.2.2.1.1.2.1
  have Xpb:=bk45.1.1.2.1.1
  have Xpd:=bk65.1.1.1.2.2.2
  have Xpf:=bk45.1.1.1.2.2.2
  have Xpk:=bk1.2.1.1.2.2.1
  by_cases h80 : (∃ i, (z i).2.val=15 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
    have good : Claims4 f s31991 := ⟨⟨⟨⟨⟨⟨XjU,Xpw,XjU,XjU⟩,⟨(R u80 XjV 80),(zp true [11,35,61] [] 0 0 (by decide)),(R u80 XjV 80),(R u80 XjV 80)⟩,⟨(R u128 (R u80 XjW 80) 128),(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),(R u128 (R u80 XjW 80) 128),(R u128 (R u80 XjW 80) 128)⟩,⟨Xem,(R (R Xpx u30 30) u94 94),Xem,Xem⟩⟩,⟨⟨XjX,Xpy,XjX,XjX⟩,⟨(R XjY u88 88),Xpz,(R XjY u88 88),(R XjY u88 88)⟩,⟨Xen,(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xen,Xen⟩,(R u120 (zu 51 1 [50,55,19] (by decide)) 120)⟩,⟨⟨Xaa,XpA,Xaa,Xaa⟩,⟨(R Xeo u56 56),(R (R XpB u63 63) u127 127),(R Xeo u56 56),(R Xeo u56 56)⟩,⟨Xep,(R (R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xep,Xep⟩,(R u60 XpC 60)⟩,⟨⟨XjZ,(zp true [7,19,31] [] 0 0 (by decide)),XjZ,XjZ⟩,⟨Xka,(R (R XpD u63 63) u127 127),Xka,Xka⟩,⟨Xeq,(zp false [18,39,51] [] 0 0 (by decide)),Xeq,Xeq⟩,XpE⟩⟩,⟨⟨⟨Xab,XpF,Xab,Xab⟩,⟨Xkb,(R XpG u78 78),Xkb,Xkb⟩,⟨Xer,(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u30 30) u94 94),Xer,Xer⟩,bk113.1.1.2.2.1⟩,⟨⟨Xkc,XpI,Xkc,Xkc⟩,⟨Xac,XpJ,Xac,Xac⟩,⟨Xkd,(zp false [3,39,57] [] 0 0 (by decide)),Xkd,Xkd⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Xke,XpL,Xke,Xke⟩,⟨Xkf,(R (R XpM u63 63) u127 127),Xkf,Xkf⟩,⟨(R u120 Xes 120),(R (R (zp false [9,23,27] [] 0 0 (by decide)) u28 28) u88 88),(R u120 Xes 120),(R u120 Xes 120)⟩,XpN⟩,⟨⟨Xad,XpO,Xad,Xad⟩,⟨Xet,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Xet,Xet⟩,⟨Xeu,(R (R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u30 30) u88 88) u94 94),Xeu,Xeu⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨Xae,XpP,Xae,Xae⟩,⟨(R u23 Xkg 23),(R (R (R XpQ u63 63) u78 78) u127 127),(R u23 Xkg 23),(R u23 Xkg 23)⟩,⟨Xev,(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),Xev,Xev⟩,bk49.1.2.2.2.2.1⟩,⟨⟨Xkh,(R (R XpR u63 63) u127 127),Xkh,Xkh⟩,⟨(R (R (R Xew u70 70) u88 88) u94 94),(R (R XpS u63 63) u127 127),(R (R (R Xew u70 70) u88 88) u94 94),(R (R (R Xew u70 70) u88 88) u94 94)⟩,⟨Xex,(R (R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),Xex,Xex⟩,(R u120 XpT 120)⟩,⟨⟨Xaf,(R (R XpU u63 63) u127 127),Xaf,Xaf⟩,⟨Xey,(R (R XpV u63 63) u127 127),Xey,Xey⟩,⟨Xki,(R (R (zp false [17,23,27] [] 0 0 (by decide)) u28 28) u88 88),Xki,Xki⟩,(R (R u60 (R XpW u28 28) 60) u64 64)⟩,⟨⟨(R Xag u78 78),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Xag u78 78),(R Xag u78 78)⟩,⟨(R Xez u94 94),(zp false [6,39] [40] 0 0 (by decide)),(R Xez u94 94),(R Xez u94 94)⟩,⟨Xkj,(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Xkj,Xkj⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Xah,(zb 48 5 (by decide)),Xah,Xah⟩,⟨Xai,(R (R (R XpX u63 63) u78 78) u127 127),Xai,Xai⟩,⟨Xkk,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),Xkk,Xkk⟩,bk113.2.1.2.1.2.2⟩,⟨⟨Xaj,XpY,Xaj,Xaj⟩,⟨(R u23 Xkl 23),(R (R XpZ u63 63) u127 127),(R u23 Xkl 23),(R u23 Xkl 23)⟩,⟨XeA,(R (R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XeA,XeA⟩,(R u128 (R u120 Xqa 120) 128)⟩,⟨⟨Xak,(R (R Xqb u63 63) u127 127),Xak,Xak⟩,⟨(R XeB u28 28),(R (R Xqc u63 63) u127 127),(R XeB u28 28),(R XeB u28 28)⟩,⟨Xkm,(R (R (zp false [18,23,27] [] 0 0 (by decide)) u28 28) u88 88),Xkm,Xkm⟩,Xqd⟩,⟨⟨(R u80 Xkn 80),Xqe,(R u80 Xkn 80),(R u80 Xkn 80)⟩,⟨(R u23 XeC 23),(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u23 XeC 23),(R u23 XeC 23)⟩,⟨XeD,(R (zp false [27,30,33] [] 0 0 (by decide)) u28 28),XeD,XeD⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xal,Xqf,Xal,Xal⟩,⟨(R u49 Xko 49),Xqg,(R u49 Xko 49),(R u49 Xko 49)⟩,⟨(R u113 XeE 113),(zp false [20,30] [46] 0 1 (by decide)),(R u113 XeE 113),(R u113 XeE 113)⟩,⟨(R (R XeF u16 16) u64 64),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),(R (R XeF u16 16) u64 64),(R (R XeF u16 16) u64 64)⟩⟩,⟨⟨Xam,Xqh,Xam,Xam⟩,⟨(R Xkp u88 88),Xqi,(R Xkp u88 88),(R Xkp u88 88)⟩,⟨XeG,(R (R Xqj u30 30) u94 94),XeG,XeG⟩,(zu 51 1 [49,35,19] (by decide))⟩,⟨⟨Xan,(R (R Xqk u63 63) u127 127),Xan,Xan⟩,⟨XeH,(R (R Xql u63 63) u127 127),XeH,XeH⟩,⟨(R u120 XeI 120),(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XeI 120),(R u120 XeI 120)⟩,(R u60 Xqm 60)⟩,⟨⟨(R (R Xao u16 16) u28 28),(zp true [7,25,31] [] 0 0 (by decide)),(R (R Xao u16 16) u28 28),(R (R Xao u16 16) u28 28)⟩,⟨Xkq,(R (R Xqn u63 63) u127 127),Xkq,Xkq⟩,⟨XeJ,(R (zp false [20,24,27] [] 0 0 (by decide)) u28 28),XeJ,XeJ⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨Xkr,(zb 37 3 (by decide)),Xkr,Xkr⟩,⟨Xap,(R Xqo u78 78),Xap,Xap⟩,⟨Xks,(R (zp false [27,53] [40] 1 0 (by decide)) u28 28),Xks,Xks⟩,bk113.1.1.2.2.2.1⟩,⟨⟨Xaq,(zp true [7,61] [32] 0 1 (by decide)),Xaq,Xaq⟩,⟨Xar,(zp true [14,28,37] [] 0 0 (by decide)),Xar,Xar⟩,⟨Xkt,(R (R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),Xkt,Xkt⟩,Xqq⟩,⟨⟨Xku,(R (R (zp true [31,62] [32] 0 0 (by decide)) u63 63) u127 127),Xku,Xku⟩,⟨XeK,Xqr,XeK,XeK⟩,⟨(R u109 Xkv 109),(R (zp false [9,27,57] [] 0 0 (by decide)) u28 28),(R u109 Xkv 109),(R u109 Xkv 109)⟩,(R Xqs u124 124)⟩,⟨⟨(R u80 Xkw 80),(zp true [7,35,37] [] 0 0 (by decide)),(R u80 Xkw 80),(R u80 Xkw 80)⟩,⟨(R XeL u124 124),(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),(R XeL u124 124),(R XeL u124 124)⟩,⟨Xkx,(R (R (zp false [23,27,54] [] 0 0 (by decide)) u28 28) u88 88),Xkx,Xkx⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨Xas,XeM,Xas,Xas⟩,⟨Xat,(R Xqt u78 78),Xat,Xat⟩,⟨XeN,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),XeN,XeN⟩,bk113.1.2.1.2.2.2⟩,⟨⟨Xky,(R Xqv u78 78),Xky,Xky⟩,⟨(R u23 XeO 23),Xqw,(R u23 XeO 23),(R u23 XeO 23)⟩,⟨Xkz,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u70 70) u88 88),Xkz,Xkz⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Xau,(R (R Xqx u63 63) u127 127),Xau,Xau⟩,⟨XeP,(zp true [28,41,61] [] 0 0 (by decide)),XeP,XeP⟩,⟨XeQ,(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XeQ,XeQ⟩,Xqy⟩,⟨⟨(R (R Xav u16 16) u30 30),(R (R (R Xqz u63 63) u78 78) u127 127),(R (R Xav u16 16) u30 30),(R (R Xav u16 16) u30 30)⟩,⟨(R XeR u94 94),(zp false [9,17] [40] 1 0 (by decide)),(R XeR u94 94),(R XeR u94 94)⟩,⟨XeS,(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XeS,XeS⟩,XqA⟩⟩,⟨⟨⟨Xaw,XqB,Xaw,Xaw⟩,⟨Xax,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Xax,Xax⟩,⟨XeT,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),XeT,XeT⟩,bk113.2.1.1.2.2.1⟩,⟨⟨(R Xay u87 87),(R (R (zp true [14,62] [16] 0 0 (by decide)) u63 63) u127 127),(R Xay u87 87),(R Xay u87 87)⟩,⟨(R u23 XkA 23),(R (R XqC u63 63) u127 127),(R u23 XkA 23),(R u23 XkA 23)⟩,⟨XeU,(R (zp false [5,33,51] [] 0 0 (by decide)) u70 70),XeU,XeU⟩,(R u128 (R u120 XqD 120) 128)⟩,⟨⟨XkB,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),XkB,XkB⟩,⟨XkC,(R (R XqE u63 63) u127 127),XkC,XkC⟩,⟨XeV,(zp false [18,24,51] [] 0 0 (by decide)),XeV,XeV⟩,(R (R XqF u30 30) u64 64)⟩,⟨⟨(R u80 XkD 80),XqG,(R u80 XkD 80),(R u80 XkD 80)⟩,⟨XeW,(zp false [17,51] [40] 1 0 (by decide)),XeW,XeW⟩,⟨XeX,(R (zp false [27,51,57] [] 0 0 (by decide)) u28 28),XeX,XeX⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xaz,XeY,Xaz,Xaz⟩,⟨(R u113 XaA 113),(R (R XqH u63 63) u127 127),(R u113 XaA 113),(R u113 XaA 113)⟩,⟨XeZ,(R (R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88) u94 94),XeZ,XeZ⟩,⟨(R u128 (R u80 XkE 80) 128),(zp false [33,39,54] [] 0 0 (by decide)),(R u128 (R u80 XkE 80) 128),(R u128 (R u80 XkE 80) 128)⟩⟩,⟨⟨XaB,XqI,XaB,XaB⟩,⟨(R u23 XaC 23),XqJ,(R u23 XaC 23),(R u23 XaC 23)⟩,⟨Xfa,(R (R XqK u30 30) u94 94),Xfa,Xfa⟩,bk49.2.1.2.2.2.2⟩,⟨⟨(R XkF u16 16),XqM,(R XkF u16 16),(R XkF u16 16)⟩,⟨XkG,XqN,XkG,XkG⟩,⟨(R u120 Xfb 120),(zp false [6,30,39] [] 0 0 (by decide)),(R u120 Xfb 120),(R u120 Xfb 120)⟩,(R u60 XqO 60)⟩,⟨⟨(R (R XaD u16 16) u28 28),(zp true [7,26,35] [] 0 0 (by decide)),(R (R XaD u16 16) u28 28),(R (R XaD u16 16) u28 28)⟩,⟨Xfc,(zp false [3,18] [46] 0 1 (by decide)),Xfc,Xfc⟩,⟨Xfd,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xfd,Xfd⟩,XqP⟩⟩,⟨⟨⟨XkH,(zb 38 5 (by decide)),XkH,XkH⟩,⟨XkI,(R XqQ u78 78),XkI,XkI⟩,⟨Xfe,(R (R (zp false [29,30] [46] 0 1 (by decide)) u30 30) u94 94),Xfe,Xfe⟩,(zs 49 (by decide))⟩,⟨⟨XaE,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),XaE,XaE⟩,⟨XaF,XqR,XaF,XaF⟩,⟨XkJ,(R (R (R (zp false [5,9,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XkJ,XkJ⟩,(R XqS u56 56)⟩,⟨⟨XkK,(R (R XqT u63 63) u127 127),XkK,XkK⟩,⟨Xff,(R (R XqU u63 63) u127 127),Xff,Xff⟩,⟨Xfg,(R (R XqV u30 30) u94 94),Xfg,Xfg⟩,XqW⟩,⟨⟨XaG,(R (R XqX u63 63) u127 127),XaG,XaG⟩,⟨(R Xfh u30 30),(zp false [6,17] [46] 0 1 (by decide)),(R Xfh u30 30),(R Xfh u30 30)⟩,⟨(R u45 Xfi 45),(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u45 Xfi 45),(R u45 Xfi 45)⟩,XqY⟩⟩,⟨⟨⟨XaH,XqZ,XaH,XaH⟩,⟨(R XaI u87 87),(R Xra u78 78),(R XaI u87 87),(R XaI u87 87)⟩,⟨Xfj,(zp false [33,39] [40] 1 0 (by decide)),Xfj,Xfj⟩,bk113.1.2.2.1.2.2⟩,⟨⟨(R u23 XaJ 23),(R Xrc u78 78),(R u23 XaJ 23),(R u23 XaJ 23)⟩,⟨(R u23 XkL 23),Xrd,(R u23 XkL 23),(R u23 XkL 23)⟩,⟨XkM,(R (R (zp false [5,27,30] [] 0 0 (by decide)) u28 28) u70 70),XkM,XkM⟩,Xre⟩,⟨⟨XaK,(R (R Xrf u63 63) u127 127),XaK,XaK⟩,⟨(R XkN u94 94),(zp true [31,35,37] [] 0 0 (by decide)),(R XkN u94 94),(R XkN u94 94)⟩,⟨Xfk,(R (zp false [17,27,57] [] 0 0 (by decide)) u28 28),Xfk,Xfk⟩,bk45.2.2.1.2.2.2⟩,⟨⟨(R XaL u16 16),Xrg,(R XaL u16 16),(R XaL u16 16)⟩,⟨(R u23 Xfl 23),(R (R (zp false [9,29] [46] 0 1 (by decide)) u30 30) u94 94),(R u23 Xfl 23),(R u23 Xfl 23)⟩,⟨Xfm,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xfm,Xfm⟩,Xrh⟩⟩,⟨⟨⟨XkO,Xri,XkO,XkO⟩,⟨XaM,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),XaM,XaM⟩,⟨XkP,Xrj,XkP,XkP⟩,bk113.2.1.1.1.2.1⟩,⟨⟨(R XaN u87 87),(zp true [19,35] [32] 0 1 (by decide)),(R XaN u87 87),(R XaN u87 87)⟩,⟨(R u23 Xfn 23),Xrl,(R u23 Xfn 23),(R u23 Xfn 23)⟩,⟨Xfo,(zp false [6,18,39] [] 0 0 (by decide)),Xfo,Xfo⟩,bk113.2.2.2.1.2.2⟩,⟨⟨XaO,(R Xrn u78 78),XaO,XaO⟩,⟨XkQ,(R (R Xro u63 63) u127 127),XkQ,XkQ⟩,⟨XkR,(R (zp false [18,27,51] [] 0 0 (by decide)) u28 28),XkR,XkR⟩,(R u128 (zu 61 1 [63,57,45] (by decide)) 128)⟩,⟨⟨(R u80 XkS 80),Xrp,(R u80 XkS 80),(R u80 XkS 80)⟩,⟨Xfp,(zp false [18,20] [46] 0 1 (by decide)),Xfp,Xfp⟩,⟨Xfq,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),Xfq,Xfq⟩,Xrq⟩⟩⟩,⟨⟨⟨⟨XaP,(zb 33 4 (by decide)),XaP,XaP⟩,⟨XkT,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),XkT,XkT⟩,⟨XkU,(R (zp false [23,54] [40] 1 0 (by decide)) u88 88),XkU,XkU⟩,bk113.1.1.1.2.2.2⟩,⟨⟨XaQ,Xrs,XaQ,XaQ⟩,⟨XkV,(R (R Xrt u63 63) u127 127),XkV,XkV⟩,⟨Xfr,Xru,Xfr,Xfr⟩,bk113.2.2.1.1.1⟩,⟨⟨(R u80 XkW 80),(R (R Xrw u63 63) u127 127),(R u80 XkW 80),(R u80 XkW 80)⟩,⟨Xfs,(R (R Xrx u63 63) u127 127),Xfs,Xfs⟩,⟨(R u120 Xft 120),(zp false [6,53,54] [] 0 0 (by decide)),(R u120 Xft 120),(R u120 Xft 120)⟩,Xry⟩,⟨⟨(R u80 XkX 80),(zp true [7,28,37] [] 0 0 (by decide)),(R u80 XkX 80),(R u80 XkX 80)⟩,⟨Xfu,(zp false [3,30] [40] 1 0 (by decide)),Xfu,Xfu⟩,⟨Xfv,(R (R Xrz u30 30) u94 94),Xfv,Xfv⟩,(zb 3 5 (by decide))⟩⟩,⟨⟨⟨XaR,XrA,XaR,XaR⟩,⟨XaS,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),XaS,XaS⟩,⟨XkY,(R (R (zp false [29,39] [40] 0 0 (by decide)) u30 30) u94 94),XkY,XkY⟩,bk49.1.2.1.2.1⟩,⟨⟨XkZ,XrB,XkZ,XkZ⟩,⟨XaT,(R (R XrC u63 63) u127 127),XaT,XaT⟩,⟨(R Xfw u70 70),(R (zp false [5,17,33] [] 0 0 (by decide)) u70 70),(R Xfw u70 70),(R Xfw u70 70)⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨XaU,XrD,XaU,XaU⟩,⟨(R (R Xla u28 28) u30 30),(R (R XrE u63 63) u127 127),(R (R Xla u28 28) u30 30),(R (R Xla u28 28) u30 30)⟩,⟨Xfx,(zp false [17,18,39] [] 0 0 (by decide)),Xfx,Xfx⟩,bk107.2.2.1.2.2.1⟩,⟨⟨XaV,(R (R XrG u63 63) u127 127),XaV,XaV⟩,⟨Xlb,(R (zp false [6,27] [46] 0 1 (by decide)) u28 28),Xlb,Xlb⟩,⟨Xfy,(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xfy,Xfy⟩,XrH⟩⟩,⟨⟨⟨XaW,XrI,XaW,XaW⟩,⟨XaX,(R XrJ u78 78),XaX,XaX⟩,⟨Xfz,(R (zp false [3,5,33] [] 0 0 (by decide)) u70 70),Xfz,Xfz⟩,bk49.2.1.2.1.2.1⟩,⟨⟨(R u23 XaY 23),(R (R (R XrL u63 63) u78 78) u127 127),(R u23 XaY 23),(R u23 XaY 23)⟩,⟨(R u23 XfA 23),(R (R XrM u63 63) u127 127),(R u23 XfA 23),(R u23 XfA 23)⟩,⟨XfB,(R (R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XfB,XfB⟩,(R (R XrN u87 87) u127 127)⟩,⟨⟨(R XaZ u78 78),(R (R XrO u63 63) u127 127),(R XaZ u78 78),(R XaZ u78 78)⟩,⟨(R XfC u94 94),(zp true [31,37,47] [] 0 0 (by decide)),(R XfC u94 94),(R XfC u94 94)⟩,⟨XfD,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),XfD,XfD⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u80 Xlc 80),(zp true [11,19,31] [] 0 0 (by decide)),(R u80 Xlc 80),(R u80 Xlc 80)⟩,⟨(R u23 XfE 23),(zp false [9,54] [40] 1 0 (by decide)),(R u23 XfE 23),(R u23 XfE 23)⟩,⟨XfF,(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XfF,XfF⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Xld,XrQ,Xld,Xld⟩,⟨Xle,(R (R (R XrR u63 63) u78 78) u127 127),Xle,Xle⟩,⟨XfG,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),XfG,XfG⟩,(R u60 XrS 60)⟩,⟨⟨Xba,(zp true [19,61] [32] 0 0 (by decide)),Xba,Xba⟩,⟨Xlf,(R (R XrT u63 63) u127 127),Xlf,Xlf⟩,⟨(R Xlg u56 56),(R (R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R Xlg u56 56),(R Xlg u56 56)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Xbb,XrU,Xbb,Xbb⟩,⟨Xlh,(R (R XrV u63 63) u127 127),Xlh,Xlh⟩,⟨XfH,(R (R XrW u30 30) u94 94),XfH,XfH⟩,(R u128 (R u120 XrX 120) 128)⟩,⟨⟨(R u80 (R Xli u78 78) 80),(zp true [11,31,37] [] 0 0 (by decide)),(R u80 (R Xli u78 78) 80),(R u80 (R Xli u78 78) 80)⟩,⟨(R (R (R Xlj u16 16) u28 28) u64 64),(R (R (zp false [18,29] [46] 0 1 (by decide)) u30 30) u94 94),(R (R (R Xlj u16 16) u28 28) u64 64),(R (R (R Xlj u16 16) u28 28) u64 64)⟩,⟨(R u45 Xlk 45),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),(R u45 Xlk 45),(R u45 Xlk 45)⟩,XrY⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xll,Xlm,Xll,Xll⟩,⟨(R u80 (R Xln u78 78) 80),(R (R XrZ u63 63) u127 127),(R u80 (R Xln u78 78) 80),(R u80 (R Xln u78 78) 80)⟩,⟨XfI,(R (zp false [20,27] [46] 0 1 (by decide)) u28 28),XfI,XfI⟩,⟨(R XfJ u64 64),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),(R XfJ u64 64),(R XfJ u64 64)⟩⟩,⟨⟨Xlo,Xsa,Xlo,Xlo⟩,⟨(R Xlp u88 88),Xsb,(R Xlp u88 88),(R Xlp u88 88)⟩,⟨XfK,(R (zp false [3,27,30] [] 0 0 (by decide)) u28 28),XfK,XfK⟩,(zu 51 1 [50,35,19] (by decide))⟩,⟨⟨Xbc,(zp true [25,37] [32] 0 1 (by decide)),Xbc,Xbc⟩,⟨XfL,Xsc,XfL,XfL⟩,⟨XfM,(R (zp false [6,27,30] [] 0 0 (by decide)) u28 28),XfM,XfM⟩,(R u60 Xsd 60)⟩,⟨⟨Xlq,(zp true [7,19,35] [] 0 0 (by decide)),Xlq,Xlq⟩,⟨Xlr,Xse,Xlr,Xlr⟩,⟨XfN,(zp false [18,53,54] [] 0 0 (by decide)),XfN,XfN⟩,Xsf⟩⟩,⟨⟨⟨(R u65 Xbd 65),(zb 36 0 (by decide)),(R u65 Xbd 65),(R u65 Xbd 65)⟩,⟨Xbe,(R Xsg u78 78),Xbe,Xbe⟩,⟨XfO,(R (R (R (zp false [27,29] [46] 0 1 (by decide)) u28 28) u30 30) u94 94),XfO,XfO⟩,bk113.1.1.2.1.2.1⟩,⟨⟨Xls,Xsi,Xls,Xls⟩,⟨(R Xbf u87 87),(R (R Xsj u63 63) u127 127),(R Xbf u87 87),(R Xbf u87 87)⟩,⟨XfP,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),XfP,XfP⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Xlt,Xsl,Xlt,Xlt⟩,⟨Xlu,(R (R Xsm u63 63) u127 127),Xlu,Xlu⟩,⟨XfQ,(R (R (R (zp false [9,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XfQ,XfQ⟩,Xsn⟩,⟨⟨Xlv,Xso,Xlv,Xlv⟩,⟨(R XfR u124 124),(R (R (zp false [5,27] [40] 1 0 (by decide)) u28 28) u70 70),(R XfR u124 124),(R XfR u124 124)⟩,⟨XfS,(R (R (zp false [23,27,30] [] 0 0 (by decide)) u28 28) u88 88),XfS,XfS⟩,(zb 7 2 (by decide))⟩⟩,⟨⟨⟨(R Xlw u70 70),Xsp,(R Xlw u70 70),(R Xlw u70 70)⟩,⟨(R u23 Xlx 23),(R Xsq u78 78),(R u23 Xlx 23),(R u23 Xlx 23)⟩,⟨XfT,(R (R (zp false [29,53] [46] 0 1 (by decide)) u30 30) u94 94),XfT,XfT⟩,bk49.1.2.1.1.2.2⟩,⟨⟨Xbg,(R (R Xss u63 63) u127 127),Xbg,Xbg⟩,⟨(R (R XfU u70 70) u94 94),(R (R Xst u63 63) u127 127),(R (R XfU u70 70) u94 94),(R (R XfU u70 70) u94 94)⟩,⟨Xly,(R (R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u70 70) u88 88),Xly,Xly⟩,(R u120 Xsu 120)⟩,⟨⟨Xbh,(R (R Xsv u63 63) u127 127),Xbh,Xbh⟩,⟨Xlz,(R (R Xsw u63 63) u127 127),Xlz,Xlz⟩,⟨XfV,(R (R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XfV,XfV⟩,(R u60 (R Xsx u28 28) 60)⟩,⟨⟨XlA,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),XlA,XlA⟩,⟨(R XfW u94 94),(zp false [6,51] [46] 0 1 (by decide)),(R XfW u94 94),(R XfW u94 94)⟩,⟨XlB,(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),XlB,XlB⟩,Xsy⟩⟩,⟨⟨⟨Xbi,Xsz,Xbi,Xbi⟩,⟨Xbj,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Xbj,Xbj⟩,⟨XlC,(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),XlC,XlC⟩,bk113.2.1.2.2.1⟩,⟨⟨Xbk,(zp true [14,47] [32] 0 1 (by decide)),Xbk,Xbk⟩,⟨(R u23 XlD 23),(R (R XsB u63 63) u127 127),(R u23 XlD 23),(R u23 XlD 23)⟩,⟨XfX,(R (R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XfX,XfX⟩,(R u128 (R u120 XsC 120) 128)⟩,⟨⟨Xbl,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Xbl,Xbl⟩,⟨(R XfY u28 28),XsD,(R XfY u28 28),(R XfY u28 28)⟩,⟨XlE,(R (R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XlE,XlE⟩,(R (R XsE u30 30) u64 64)⟩,⟨⟨(R u80 XlF 80),(R (R XsF u63 63) u127 127),(R u80 XlF 80),(R u80 XlF 80)⟩,⟨XfZ,(R (R (zp false [17,29] [46] 0 1 (by decide)) u30 30) u94 94),XfZ,XfZ⟩,⟨Xga,(R (zp false [27,30,39] [] 0 0 (by decide)) u28 28),Xga,Xga⟩,XsG⟩⟩⟩,⟨⟨⟨⟨Xbm,(zb 31 3 (by decide)),Xbm,Xbm⟩,⟨(R u49 Xbn 49),XsH,(R u49 Xbn 49),(R u49 Xbn 49)⟩,⟨(R u113 Xgb 113),(zp false [20,54] [46] 0 1 (by decide)),(R u113 Xgb 113),(R u113 Xgb 113)⟩,⟨(R (R Xgc u16 16) u64 64),XsI,(R (R Xgc u16 16) u64 64),(R (R Xgc u16 16) u64 64)⟩⟩,⟨⟨Xbo,XsJ,Xbo,Xbo⟩,⟨(R XlG u88 88),(zp true [14,21,28] [] 0 0 (by decide)),(R XlG u88 88),(R XlG u88 88)⟩,⟨Xgd,(R (R XsK u30 30) u94 94),Xgd,Xgd⟩,(R u120 XsL 120)⟩,⟨⟨(R XlH u16 16),(R (R XsM u63 63) u127 127),(R XlH u16 16),(R XlH u16 16)⟩,⟨XlI,XsN,XlI,XlI⟩,⟨Xge,(R (R XsO u30 30) u94 94),Xge,Xge⟩,(R u60 XsP 60)⟩,⟨⟨(R Xbp u16 16),XsQ,(R Xbp u16 16),(R Xbp u16 16)⟩,⟨XlJ,(zp false [3,6] [46] 0 1 (by decide)),XlJ,XlJ⟩,⟨(R u60 Xgf 60),(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R u60 Xgf 60),(R u60 Xgf 60)⟩,Xlm⟩⟩,⟨⟨⟨Xbq,(zb 37 4 (by decide)),Xbq,Xbq⟩,⟨XlK,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),XlK,XlK⟩,⟨XlL,(R (zp false [27,54] [40] 1 0 (by decide)) u28 28),XlL,XlL⟩,bk113.1.2.1.1.2.2⟩,⟨⟨XlM,(R (R (zp true [7,62] [16] 0 0 (by decide)) u63 63) u127 127),XlM,XlM⟩,⟨Xbr,(R (R XsS u63 63) u127 127),Xbr,Xbr⟩,⟨Xgg,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),Xgg,Xgg⟩,(zu 53 0 [49,61,37] (by decide))⟩,⟨⟨Xbs,(R (R XsT u63 63) u127 127),Xbs,Xbs⟩,⟨Xgh,XsU,Xgh,Xgh⟩,⟨(R u109 XlN 109),(R (R XsV u30 30) u94 94),(R u109 XlN 109),(R u109 XlN 109)⟩,(R XsW u124 124)⟩,⟨⟨XlO,(R (R XsX u63 63) u127 127),XlO,XlO⟩,⟨Xgi,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Xgi,Xgi⟩,⟨Xgj,(R (R (zp false [23,27,57] [] 0 0 (by decide)) u28 28) u88 88),Xgj,Xgj⟩,XsY⟩⟩,⟨⟨⟨Xbt,XsZ,Xbt,Xbt⟩,⟨XlP,(R (R (R Xta u63 63) u78 78) u127 127),XlP,XlP⟩,⟨Xgk,(R (R (zp false [29,57] [46] 0 1 (by decide)) u30 30) u94 94),Xgk,Xgk⟩,bk113.1.2.1.2.2.1⟩,⟨⟨XlQ,(R Xtc u78 78),XlQ,XlQ⟩,⟨(R u23 Xgl 23),(R (R Xtd u63 63) u127 127),(R u23 Xgl 23),(R u23 Xgl 23)⟩,⟨Xgm,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u70 70) u88 88),Xgm,Xgm⟩,Xte⟩,⟨⟨Xbu,(R (R Xtf u63 63) u127 127),Xbu,Xbu⟩,⟨Xgn,(R (R Xtg u63 63) u127 127),Xgn,Xgn⟩,⟨Xgo,(R (zp false [17,27,39] [] 0 0 (by decide)) u28 28),Xgo,Xgo⟩,bk45.2.2.2.1.2.2⟩,⟨⟨(R (R XlR u16 16) u30 30),(zp true [11,14,21] [] 0 0 (by decide)),(R (R XlR u16 16) u30 30),(R (R XlR u16 16) u30 30)⟩,⟨Xgp,(zp false [9,18] [40] 1 0 (by decide)),Xgp,Xgp⟩,⟨Xgq,(R (zp false [24,27,39] [] 0 0 (by decide)) u28 28),Xgq,Xgq⟩,Xth⟩⟩,⟨⟨⟨Xbv,(zb 53 2 (by decide)),Xbv,Xbv⟩,⟨XlS,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),XlS,XlS⟩,⟨XlT,(zp false [3,18,24] [] 0 0 (by decide)),XlT,XlT⟩,bk113.2.1.1.2.1⟩,⟨⟨Xbw,(R (R (zp true [14,62] [16] 1 0 (by decide)) u63 63) u127 127),Xbw,Xbw⟩,⟨(R u23 XlU 23),Xtj,(R u23 XlU 23),(R u23 XlU 23)⟩,⟨Xgr,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),Xgr,Xgr⟩,(R u128 (R u120 Xtk 120) 128)⟩,⟨⟨Xbx,(R Xtl u78 78),Xbx,Xbx⟩,⟨Xgs,(R (R Xtm u63 63) u127 127),Xgs,Xgs⟩,⟨XlV,(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XlV,XlV⟩,(R u128 (zu 61 1 [60,63,57] (by decide)) 128)⟩,⟨⟨(R u80 XlW 80),(R (R Xtn u63 63) u127 127),(R u80 XlW 80),(R u80 XlW 80)⟩,⟨(R (R Xgt u87 87) u127 127),(zp false [17,51] [46] 0 1 (by decide)),(R (R Xgt u87 87) u127 127),(R (R Xgt u87 87) u127 127)⟩,⟨Xgu,(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),Xgu,Xgu⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xby,(zb 33 0 (by decide)),Xby,Xby⟩,⟨(R u113 Xbz 113),(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),(R u113 Xbz 113),(R u113 Xbz 113)⟩,⟨XlX,(R (R (R (zp false [23,29] [46] 0 1 (by decide)) u30 30) u88 88) u94 94),XlX,XlX⟩,⟨(R u49 Xgv 49),Xto,(R u49 Xgv 49),(R u49 Xgv 49)⟩⟩,⟨⟨XbA,Xtp,XbA,XbA⟩,⟨(R u23 XbB 23),Xtq,(R u23 XbB 23),(R u23 XbB 23)⟩,⟨XlY,Xtr,XlY,XlY⟩,bk113.2.2.1.2.1⟩,⟨⟨(R XlZ u16 16),(R (R Xts u63 63) u127 127),(R XlZ u16 16),(R XlZ u16 16)⟩,⟨Xgw,(R (R Xtt u63 63) u127 127),Xgw,Xgw⟩,⟨Xgx,(zp false [6,30,57] [] 0 0 (by decide)),Xgx,Xgx⟩,Xtu⟩,⟨⟨(R u80 Xma 80),(zp true [7,26,47] [] 0 0 (by decide)),(R u80 Xma 80),(R u80 Xma 80)⟩,⟨Xgy,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Xgy,Xgy⟩,⟨(R u60 Xgz 60),(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u60 Xgz 60),(R u60 Xgz 60)⟩,Xtv⟩⟩,⟨⟨⟨XbC,(zb 39 1 (by decide)),XbC,XbC⟩,⟨XbD,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),XbD,XbD⟩,⟨XgA,(R (R (zp false [29,33] [40] 0 0 (by decide)) u30 30) u94 94),XgA,XgA⟩,bk49.1.2.1.2.2.2⟩,⟨⟨XbE,Xtx,XbE,XbE⟩,⟨XbF,(R (R Xty u63 63) u127 127),XbF,XbF⟩,⟨XgB,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u70 70) u88 88),XgB,XgB⟩,(R u120 (zu 53 1 [52,55,61] (by decide)) 120)⟩,⟨⟨XbG,(zp true [37,38] [32] 0 1 (by decide)),XbG,XbG⟩,⟨Xmb,(R (R Xtz u63 63) u127 127),Xmb,Xmb⟩,⟨Xmc,(R (R XtA u30 30) u94 94),Xmc,Xmc⟩,(R u60 bk43.2.2.2.1.2.2 60)⟩,⟨⟨XbH,(R (R XtC u63 63) u127 127),XbH,XbH⟩,⟨(R XgC u30 30),(zp false [6,18] [40] 1 0 (by decide)),(R XgC u30 30),(R XgC u30 30)⟩,⟨Xmd,(R (R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xmd,Xmd⟩,XtD⟩⟩,⟨⟨⟨XbI,XtE,XbI,XbI⟩,⟨(R XbJ u87 87),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R XbJ u87 87),(R XbJ u87 87)⟩,⟨XgD,(zp false [51,57] [40] 1 0 (by decide)),XgD,XgD⟩,bk113.2.1.1.1.1⟩,⟨⟨XbK,(R XtG u78 78),XbK,XbK⟩,⟨(R u23 XgE 23),(R (R XtH u63 63) u127 127),(R u23 XgE 23),(R u23 XgE 23)⟩,⟨Xme,(R (R (zp false [5,27,39] [] 0 0 (by decide)) u28 28) u70 70),Xme,Xme⟩,(zs 54 (by decide))⟩,⟨⟨XbL,(R (R XtI u63 63) u127 127),XbL,XbL⟩,⟨(R Xmf u94 94),(zp true [31,35,41] [] 0 0 (by decide)),(R Xmf u94 94),(R Xmf u94 94)⟩,⟨Xmg,(R (R XtJ u30 30) u94 94),Xmg,Xmg⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R XbM u16 16),XtL,(R XbM u16 16),(R XbM u16 16)⟩,⟨XgF,(zp false [9,33] [40] 1 0 (by decide)),XgF,XgF⟩,⟨XgG,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XgG,XgG⟩,XtM⟩⟩,⟨⟨⟨Xmh,(zb 57 4 (by decide)),Xmh,Xmh⟩,⟨XbN,(R (R (R XtN u63 63) u78 78) u127 127),XbN,XbN⟩,⟨Xmi,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),Xmi,Xmi⟩,XtO⟩,⟨⟨(R XbO u87 87),XtP,(R XbO u87 87),(R XbO u87 87)⟩,⟨(R u23 XgH 23),(R (R XtQ u63 63) u127 127),(R u23 XgH 23),(R u23 XgH 23)⟩,⟨XgI,(zp false [6,18,53] [] 0 0 (by decide)),XgI,XgI⟩,bk113.2.2.2.2.1.1⟩,⟨⟨XbP,(R (R (R XtS u63 63) u78 78) u127 127),XbP,XbP⟩,⟨XgJ,(R (R XtT u63 63) u127 127),XgJ,XgJ⟩,⟨Xmj,(R (R XtU u30 30) u94 94),Xmj,Xmj⟩,(R u128 XtV 128)⟩,⟨⟨(R u80 Xmk 80),(zp true [11,28,41] [] 0 0 (by decide)),(R u80 Xmk 80),(R u80 Xmk 80)⟩,⟨(R (R (R Xml u16 16) u28 28) u30 30),(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),(R (R (R Xml u16 16) u28 28) u30 30),(R (R (R Xml u16 16) u28 28) u30 30)⟩,⟨(R XgK u78 78),(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),(R XgK u78 78),(R XgK u78 78)⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xmm,(zb 33 5 (by decide)),Xmm,Xmm⟩,⟨Xmn,(R XtW u78 78),Xmn,Xmn⟩,⟨XgL,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),XgL,XgL⟩,bk113.1.1.1.1.2.2⟩,⟨⟨XbQ,XtY,XbQ,XbQ⟩,⟨(R XbR u87 87),XtZ,(R XbR u87 87),(R XbR u87 87)⟩,⟨XgM,Xua,XgM,XgM⟩,bk113.2.2.2.1.1⟩,⟨⟨(R u80 Xmo 80),Xub,(R u80 Xmo 80),(R u80 Xmo 80)⟩,⟨Xmp,Xuc,Xmp,Xmp⟩,⟨(R u120 XgN 120),(R (R Xud u30 30) u94 94),(R u120 XgN 120),(R u120 XgN 120)⟩,Xue⟩,⟨⟨(R u80 Xmq 80),Xuf,(R u80 Xmq 80),(R u80 Xmq 80)⟩,⟨XgO,(zp false [3,30] [46] 0 1 (by decide)),XgO,XgO⟩,⟨XgP,(R (R Xug u30 30) u94 94),XgP,XgP⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨XbS,(zb 41 3 (by decide)),XbS,XbS⟩,⟨XbT,(R Xuh u78 78),XbT,XbT⟩,⟨XgQ,(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94),XgQ,XgQ⟩,bk49.1.2.2.2.1⟩,⟨⟨Xmr,Xuj,Xmr,Xmr⟩,⟨XbU,(R (R Xuk u63 63) u127 127),XbU,XbU⟩,⟨(R XgR u70 70),(R (R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),(R XgR u70 70),(R XgR u70 70)⟩,Xul⟩,⟨⟨XbV,(R (R Xum u63 63) u127 127),XbV,XbV⟩,⟨(R (R XgS u28 28) u30 30),(R (R Xun u63 63) u127 127),(R (R XgS u28 28) u30 30),(R (R XgS u28 28) u30 30)⟩,⟨Xms,Xuo,Xms,Xms⟩,(R (R Xup u124 124) u127 127)⟩,⟨⟨XbW,(R Xuq u78 78),XbW,XbW⟩,⟨Xmt,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),Xmt,Xmt⟩,⟨XgT,(R (zp false [23,30,39] [] 0 0 (by decide)) u88 88),XgT,XgT⟩,Xur⟩⟩,⟨⟨⟨XbX,(zb 48 1 (by decide)),XbX,XbX⟩,⟨XbY,(R Xus u78 78),XbY,XbY⟩,⟨XgU,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),XgU,XgU⟩,bk49.2.1.1.2.2.2⟩,⟨⟨XbZ,Xuu,XbZ,XbZ⟩,⟨(R u23 Xmu 23),(zp true [19,35,37] [] 0 0 (by decide)),(R u23 Xmu 23),(R u23 Xmu 23)⟩,⟨XgV,(R (R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XgV,XgV⟩,(R u120 (zu 55 1 [54,53,51] (by decide)) 120)⟩,⟨⟨(R Xca u78 78),(R (R Xuv u63 63) u127 127),(R Xca u78 78),(R Xca u78 78)⟩,⟨(R Xmv u94 94),(zp true [31,37,61] [] 0 0 (by decide)),(R Xmv u94 94),(R Xmv u94 94)⟩,⟨XgW,Xuw,XgW,XgW⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u80 Xmw 80),(zp true [11,19,37] [] 0 0 (by decide)),(R u80 Xmw 80),(R u80 Xmw 80)⟩,⟨(R u23 XgX 23),(zp false [17,18] [46] 0 1 (by decide)),(R u23 XgX 23),(R u23 XgX 23)⟩,⟨XgY,(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XgY,XgY⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Xmx,Xuy,Xmx,Xmx⟩,⟨Xcb,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),Xcb,Xcb⟩,⟨XgZ,(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),XgZ,XgZ⟩,(R u60 Xuz 60)⟩,⟨⟨Xmy,(R (R (zp true [19,62] [16] 1 0 (by decide)) u63 63) u127 127),Xmy,Xmy⟩,⟨Xmz,(R (R (zp true [21,38,62] [] 0 0 (by decide)) u63 63) u127 127),Xmz,Xmz⟩,⟨XmA,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),XmA,XmA⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Xcc,(zp true [7,14,47] [] 0 0 (by decide)),Xcc,Xcc⟩,⟨XmB,(zp true [38,41,47] [] 0 0 (by decide)),XmB,XmB⟩,⟨XmC,(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),XmC,XmC⟩,(R u128 (R u120 XuB 120) 128)⟩,⟨⟨(R u80 (R XmD u78 78) 80),(zp true [11,31,41] [] 0 0 (by decide)),(R u80 (R XmD u78 78) 80),(R u80 (R XmD u78 78) 80)⟩,⟨(R (R (R (R XmE u16 16) u28 28) u30 30) u64 64),(zp false [18,30] [46] 0 1 (by decide)),(R (R (R (R XmE u16 16) u28 28) u30 30) u64 64),(R (R (R (R XmE u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 XmF 109),(R (R XuC u30 30) u94 94),(R u109 XmF 109),(R u109 XmF 109)⟩,XuD⟩⟩⟩⟩,⟨⟨⟨⟨⟨XmG,XuE,XmG,XmG⟩,⟨(R u49 Xcd 49),(R (R XuF u63 63) u127 127),(R u49 Xcd 49),(R u49 Xcd 49)⟩,⟨(R u49 Xha 49),(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),(R u49 Xha 49),(R u49 Xha 49)⟩,⟨(R Xhb u16 16),(R (R XuG u30 30) u94 94),(R Xhb u16 16),(R Xhb u16 16)⟩⟩,⟨⟨Xce,XuH,Xce,Xce⟩,⟨(R Xcf u88 88),(R (R XuI u63 63) u127 127),(R Xcf u88 88),(R Xcf u88 88)⟩,⟨Xhc,(R (zp false [3,27,51] [] 0 0 (by decide)) u28 28),Xhc,Xhc⟩,(R u120 (zu 51 1 [49,55,35] (by decide)) 120)⟩,⟨⟨XmH,(zp true [25,41] [32] 0 1 (by decide)),XmH,XmH⟩,⟨Xhd,(R (R XuJ u63 63) u127 127),Xhd,Xhd⟩,⟨(R u120 Xhe 120),(R (zp false [6,27,39] [] 0 0 (by decide)) u28 28),(R u120 Xhe 120),(R u120 Xhe 120)⟩,(R u60 XuK 60)⟩,⟨⟨Xcg,(R (R XuL u63 63) u127 127),Xcg,Xcg⟩,⟨XmI,(R (R XuM u63 63) u127 127),XmI,XmI⟩,⟨(R u60 Xhf 60),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u88 88),(R u60 Xhf 60),(R u60 Xhf 60)⟩,XuN⟩⟩,⟨⟨⟨Xch,XuO,Xch,Xch⟩,⟨Xci,(R (R (R XuP u63 63) u78 78) u127 127),Xci,Xci⟩,⟨Xhg,(R (zp false [27,39] [40] 0 0 (by decide)) u28 28),Xhg,Xhg⟩,bk113.1.2.1.1.1⟩,⟨⟨XmJ,(zp true [7,37] [32] 0 1 (by decide)),XmJ,XmJ⟩,⟨Xcj,XuR,Xcj,Xcj⟩,⟨XmK,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u70 70) u88 88),XmK,XmK⟩,XuS⟩,⟨⟨Xck,(R (R (zp true [31,62] [16] 0 0 (by decide)) u63 63) u127 127),Xck,Xck⟩,⟨Xhh,XuT,Xhh,Xhh⟩,⟨(R u45 XmL 45),(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u45 XmL 45),(R u45 XmL 45)⟩,(R XuU u124 124)⟩,⟨⟨(R u80 XmM 80),(zp true [7,31,61] [] 0 0 (by decide)),(R u80 XmM 80),(R u80 XmM 80)⟩,⟨(R Xhi u124 124),(R (R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u70 70) u94 94),(R Xhi u124 124),(R Xhi u124 124)⟩,⟨Xhj,(R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u88 88),Xhj,Xhj⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨XmN,XuV,XmN,XmN⟩,⟨XmO,(R XuW u78 78),XmO,XmO⟩,⟨Xhk,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),Xhk,Xhk⟩,bk113.1.2.2.1.1⟩,⟨⟨XmP,(R XuX u78 78),XmP,XmP⟩,⟨(R (R (R Xhl u70 70) u88 88) u94 94),(zp true [19,25,37] [] 0 0 (by decide)),(R (R (R Xhl u70 70) u88 88) u94 94),(R (R (R Xhl u70 70) u88 88) u94 94)⟩,⟨Xhm,(R (R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u70 70) u88 88) u94 94),Xhm,Xhm⟩,(R u120 XuY 120)⟩,⟨⟨Xcl,XuZ,Xcl,Xcl⟩,⟨Xhn,(R (R Xva u63 63) u127 127),Xhn,Xhn⟩,⟨Xho,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Xho,Xho⟩,(R (R u60 (R Xvb u28 28) 60) u64 64)⟩,⟨⟨(R (R XmQ u16 16) u30 30),(R Xvc u78 78),(R (R XmQ u16 16) u30 30),(R (R XmQ u16 16) u30 30)⟩,⟨(R Xhp u94 94),(zp false [6,54] [40] 1 0 (by decide)),(R Xhp u94 94),(R Xhp u94 94)⟩,⟨XmR,(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),XmR,XmR⟩,(zb 13 5 (by decide))⟩⟩,⟨⟨⟨Xcm,Xvd,Xcm,Xcm⟩,⟨Xcn,(R Xve u78 78),Xcn,Xcn⟩,⟨XmS,Xvf,XmS,XmS⟩,bk113.2.1.2.1.2.1⟩,⟨⟨Xco,Xvh,Xco,Xco⟩,⟨(R u23 XmT 23),(R (R Xvi u63 63) u127 127),(R u23 XmT 23),(R u23 XmT 23)⟩,⟨Xhq,(R (R (R (zp false [5,29,57] [] 0 0 (by decide)) u30 30) u70 70) u94 94),Xhq,Xhq⟩,(R u128 (R u120 Xvj 120) 128)⟩,⟨⟨Xcp,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Xcp,Xcp⟩,⟨(R Xhr u28 28),(R (R Xvk u63 63) u127 127),(R Xhr u28 28),(R Xhr u28 28)⟩,⟨Xhs,(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),Xhs,Xhs⟩,(R (R Xvl u30 30) u64 64)⟩,⟨⟨Xcq,Xvm,Xcq,Xcq⟩,⟨Xht,(zp false [17,30] [40] 1 0 (by decide)),Xht,Xht⟩,⟨Xhu,(R (zp false [27,30,54] [] 0 0 (by decide)) u28 28),Xhu,Xhu⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xcr,Xvn,Xcr,Xcr⟩,⟨(R u113 Xcs 113),(R (R Xvo u63 63) u127 127),(R u113 Xcs 113),(R u113 Xcs 113)⟩,⟨(R u113 Xhv 113),(R (R (zp false [23,27] [40] 1 0 (by decide)) u28 28) u88 88),(R u113 Xhv 113),(R u113 Xhv 113)⟩,⟨(R u128 (R u80 XmU 80) 128),Xvp,(R u128 (R u80 XmU 80) 128),(R u128 (R u80 XmU 80) 128)⟩⟩,⟨⟨Xct,Xvq,Xct,Xct⟩,⟨Xcu,Xvr,Xcu,Xcu⟩,⟨Xhw,(R (R Xvs u30 30) u94 94),Xhw,Xhw⟩,(R Xvt u124 124)⟩,⟨⟨(R XmV u16 16),(zp true [26,37] [32] 0 1 (by decide)),(R XmV u16 16),(R XmV u16 16)⟩,⟨Xhx,Xvu,Xhx,Xhx⟩,⟨(R u120 Xhy 120),(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u120 Xhy 120),(R u120 Xhy 120)⟩,(R u60 (zu 57 0 [59,49,41] (by decide)) 60)⟩,⟨⟨(R (R Xcv u16 16) u28 28),(R (R Xvv u63 63) u127 127),(R (R Xcv u16 16) u28 28),(R (R Xcv u16 16) u28 28)⟩,⟨Xhz,(zp false [3,9] [40] 1 0 (by decide)),Xhz,Xhz⟩,⟨XhA,(R (zp false [20,27,53] [] 0 0 (by decide)) u28 28),XhA,XhA⟩,XeY⟩⟩,⟨⟨⟨Xcw,Xvw,Xcw,Xcw⟩,⟨Xcx,(R Xvx u78 78),Xcx,Xcx⟩,⟨XhB,(R (zp false [27,54] [46] 0 1 (by decide)) u28 28),XhB,XhB⟩,bk113.1.2.1.1.2.1⟩,⟨⟨Xcy,(R (R (zp true [7,62] [32] 0 0 (by decide)) u63 63) u127 127),Xcy,Xcy⟩,⟨Xcz,Xvy,Xcz,Xcz⟩,⟨XmW,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),XmW,XmW⟩,(zu 53 0 [61,37,21] (by decide))⟩,⟨⟨XcA,Xvz,XcA,XcA⟩,⟨XhC,XvA,XhC,XhC⟩,⟨(R u109 XmX 109),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u109 XmX 109),(R u109 XmX 109)⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨XcB,(zp true [7,37,47] [] 0 0 (by decide)),XcB,XcB⟩,⟨(R XmY u30 30),(zp false [6,9] [40] 1 0 (by decide)),(R XmY u30 30),(R XmY u30 30)⟩,⟨XhD,(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XhD,XhD⟩,(zb 9 5 (by decide))⟩⟩,⟨⟨⟨XmZ,XvB,XmZ,XmZ⟩,⟨Xna,(R XvC u78 78),Xna,Xna⟩,⟨XhE,(zp false [30,51] [46] 0 1 (by decide)),XhE,XhE⟩,bk113.1.2.2.2.2.1⟩,⟨⟨Xnb,(R XvE u78 78),Xnb,Xnb⟩,⟨(R u23 XhF 23),XvF,(R u23 XhF 23),(R u23 XhF 23)⟩,⟨XhG,(R (R (zp false [5,24,27] [] 0 0 (by decide)) u28 28) u70 70),XhG,XhG⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨XcC,(zp true [47,61] [32] 0 1 (by decide)),XcC,XcC⟩,⟨XhH,(R (R XvG u63 63) u127 127),XhH,XhH⟩,⟨XhI,(R (zp false [17,27,51] [] 0 0 (by decide)) u28 28),XhI,XhI⟩,bk45.2.2.2.1.2.1⟩,⟨⟨(R (R Xnc u16 16) u30 30),(zp true [11,14,25] [] 0 0 (by decide)),(R (R Xnc u16 16) u30 30),(R (R Xnc u16 16) u30 30)⟩,⟨XhJ,(R (zp false [9,27] [40] 1 0 (by decide)) u28 28),XhJ,XhJ⟩,⟨XhK,(R (R XvI u30 30) u94 94),XhK,XhK⟩,XvJ⟩⟩,⟨⟨⟨XcD,(zb 53 4 (by decide)),XcD,XcD⟩,⟨XcE,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),XcE,XcE⟩,⟨Xnd,(R (zp false [3,18,27] [] 0 0 (by decide)) u28 28),Xnd,Xnd⟩,bk113.2.1.1.1.2.2⟩,⟨⟨(R XcF u87 87),(R (R (zp true [14,62] [32] 0 0 (by decide)) u63 63) u127 127),(R XcF u87 87),(R XcF u87 87)⟩,⟨(R u23 Xne 23),XvL,(R u23 Xne 23),(R u23 Xne 23)⟩,⟨XhL,(R (zp false [5,39,57] [] 0 0 (by decide)) u70 70),XhL,XhL⟩,(R u120 (R XvM u88 88) 120)⟩,⟨⟨XcG,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),XcG,XcG⟩,⟨XhM,(R (R XvN u63 63) u127 127),XhM,XhM⟩,⟨Xnf,(R (zp false [18,27,30] [] 0 0 (by decide)) u28 28),Xnf,Xnf⟩,(R u128 (zu 61 1 [60,63,53] (by decide)) 128)⟩,⟨⟨(R u80 Xng 80),XvO,(R u80 Xng 80),(R u80 Xng 80)⟩,⟨(R (R XhN u87 87) u127 127),(zp false [17,53] [40] 1 0 (by decide)),(R (R XhN u87 87) u127 127),(R (R XhN u87 87) u127 127)⟩,⟨XhO,(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94),XhO,XhO⟩,XvP⟩⟩⟩,⟨⟨⟨⟨XcH,XvQ,XcH,XcH⟩,⟨XcI,(R XvR u78 78),XcI,XcI⟩,⟨XhP,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),XhP,XhP⟩,bk113.1.1.1.2.1⟩,⟨⟨XcJ,XvT,XcJ,XcJ⟩,⟨Xnh,(zp true [14,25,38] [] 0 0 (by decide)),Xnh,Xnh⟩,⟨XhQ,XvU,XhQ,XhQ⟩,bk113.2.2.1.1.2.2⟩,⟨⟨(R u80 Xni 80),(R (R XvW u63 63) u127 127),(R u80 Xni 80),(R u80 Xni 80)⟩,⟨XhR,(R (R XvX u63 63) u127 127),XhR,XhR⟩,⟨(R u120 XhS 120),(zp false [6,39,54] [] 0 0 (by decide)),(R u120 XhS 120),(R u120 XhS 120)⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨Xnj,XvY,Xnj,Xnj⟩,⟨XhT,(R (zp false [3,27] [46] 0 1 (by decide)) u28 28),XhT,XhT⟩,⟨XhU,(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),XhU,XhU⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨Xnk,(zb 41 0 (by decide)),Xnk,Xnk⟩,⟨XcK,(R XvZ u78 78),XcK,XcK⟩,⟨XhV,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),XhV,XhV⟩,bk49.1.2.2.1.1⟩,⟨⟨(R Xnl u70 70),Xwb,(R Xnl u70 70),(R Xnl u70 70)⟩,⟨XcL,(R (R Xwc u63 63) u127 127),XcL,XcL⟩,⟨XhW,(R (R (zp false [5,17,27] [] 0 0 (by decide)) u28 28) u70 70),XhW,XhW⟩,(R u120 Xwd 120)⟩,⟨⟨XcM,Xwe,XcM,XcM⟩,⟨(R (R XhX u28 28) u30 30),(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R XhX u28 28) u30 30),(R (R XhX u28 28) u30 30)⟩,⟨XhY,(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),XhY,XhY⟩,(R u60 bk43.2.2.2.1.2.1 60)⟩,⟨⟨XcN,(zp true [7,47,61] [] 0 0 (by decide)),XcN,XcN⟩,⟨(R Xnm u30 30),(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),(R Xnm u30 30),(R Xnm u30 30)⟩,⟨Xnn,(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xnn,Xnn⟩,Xwg⟩⟩,⟨⟨⟨XcO,Xwh,XcO,XcO⟩,⟨Xno,(R (R (R Xwi u63 63) u78 78) u127 127),Xno,Xno⟩,⟨XhZ,(R (R (zp false [3,5,27] [] 0 0 (by decide)) u28 28) u70 70),XhZ,XhZ⟩,bk113.1.2.2.2.2.2⟩,⟨⟨(R u23 XcP 23),(R Xwk u78 78),(R u23 XcP 23),(R u23 XcP 23)⟩,⟨(R u23 Xia 23),(zp true [19,31,35] [] 0 0 (by decide)),(R u23 Xia 23),(R u23 Xia 23)⟩,⟨Xnp,(R (R (zp false [5,27,53] [] 0 0 (by decide)) u28 28) u70 70),Xnp,Xnp⟩,(R u120 Xwl 120)⟩,⟨⟨(R XcQ u78 78),(R (R Xwm u63 63) u127 127),(R XcQ u78 78),(R XcQ u78 78)⟩,⟨(R Xnq u94 94),Xwn,(R Xnq u94 94),(R Xnq u94 94)⟩,⟨Xnr,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xnr,Xnr⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R XcR u16 16),Xwp,(R XcR u16 16),(R XcR u16 16)⟩,⟨(R u23 Xib 23),(zp false [9,51] [40] 1 0 (by decide)),(R u23 Xib 23),(R u23 Xib 23)⟩,⟨Xic,(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xic,Xic⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨XcS,(zc 2 (by decide)),XcS,XcS⟩,⟨Xns,(R Xwq u78 78),Xns,Xns⟩,⟨Xid,(R (R (zp false [3,23,27] [] 0 0 (by decide)) u28 28) u88 88),Xid,Xid⟩,Xwr⟩,⟨⟨XcT,(zp true [19,41] [32] 0 0 (by decide)),XcT,XcT⟩,⟨(R u23 Xie 23),(R (R Xws u63 63) u127 127),(R u23 Xie 23),(R u23 Xie 23)⟩,⟨Xif,(R (R Xwt u30 30) u94 94),Xif,Xif⟩,bk113.2.2.2.1.2.1⟩,⟨⟨XcU,(zp true [7,14,21] [] 0 0 (by decide)),XcU,XcU⟩,⟨Xig,(R (R Xwv u63 63) u127 127),Xig,Xig⟩,⟨Xnt,(R (R Xww u30 30) u94 94),Xnt,Xnt⟩,(R Xwx u94 94)⟩,⟨⟨(R u80 Xnu 80),(R (R Xwy u63 63) u127 127),(R u80 Xnu 80),(R u80 Xnu 80)⟩,⟨(R (R (R (R Xih u16 16) u28 28) u30 30) u64 64),(R (zp false [18,27] [46] 0 1 (by decide)) u28 28),(R (R (R (R Xih u16 16) u28 28) u30 30) u64 64),(R (R (R (R Xih u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Xnv 45),(R (R Xwz u30 30) u94 94),(R u45 Xnv 45),(R u45 Xnv 45)⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨XcV,(zb 35 1 (by decide)),XcV,XcV⟩,⟨Xnw,(R XwA u78 78),Xnw,Xnw⟩,⟨Xnx,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),Xnx,Xnx⟩,bk113.1.1.1.1.2.1⟩,⟨⟨XcW,(zp true [7,19] [32] 0 1 (by decide)),XcW,XcW⟩,⟨(R XcX u87 87),XwC,(R XcX u87 87),(R XcX u87 87)⟩,⟨Xny,XwD,Xny,Xny⟩,bk113.2.2.1.2.2.2⟩,⟨⟨(R (R XcY u70 70) u88 88),XwE,(R (R XcY u70 70) u88 88),(R (R XcY u70 70) u88 88)⟩,⟨Xii,(R (R XwF u63 63) u127 127),Xii,Xii⟩,⟨Xij,(R (zp false [9,20,27] [] 0 0 (by decide)) u28 28),Xij,Xij⟩,XwG⟩,⟨⟨(R u80 Xnz 80),(R (R XwH u63 63) u127 127),(R u80 Xnz 80),(R u80 Xnz 80)⟩,⟨Xik,(zp false [3,51] [46] 0 1 (by decide)),Xik,Xik⟩,⟨Xil,(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xil,Xil⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨XcZ,XwI,XcZ,XcZ⟩,⟨Xda,(R XwJ u78 78),Xda,Xda⟩,⟨Xim,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),Xim,Xim⟩,bk49.1.2.2.1.2.2⟩,⟨⟨Xdb,(R (R XwK u63 63) u127 127),Xdb,Xdb⟩,⟨(R (R (R Xdc u70 70) u88 88) u94 94),(zp true [14,47,61] [] 0 0 (by decide)),(R (R (R Xdc u70 70) u88 88) u94 94),(R (R (R Xdc u70 70) u88 88) u94 94)⟩,⟨(R Xin u70 70),(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),(R Xin u70 70),(R Xin u70 70)⟩,(R u120 (zu 53 1 [55,49,61] (by decide)) 120)⟩,⟨⟨Xdd,(R (R XwL u63 63) u127 127),Xdd,Xdd⟩,⟨Xio,(R (R XwM u63 63) u127 127),Xio,Xio⟩,⟨XnA,(R (zp false [17,20,27] [] 0 0 (by decide)) u28 28),XnA,XnA⟩,(R (R u60 XwN 60) u64 64)⟩,⟨⟨Xde,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Xde,Xde⟩,⟨XnB,(R (R (zp false [6,29] [46] 0 1 (by decide)) u30 30) u94 94),XnB,XnB⟩,⟨XnC,(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),XnC,XnC⟩,XwO⟩⟩,⟨⟨⟨Xdf,(zb 48 3 (by decide)),Xdf,Xdf⟩,⟨XnD,(R XwP u78 78),XnD,XnD⟩,⟨Xip,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),Xip,Xip⟩,bk49.2.1.1.1.2.2⟩,⟨⟨XnE,XwQ,XnE,XnE⟩,⟨(R u23 XnF 23),(R (R XwR u63 63) u127 127),(R u23 XnF 23),(R u23 XnF 23)⟩,⟨Xiq,(R (R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u70 70) u94 94),Xiq,Xiq⟩,(R u128 (R u120 XwS 120) 128)⟩,⟨⟨(R Xdg u78 78),(zp true [7,11,14] [] 0 0 (by decide)),(R Xdg u78 78),(R Xdg u78 78)⟩,⟨Xir,(R (R XwT u63 63) u127 127),Xir,Xir⟩,⟨Xis,(zp false [17,33,51] [] 0 0 (by decide)),Xis,Xis⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u80 XnG 80),XwV,(R u80 XnG 80),(R u80 XnG 80)⟩,⟨Xit,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Xit,Xit⟩,⟨Xiu,(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xiu,Xiu⟩,(zb 19 5 (by decide))⟩⟩,⟨⟨⟨Xdh,XwW,Xdh,Xdh⟩,⟨Xdi,(R (R (R XwX u63 63) u78 78) u127 127),Xdi,Xdi⟩,⟨Xiv,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Xiv,Xiv⟩,(R XwY u56 56)⟩,⟨⟨Xdj,(R (R XwZ u63 63) u127 127),Xdj,Xdj⟩,⟨XnH,(R (R Xxa u63 63) u127 127),XnH,XnH⟩,⟨Xiw,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),Xiw,Xiw⟩,Xxb⟩,⟨⟨Xdk,Xxc,Xdk,Xdk⟩,⟨XnI,(R (R Xxd u63 63) u127 127),XnI,XnI⟩,⟨(R u107 Xix 107),(zp false [18,33,39] [] 0 0 (by decide)),(R u107 Xix 107),(R u107 Xix 107)⟩,(R u128 (R (R Xxe u124 124) u127 127) 128)⟩,⟨⟨(R u80 (R XnJ u78 78) 80),Xxf,(R u80 (R XnJ u78 78) 80),(R u80 (R XnJ u78 78) 80)⟩,⟨(R u128 Xiy 128),(zp false [18,51] [46] 0 1 (by decide)),(R u128 Xiy 128),(R u128 Xiy 128)⟩,⟨(R u109 XnK 109),(R (R Xxg u30 30) u94 94),(R u109 XnK 109),(R u109 XnK 109)⟩,Xxh⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xdl 1),Xxi,(R u1 Xdl 1),(R u1 Xdl 1)⟩,⟨(R u49 Xdm 49),(R (R Xxj u63 63) u127 127),(R u49 Xdm 49),(R u49 Xdm 49)⟩,⟨(R u49 Xiz 49),(R (R (zp false [20,29] [46] 0 1 (by decide)) u30 30) u94 94),(R u49 Xiz 49),(R u49 Xiz 49)⟩,⟨(R (R XiA u16 16) u64 64),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),(R (R XiA u16 16) u64 64),(R (R XiA u16 16) u64 64)⟩⟩,⟨⟨XnL,Xxk,XnL,XnL⟩,⟨XnM,Xxl,XnM,XnM⟩,⟨XnN,(R (R Xxm u30 30) u94 94),XnN,XnN⟩,(R u120 (zu 51 1 [49,55,19] (by decide)) 120)⟩,⟨⟨Xdn,(zp true [25,61] [32] 0 1 (by decide)),Xdn,Xdn⟩,⟨XiB,(zp true [25,28,41] [] 0 0 (by decide)),XiB,XiB⟩,⟨XiC,(R (zp false [6,27,54] [] 0 0 (by decide)) u28 28),XiC,XiC⟩,(R u60 Xxn 60)⟩,⟨⟨XnO,(R (R Xxo u63 63) u127 127),XnO,XnO⟩,⟨XnP,(R (R Xxp u63 63) u127 127),XnP,XnP⟩,⟨XiD,(R (R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XiD,XiD⟩,XeM⟩⟩,⟨⟨⟨Xdo,(zb 37 2 (by decide)),Xdo,Xdo⟩,⟨XnQ,(R Xxq u78 78),XnQ,XnQ⟩,⟨XiE,(R (zp false [27,51] [46] 0 1 (by decide)) u28 28),XiE,XiE⟩,bk113.1.1.2.2.2.2⟩,⟨⟨Xdp,Xxs,Xdp,Xdp⟩,⟨XnR,(zp true [14,28,35] [] 0 0 (by decide)),XnR,XnR⟩,⟨XnS,(R (R (zp false [5,6,27] [] 0 0 (by decide)) u28 28) u70 70),XnS,XnS⟩,Xxt⟩,⟨⟨XnT,(R (R Xxu u63 63) u127 127),XnT,XnT⟩,⟨XiF,(R (R Xxv u63 63) u127 127),XiF,XiF⟩,⟨(R u45 XnU 45),(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R u45 XnU 45),(R u45 XnU 45)⟩,(R Xxw u124 124)⟩,⟨⟨(R u80 XnV 80),(R (R Xxx u63 63) u127 127),(R u80 XnV 80),(R u80 XnV 80)⟩,⟨(R XiG u124 124),(R (R (R (zp false [5,29] [46] 0 1 (by decide)) u30 30) u70 70) u94 94),(R XiG u124 124),(R XiG u124 124)⟩,⟨XnW,(R (R (zp false [23,27,51] [] 0 0 (by decide)) u28 28) u88 88),XnW,XnW⟩,(zb 7 4 (by decide))⟩⟩,⟨⟨⟨XnX,Xxy,XnX,XnX⟩,⟨XnY,(R Xxz u78 78),XnY,XnY⟩,⟨XiH,(R (R (zp false [29,54] [46] 0 1 (by decide)) u30 30) u94 94),XiH,XiH⟩,bk113.1.2.2.1.2.1⟩,⟨⟨XnZ,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),XnZ,XnZ⟩,⟨(R u23 XiI 23),(zp true [19,25,47] [] 0 0 (by decide)),(R u23 XiI 23),(R u23 XiI 23)⟩,⟨XiJ,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u70 70) u88 88),XiJ,XiJ⟩,(R u120 XxA 120)⟩,⟨⟨Xdq,(R (R XxB u63 63) u127 127),Xdq,Xdq⟩,⟨XiK,(R (R XxC u63 63) u127 127),XiK,XiK⟩,⟨XiL,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),XiL,XiL⟩,(R (R u60 (R XxD u28 28) 60) u64 64)⟩,⟨⟨(R Xoa u16 16),(R XxE u78 78),(R Xoa u16 16),(R Xoa u16 16)⟩,⟨(R XiM u94 94),(zp false [6,54] [46] 0 1 (by decide)),(R XiM u94 94),(R XiM u94 94)⟩,⟨Xob,(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Xob,Xob⟩,XxF⟩⟩,⟨⟨⟨Xoc,(zb 51 5 (by decide)),Xoc,Xoc⟩,⟨Xdr,(R (R (R XxG u63 63) u78 78) u127 127),Xdr,Xdr⟩,⟨XiN,XxH,XiN,XiN⟩,bk113.2.1.2.1.1⟩,⟨⟨Xds,XxJ,Xds,Xds⟩,⟨(R u23 Xod 23),(R (R XxK u63 63) u127 127),(R u23 Xod 23),(R u23 Xod 23)⟩,⟨XiO,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),XiO,XiO⟩,(R u120 (zu 55 1 [53,51,39] (by decide)) 120)⟩,⟨⟨Xdt,(R XxL u78 78),Xdt,Xdt⟩,⟨(R XiP u28 28),(R (R XxM u63 63) u127 127),(R XiP u28 28),(R XiP u28 28)⟩,⟨XiQ,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),XiQ,XiQ⟩,(R (R XxN u30 30) u64 64)⟩,⟨⟨(R u80 Xoe 80),(zp true [11,25,31] [] 0 0 (by decide)),(R u80 Xoe 80),(R u80 Xoe 80)⟩,⟨XiR,(zp false [17,30] [46] 0 1 (by decide)),XiR,XiR⟩,⟨XiS,(R (zp false [27,39,57] [] 0 0 (by decide)) u28 28),XiS,XiS⟩,(zb 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xdu,XxO,Xdu,Xdu⟩,⟨(R u113 Xdv 113),(R (R XxP u63 63) u127 127),(R u113 Xdv 113),(R u113 Xdv 113)⟩,⟨XiT,(R (R (zp false [23,27] [46] 0 1 (by decide)) u28 28) u88 88),XiT,XiT⟩,⟨(R u128 (R u80 Xof 80) 128),XxQ,(R u128 (R u80 Xof 80) 128),(R u128 (R u80 Xof 80) 128)⟩⟩,⟨⟨Xog,XxR,Xog,Xog⟩,⟨(R u23 Xdw 23),(R (R XxS u63 63) u127 127),(R u23 Xdw 23),(R u23 Xdw 23)⟩,⟨XiU,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),XiU,XiU⟩,bk49.2.2.1.1.2.2⟩,⟨⟨(R Xoh u16 16),XxU,(R Xoh u16 16),(R Xoh u16 16)⟩,⟨Xoi,XxV,Xoi,Xoi⟩,⟨XiV,(R (R XxW u30 30) u94 94),XiV,XiV⟩,(R u60 XxX 60)⟩,⟨⟨(R (R Xdx u16 16) u28 28),XxY,(R (R Xdx u16 16) u28 28),(R (R Xdx u16 16) u28 28)⟩,⟨XiW,(zp false [3,17] [46] 0 1 (by decide)),XiW,XiW⟩,⟨(R u60 XiX 60),(R (zp false [20,27,57] [] 0 0 (by decide)) u28 28),(R u60 XiX 60),(R u60 XiX 60)⟩,(zb 2 0 (by decide))⟩⟩,⟨⟨⟨Xdy,XxZ,Xdy,Xdy⟩,⟨Xoj,(R (R (R Xya u63 63) u78 78) u127 127),Xoj,Xoj⟩,⟨XiY,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),XiY,XiY⟩,(R u113 Xyb 113)⟩,⟨⟨Xdz,(R (R Xyc u63 63) u127 127),Xdz,Xdz⟩,⟨Xok,Xyd,Xok,Xok⟩,⟨Xol,(R (R (zp false [5,9,27] [] 0 0 (by decide)) u28 28) u70 70),Xol,Xol⟩,(R Xye u56 56)⟩,⟨⟨XdA,(zp true [35,38] [32] 0 1 (by decide)),XdA,XdA⟩,⟨XiZ,(R (R Xyf u63 63) u127 127),XiZ,XiZ⟩,⟨(R u109 Xom 109),(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u109 Xom 109),(R u109 Xom 109)⟩,(R Xyg u124 124)⟩,⟨⟨XdB,(zp true [7,37,61] [] 0 0 (by decide)),XdB,XdB⟩,⟨(R Xon u30 30),(zp false [6,17] [40] 1 0 (by decide)),(R Xon u30 30),(R Xon u30 30)⟩,⟨Xja,(R (R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xja,Xja⟩,Xyh⟩⟩,⟨⟨⟨XdC,Xyi,XdC,XdC⟩,⟨(R XdD u87 87),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R XdD u87 87),(R XdD u87 87)⟩,⟨Xjb,(zp false [30,54] [46] 0 1 (by decide)),Xjb,Xjb⟩,bk113.1.2.2.2.1⟩,⟨⟨XdE,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),XdE,XdE⟩,⟨(R u23 Xjc 23),(R (R Xyk u63 63) u127 127),(R u23 Xjc 23),(R u23 Xjc 23)⟩,⟨Xoo,(R (R (R (R (zp false [5,27,29] [] 0 0 (by decide)) u28 28) u30 30) u70 70) u94 94),Xoo,Xoo⟩,Xyl⟩,⟨⟨XdF,(R (R Xym u63 63) u127 127),XdF,XdF⟩,⟨Xjd,(R (R Xyn u63 63) u127 127),Xjd,Xjd⟩,⟨Xje,(R (zp false [17,27,53] [] 0 0 (by decide)) u28 28),Xje,Xje⟩,bk45.2.2.2.1.1⟩,⟨⟨XdG,Xyp,XdG,XdG⟩,⟨Xjf,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),Xjf,Xjf⟩,⟨(R u109 Xjg 109),(R (R Xyq u30 30) u94 94),(R u109 Xjg 109),(R u109 Xjg 109)⟩,Xyr⟩⟩,⟨⟨⟨XdH,Xys,XdH,XdH⟩,⟨(R Xop u28 28),(R (R (R Xyt u63 63) u78 78) u127 127),(R Xop u28 28),(R Xop u28 28)⟩,⟨Xjh,(R (R Xyu u30 30) u94 94),Xjh,Xjh⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R XdI u87 87),(R (R Xyw u63 63) u127 127),(R XdI u87 87),(R XdI u87 87)⟩,⟨(R u23 Xji 23),(R (R Xyx u63 63) u127 127),(R u23 Xji 23),(R u23 Xji 23)⟩,⟨Xjj,(zp false [6,17,24] [] 0 0 (by decide)),Xjj,Xjj⟩,bk49.2.2.2.1.1⟩,⟨⟨Xoq,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Xoq,Xoq⟩,⟨Xjk,(R (R Xyz u63 63) u127 127),Xjk,Xjk⟩,⟨Xor,(R (zp false [18,27,39] [] 0 0 (by decide)) u28 28),Xor,Xor⟩,(R u128 XyA 128)⟩,⟨⟨(R u80 Xos 80),(R (R XyB u63 63) u127 127),(R u80 Xos 80),(R u80 Xos 80)⟩,⟨(R (R Xjl u87 87) u127 127),(zp false [17,54] [40] 1 0 (by decide)),(R (R Xjl u87 87) u127 127),(R (R Xjl u87 87) u127 127)⟩,⟨Xjm,(R (R XyC u30 30) u94 94),Xjm,Xjm⟩,XyD⟩⟩⟩,⟨⟨⟨⟨XdJ,(zb 33 2 (by decide)),XdJ,XdJ⟩,⟨XdK,(R XyE u78 78),XdK,XdK⟩,⟨Xot,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),Xot,Xot⟩,bk113.1.1.1.2.2.1⟩,⟨⟨XdL,(R (R XyF u63 63) u127 127),XdL,XdL⟩,⟨XdM,XyG,XdM,XdM⟩,⟨Xjn,XyH,Xjn,Xjn⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Xou,(R (R XyJ u63 63) u127 127),Xou,Xou⟩,⟨Xjo,(R (R XyK u63 63) u127 127),Xjo,Xjo⟩,⟨Xjp,(zp false [6,39,57] [] 0 0 (by decide)),Xjp,Xjp⟩,XyL⟩,⟨⟨(R u80 Xov 80),(R (R XyM u63 63) u127 127),(R u80 Xov 80),(R u80 Xov 80)⟩,⟨Xjq,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),Xjq,Xjq⟩,⟨Xjr,(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xjr,Xjr⟩,XyN⟩⟩,⟨⟨⟨XdN,XyO,XdN,XdN⟩,⟨XdO,(R (R (R XyP u63 63) u78 78) u127 127),XdO,XdO⟩,⟨Xjs,(R (R (zp false [29,33] [46] 0 1 (by decide)) u30 30) u94 94),Xjs,Xjs⟩,bk49.1.2.1.2.2.1⟩,⟨⟨Xow,XyR,Xow,Xow⟩,⟨XdP,(zp true [14,37,61] [] 0 0 (by decide)),XdP,XdP⟩,⟨(R Xjt u70 70),(R (R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),(R Xjt u70 70),(R Xjt u70 70)⟩,(R u120 XyS 120)⟩,⟨⟨XdQ,XyT,XdQ,XdQ⟩,⟨(R (R Xox u28 28) u30 30),XyU,(R (R Xox u28 28) u30 30),(R (R Xox u28 28) u30 30)⟩,⟨Xju,(R (zp false [17,18,27] [] 0 0 (by decide)) u28 28),Xju,Xju⟩,bk107.2.2.1.2.2.2⟩,⟨⟨XdR,(R (R XyW u63 63) u127 127),XdR,XdR⟩,⟨Xoy,(R (zp false [6,27] [40] 1 0 (by decide)) u28 28),Xoy,Xoy⟩,⟨Xjv,(R (R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xjv,Xjv⟩,XyX⟩⟩,⟨⟨⟨XdS,XyY,XdS,XdS⟩,⟨(R XdT u87 87),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R XdT u87 87),(R XdT u87 87)⟩,⟨Xjw,(R (R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u70 70) u94 94),Xjw,Xjw⟩,bk113.1.2.1.2.1⟩,⟨⟨(R u23 Xoz 23),(R (R (R Xza u63 63) u78 78) u127 127),(R u23 Xoz 23),(R u23 Xoz 23)⟩,⟨(R u23 Xjx 23),(zp true [19,31,37] [] 0 0 (by decide)),(R u23 Xjx 23),(R u23 Xjx 23)⟩,⟨Xjy,(R (R (zp false [5,27,57] [] 0 0 (by decide)) u28 28) u70 70),Xjy,Xjy⟩,(R u120 Xzb 120)⟩,⟨⟨(R XoA u78 78),(R (R (zp true [61,62] [16] 0 0 (by decide)) u63 63) u127 127),(R XoA u78 78),(R XoA u78 78)⟩,⟨XoB,(R (R Xzc u63 63) u127 127),XoB,XoB⟩,⟨XoC,(R (R Xzd u30 30) u94 94),XoC,XoC⟩,bk109.2.2.2.1.1⟩,⟨⟨(R XdU u16 16),(R (R Xzf u63 63) u127 127),(R XdU u16 16),(R XdU u16 16)⟩,⟨Xjz,(zp false [9,53] [40] 1 0 (by decide)),Xjz,Xjz⟩,⟨XjA,(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XjA,XjA⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨XoD,Xzg,XoD,XoD⟩,⟨XoE,(R Xzh u78 78),XoE,XoE⟩,⟨XjB,(R (R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XjB,XjB⟩,(R u60 Xzi 60)⟩,⟨⟨XoF,Xzj,XoF,XoF⟩,⟨(R u23 XjC 23),(R (R Xzk u63 63) u127 127),(R u23 XjC 23),(R u23 XjC 23)⟩,⟨(R XoG u56 56),(R (R (zp false [6,23,27] [] 0 0 (by decide)) u28 28) u88 88),(R XoG u56 56),(R XoG u56 56)⟩,bk113.2.2.2.2.2.1⟩,⟨⟨XdV,Xzl,XdV,XdV⟩,⟨XoH,(R (R Xzm u63 63) u127 127),XoH,XoH⟩,⟨XoI,(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),XoI,XoI⟩,(R u128 (R u120 Xzn 120) 128)⟩,⟨⟨(R u80 XoJ 80),(zp true [11,31,35] [] 0 0 (by decide)),(R u80 XoJ 80),(R u80 XoJ 80)⟩,⟨(R (R (R XoK u16 16) u30 30) u64 64),(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),(R (R (R XoK u16 16) u30 30) u64 64),(R (R (R XoK u16 16) u30 30) u64 64)⟩,⟨(R u45 XoL 45),(R (R Xzo u30 30) u94 94),(R u45 XoL 45),(R u45 XoL 45)⟩,Xzp⟩⟩⟩,⟨⟨⟨⟨XdW,Xzq,XdW,XdW⟩,⟨XdX,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),XdX,XdX⟩,⟨XoM,(R (R (R (zp false [27,29] [40] 0 0 (by decide)) u28 28) u30 30) u94 94),XoM,XoM⟩,bk113.1.1.2.1.2.2⟩,⟨⟨XdY,(zp true [7,26] [32] 0 1 (by decide)),XdY,XdY⟩,⟨(R XdZ u87 87),Xzs,(R XdZ u87 87),(R XdZ u87 87)⟩,⟨XjD,(zp false [3,39,51] [] 0 0 (by decide)),XjD,XjD⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Xea,Xzu,Xea,Xea⟩,⟨XjE,Xzv,XjE,XjE⟩,⟨(R u120 XjF 120),(R (R (zp false [9,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XjF 120),(R u120 XjF 120)⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨(R u80 XoN 80),(zp true [7,31,35] [] 0 0 (by decide)),(R u80 XoN 80),(R u80 XoN 80)⟩,⟨XjG,(zp false [3,54] [40] 1 0 (by decide)),XjG,XjG⟩,⟨XjH,(R (R (zp false [23,24,27] [] 0 0 (by decide)) u28 28) u88 88),XjH,XjH⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨Xeb,(zb 41 5 (by decide)),Xeb,Xeb⟩,⟨(R u23 Xec 23),(R Xzw u78 78),(R u23 Xec 23),(R u23 Xec 23)⟩,⟨XjI,(R (R (zp false [29,53] [40] 0 0 (by decide)) u30 30) u94 94),XjI,XjI⟩,bk49.1.2.2.1.2.1⟩,⟨⟨Xed,(R (R Xzx u63 63) u127 127),Xed,Xed⟩,⟨(R (R XjJ u88 88) u94 94),(R (R Xzy u63 63) u127 127),(R (R XjJ u88 88) u94 94),(R (R XjJ u88 88) u94 94)⟩,⟨(R XjK u70 70),(R (R (zp false [5,20,27] [] 0 0 (by decide)) u28 28) u70 70),(R XjK u70 70),(R XjK u70 70)⟩,(R u120 Xzz 120)⟩,⟨⟨Xee,(R (R XzA u63 63) u127 127),Xee,Xee⟩,⟨XjL,XzB,XjL,XjL⟩,⟨XoO,(R (R XzC u30 30) u94 94),XoO,XoO⟩,(R (R u60 (R XzD u28 28) 60) u64 64)⟩,⟨⟨Xef,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Xef,Xef⟩,⟨XoP,(zp false [6,30] [46] 0 1 (by decide)),XoP,XoP⟩,⟨XoQ,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),XoQ,XoQ⟩,XzE⟩⟩,⟨⟨⟨Xeg,XzF,Xeg,Xeg⟩,⟨XoR,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),XoR,XoR⟩,⟨XoS,XzG,XoS,XoS⟩,bk49.2.1.1.1.2.1⟩,⟨⟨Xeh,XzH,Xeh,Xeh⟩,⟨(R u23 XoT 23),(zp true [19,37,41] [] 0 0 (by decide)),(R u23 XoT 23),(R u23 XoT 23)⟩,⟨XjM,(R (R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u70 70) u94 94),XjM,XjM⟩,(R u120 (zu 55 1 [54,53,39] (by decide)) 120)⟩,⟨⟨Xei,(zp true [7,11,31] [] 0 0 (by decide)),Xei,Xei⟩,⟨(R XjN u28 28),XzI,(R XjN u28 28),(R XjN u28 28)⟩,⟨(R u43 XjO 43),XzJ,(R u43 XjO 43),(R u43 XjO 43)⟩,(R XzK u127 127)⟩,⟨⟨(R u80 XoU 80),(R (R XzL u63 63) u127 127),(R u80 XoU 80),(R u80 XoU 80)⟩,⟨(R u23 XjP 23),(R (zp false [17,27] [46] 0 1 (by decide)) u28 28),(R u23 XjP 23),(R u23 XjP 23)⟩,⟨XjQ,(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XjQ,XjQ⟩,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨Xej,XzM,Xej,Xej⟩,⟨Xek,(R (R (R XzN u63 63) u78 78) u127 127),Xek,Xek⟩,⟨XjR,(zp false [3,24,51] [] 0 0 (by decide)),XjR,XjR⟩,(R u120 (zu 51 1 [50,55,35] (by decide)) 120)⟩,⟨⟨XoV,(zp true [21,37] [32] 0 1 (by decide)),XoV,XoV⟩,⟨XjS,(R (R XzO u63 63) u127 127),XjS,XjS⟩,⟨(R u120 XjT 120),(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),(R u120 XjT 120),(R u120 XjT 120)⟩,XzP⟩,⟨⟨Xel,(R (R XzQ u63 63) u127 127),Xel,Xel⟩,⟨XoW,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),XoW,XoW⟩,⟨XoX,XzR,XoX,XoX⟩,XzS⟩,⟨⟨(R u80 (R XoY u78 78) 80),(R (R XzT u63 63) u127 127),(R u80 (R XoY u78 78) 80),(R u80 (R XoY u78 78) 80)⟩,⟨(R u128 (R u80 XoZ 80) 128),(zp false [18,54] [40] 1 0 (by decide)),(R u128 (R u80 XoZ 80) 128),(R u128 (R u80 XoZ 80) 128)⟩,⟨(R u109 Xpa 109),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),(R u109 Xpa 109),(R u109 Xpa 109)⟩,XzU⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1part1 branch1check1)
  · have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
    have u41 := (R (R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94)
    have u105 := (R (R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30) u80 80) u94 94)
    have u47 := (R (R (R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94)
    have u111 := (R (R (R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u30 30) u80 80) u94 94)
    have u6 := (R (R (R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30) u70 70) u80 80) u94 94)
    have u24 := (R (R (R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u88 88) u94 94)
    have u92 := (R (R (R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u30 30) u80 80) u94 94)
    have good : Claims4 f s18668 := ⟨⟨⟨⟨⟨⟨(R u1 Xdl 1),Xxl,(R u1 Xdl 1),(R u1 Xdl 1)⟩,(R u24 (R u23 (zu 23 0 [22,21,19] (by decide)) 23) 24),XhD,Xvd⟩,⟨⟨(R u6 Xdp 6),(R (R XpB u63 63) u127 127),(R u6 Xdp 6),(R u6 Xdp 6)⟩,(R (R u92 Xhi 92) u124 124),bk113.2.1.2.2.1,(zp true [19,47] [32] 0 0 (by decide))⟩,⟨⟨(R XaZ u78 78),Xwn,(R XaZ u78 78),(R XaZ u78 78)⟩,XeN,Xtu,(R (R XzQ u63 63) u127 127)⟩,⟨⟨Xap,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),Xap,Xap⟩,Xfo,XtD,XsH⟩⟩,⟨⟨⟨Xdo,XuR,Xdo,Xdo⟩,Xjo,Xiu,Xvq⟩,⟨⟨Xeh,(zp true [25,31,47] [] 0 0 (by decide)),Xeh,Xeh⟩,(R u23 Xfl 23),bk49.2.1.2.2.2.2,(R (R XvW u63 63) u127 127)⟩,⟨⟨Xdk,(R (R XtT u63 63) u127 127),Xdk,Xdk⟩,(zu 35 1 [39,51,3] (by decide)),bk107.2.2.1.2.2.2,(R (R Xxx u63 63) u127 127)⟩,⟨⟨(R u24 Xai 24),(R (R (zp false [15,33,39] [] 0 0 (by decide)) u16 16) u80 80),(R u24 Xai 24),(R u24 Xai 24)⟩,Xjp,XvP,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XbI,Xqw,XbI,XbI⟩,(R u92 Xey 92),(R (R (R XeF u16 16) u47 47) u64 64),XrB⟩,⟨⟨(R u24 (R u6 Xdn 6) 24),(zp true [26,28,35] [] 0 0 (by decide)),(R u24 (R u6 Xdn 6) 24),(R u24 (R u6 Xdn 6) 24)⟩,Xfp,(R u120 XpT 120),XyT⟩,⟨⟨Xpb,XxH,Xpb,Xpb⟩,XhQ,bk109.2.2.1.2.2.1,(zp true [11,14,19] [] 0 0 (by decide))⟩,⟨⟨XdM,(R (R Xug u30 30) u94 94),XdM,XdM⟩,XhI,XeY,(R Xsq u78 78)⟩⟩,⟨⟨⟨Xdh,(R (R XsB u63 63) u127 127),Xdh,Xdh⟩,(R u92 Xjk 92),(R u113 Xyb 113),(R Xwk u78 78)⟩,⟨⟨XaU,(zp true [26,38,41] [] 0 0 (by decide)),XaU,XaU⟩,XiE,(R u120 (R XvM u88 88) 120),(R (R XrO u63 63) u127 127)⟩,⟨⟨(R (R Xpc u80 80) u111 111),(R (R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R (R Xpc u80 80) u111 111),(R (R Xpc u80 80) u111 111)⟩,(R XiJ u47 47),(R u128 (R (R Xxe u124 124) u127 127) 128),(zp true [11,26,31] [] 0 0 (by decide))⟩,⟨⟨(R (R (R Xdc u70 70) u88 88) u94 94),Xto,(R (R (R Xdc u70 70) u88 88) u94 94),(R (R (R Xdc u70 70) u88 88) u94 94)⟩,XeJ,(zb 42 2 (by decide)),(R Xve u78 78)⟩⟩⟩,⟨⟨⟨⟨Xdu,XqJ,Xdu,Xdu⟩,(R u24 (R u23 Xie 23) 24),Xfy,Xri⟩,⟨⟨XaE,(zp true [25,26,37] [] 0 0 (by decide)),XaE,XaE⟩,Xgi,bk113.2.1.1.1.2.2,(R (R (zp true [21,62] [32] 0 1 (by decide)) u63 63) u127 127)⟩,⟨⟨Xak,XzI,Xak,Xak⟩,Xfj,XwG,(R (R Xxo u63 63) u127 127)⟩,⟨⟨XdO,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),XdO,XdO⟩,(R u120 XjT 120),Xur,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XbC,Xyd,XbC,XbC⟩,XjE,Xhu,XvT⟩,⟨⟨Xds,(R (R XvX u63 63) u127 127),Xds,Xds⟩,(R u23 XfE 23),bk113.2.2.1.2.2.1,Xub⟩,⟨⟨(R Xbp u16 16),(R (R Xxd u63 63) u127 127),(R Xbp u16 16),(R Xbp u16 16)⟩,XgZ,(R (R u60 (R XzD u28 28) 60) u64 64),(R (R XtC u63 63) u127 127)⟩,⟨⟨(R u24 Xax 24),(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),(R u24 Xax 24),(R u24 Xax 24)⟩,(R u120 XjF 120),XrY,(R (R (R Xya u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨XbX,(zp true [19,26,61] [] 0 0 (by decide)),XbX,XbX⟩,(R u92 Xgn 92),bk113.1.1.1.2.1,(R (R XpR u63 63) u127 127)⟩,⟨⟨(R (R XcY u70 70) u88 88),(R (R Xxv u63 63) u127 127),(R (R XcY u70 70) u88 88),(R (R XcY u70 70) u88 88)⟩,(R u49 Xha 49),Xte,(R (R XzA u63 63) u127 127)⟩,⟨⟨XaV,(R (R Xqj u30 30) u94 94),XaV,XaV⟩,(R u6 XjD 6),(zu 61 0 [60,57,53] (by decide)),Xwp⟩,⟨⟨Xac,(R (R Xyq u30 30) u94 94),Xac,Xac⟩,XgW,Xzq,(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xbo,(R (R XqC u63 63) u127 127),Xbo,Xbo⟩,Xhz,bk49.1.2.2.2.1,(zp true [14,19] [32] 0 0 (by decide))⟩,⟨⟨Xee,(R (R Xun u63 63) u127 127),Xee,Xee⟩,Xfe,bk113.2.2.2.1.2.1,(zp true [7,11,28] [] 0 0 (by decide))⟩,⟨⟨(R u49 Xcd 49),(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u49 Xcd 49),(R u49 Xcd 49)⟩,(R XfB u111 111),XuN,(R (R XyB u63 63) u127 127)⟩,⟨(R (R XfU u70 70) u94 94),Xfd,XeM,(R Xwq u78 78)⟩⟩⟩,⟨⟨⟨⟨Xpd,(R (R Xrt u63 63) u127 127),Xpd,Xpd⟩,XfL,XhK,XwW⟩,⟨⟨(R u6 Xed 6),(zp true [25,26,61] [] 0 0 (by decide)),(R u6 Xed 6),(R u6 Xed 6)⟩,(R Xez u94 94),Xwr,(R (R (zp true [25,62] [16] 0 0 (by decide)) u63 63) u127 127)⟩,⟨⟨Xbx,XsD,Xbx,Xbx⟩,Xfz,(R Xxw u124 124),XxY⟩,⟨⟨(R u23 Xec 23),(R (R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R u23 Xec 23),(R u23 Xec 23)⟩,XiC,XxF,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XcZ,(R (R Xwc u63 63) u127 127),XcZ,XcZ⟩,Xgh,XhO,XtY⟩,⟨⟨(R XdI u87 87),(R (R Xrx u63 63) u127 127),(R XdI u87 87),(R XdI u87 87)⟩,(R u23 XeC 23),Xxt,XpL⟩,⟨⟨(R u92 Xpe 92),(R (R Xxp u63 63) u127 127),(R u92 Xpe 92),(R u92 Xpe 92)⟩,XfK,(R (R u60 (R XxD u28 28) 60) u64 64),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78)⟩,⟨⟨(R u92 Xcb 92),(R (R Xzd u30 30) u94 94),(R u92 Xcb 92),(R u92 Xcb 92)⟩,(R XhY u41 41),Xpw,(R (R (R XyP u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Xbi,(zp true [19,28,61] [] 0 0 (by decide)),Xbi,Xbi⟩,Xir,bk113.1.1.2.1.2.2,(R (zp true [13,25] [16] 0 0 (by decide)) u78 78)⟩,⟨⟨Xea,XvA,Xea,Xea⟩,(R u113 Xhv 113),(R u120 Xzb 120),(R (R XxB u63 63) u127 127)⟩,⟨⟨(R Xag u78 78),Xtr,(R Xag u78 78),(R Xag u78 78)⟩,XhW,(R (R XxN u30 30) u64 64),(R (R XzL u63 63) u127 127)⟩,⟨⟨(R u24 Xbr 24),(R (R XuC u30 30) u94 94),(R u24 Xbr 24),(R u24 Xbr 24)⟩,XiQ,Xvw,(R Xra u78 78)⟩⟩,⟨⟨⟨XbA,Xrl,XbA,XbA⟩,(R u92 XhT 92),bk113.1.2.2.2.2.1,XpY⟩,⟨⟨Xdq,(R (R Xsw u63 63) u127 127),Xdq,Xdq⟩,(zl 34 0 [35,32,38,50,2] (by decide)),(R u60 XpC 60),(R Xtl u78 78)⟩,⟨⟨(R u113 Xdv 113),(R (R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R u113 Xdv 113),(R u113 Xdv 113)⟩,XeA,XqP,Xxf⟩,⟨(R u24 (R u23 Xgl 23) 24),Xfv,XqZ,(R (R (R XzN u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨XdW,(zp true [14,26,41] [] 0 0 (by decide)),XdW,XdW⟩,XeH,Xic,XuH⟩,⟨⟨XbK,XsN,XbK,XbK⟩,(R XeR u94 94),(R XwY u56 56),(zp true [26,31] [16] 1 0 (by decide))⟩,⟨⟨XcU,(R (R Xtm u63 63) u127 127),XcU,XcU⟩,XeT,XqW,Xuf⟩,⟨⟨(R XbJ u87 87),(R (R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R XbJ u87 87),(R XbJ u87 87)⟩,XiV,Xyr,(R Xsg u78 78)⟩⟩,⟨⟨⟨Xbt,(R (R Xzy u63 63) u127 127),Xbt,Xbt⟩,(R (R XhX u28 28) u30 30),Xem,(R (R Xyc u63 63) u127 127)⟩,⟨⟨(R u24 (R u6 Xba 6) 24),Xzv,(R u24 (R u6 Xba 6) 24),(R u24 (R u6 Xba 6) 24)⟩,XeW,(R u120 Xwd 120),(R (R XsT u63 63) u127 127)⟩,⟨⟨XcB,(R (R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),XcB,XcB⟩,Xgd,bk45.2.2.1.2.2.1,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78)⟩,⟨⟨Xcu,(R (R Xww u30 30) u94 94),Xcu,Xcu⟩,(R Xho u105 105),Xxi,(R Xuh u78 78)⟩⟩,⟨⟨⟨Xbv,(zp true [19,31,61] [] 0 0 (by decide)),Xbv,Xbv⟩,(R Xhr u28 28),bk113.1.2.1.1.1,(R Xtc u78 78)⟩,⟨⟨XdA,(R (R XqU u63 63) u127 127),XdA,XdA⟩,XgL,(R u128 (R u120 XsC 120) 128),(R (R Xym u63 63) u127 127)⟩,⟨⟨(R (R XbM u16 16) u47 47),Xua,(R (R XbM u16 16) u47 47),(R (R XbM u16 16) u47 47)⟩,(R Xin u70 70),(R Xwx u94 94),XqG⟩,⟨⟨(R u24 XcL 24),XsI,(R u24 XcL 24),(R u24 XcL 24)⟩,Xeq,XyO,(R Xus u78 78)⟩⟩,⟨⟨⟨XbQ,(R (R (zp true [21,35,62] [] 0 0 (by decide)) u63 63) u127 127),XbQ,XbQ⟩,(R u92 Xik 92),bk113.1.2.2.2.2.2,(zp true [19,31] [16] 1 0 (by decide))⟩,⟨⟨XdF,(R (R XvG u63 63) u127 127),XdF,XdF⟩,Xev,(R u60 Xqm 60),(zp true [7,14,26] [] 0 0 (by decide))⟩,⟨⟨XdK,(R (R XqV u30 30) u94 94),XdK,XdK⟩,XeU,(zb 9 3 (by decide)),(R (R XrZ u63 63) u127 127)⟩,⟨(R u24 (R u23 Xia 23) 24),Xeu,XrI,(zp true [14,19,31] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xal,Xqi,Xal,Xal⟩,(R u24 (R u23 Xji 23) 24),Xja,XqB⟩,⟨⟨Xaq,(zp true [25,26,28] [] 0 0 (by decide)),Xaq,Xaq⟩,(R (R u92 (zl 27 1 [26,25,19,11,59] (by decide)) 92) u124 124),bk113.2.1.2.1.2.1,(R (R XwZ u63 63) u127 127)⟩,⟨⟨(R Xca u78 78),(R (R Xzc u63 63) u127 127),(R Xca u78 78),(R Xca u78 78)⟩,Xgk,XyL,(zp true [7,19,47] [] 0 0 (by decide))⟩,⟨⟨Xcx,(R (R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),Xcx,Xcx⟩,XgI,Xwg,(R (R Xvo u63 63) u127 127)⟩⟩,⟨⟨⟨Xbq,(R (R XsS u63 63) u127 127),Xbq,Xbq⟩,Xfs,XjQ,XxR⟩,⟨⟨Xaj,XqN,Xaj,Xaj⟩,XgF,bk113.2.2.1.1.2.2,(R (R XyJ u63 63) u127 127)⟩,⟨⟨Xel,(R (R Xwv u63 63) u127 127),Xel,Xel⟩,(zu 35 1 [43,51,3] (by decide)),bk107.2.2.1.2.2.1,(R (R XsX u63 63) u127 127)⟩,⟨⟨(R u24 Xbj 24),(R (R (zp false [15,33,57] [] 0 0 (by decide)) u16 16) u80 80),(R u24 Xbj 24),(R u24 Xbj 24)⟩,(R u120 Xft 120),XyD,(R Xqo u78 78)⟩⟩,⟨⟨⟨XcO,(R (R Xtd u63 63) u127 127),XcO,XcO⟩,Xhn,(R (R (R Xgc u16 16) u47 47) u64 64),Xuj⟩,⟨⟨(R u24 Xan 24),(zp true [26,28,37] [] 0 0 (by decide)),(R u24 Xan 24),(R u24 Xan 24)⟩,(R (R (R (R Xih u16 16) u28 28) u30 30) u64 64),(R u120 Xsu 120),XrD⟩,⟨⟨Xpf,(R (R Xyu u30 30) u94 94),Xpf,Xpf⟩,Xjn,bk109.2.2.1.2.1,Xyp⟩,⟨⟨(R XbR u87 87),(zp false [20,30,57] [] 0 0 (by decide)),(R XbR u87 87),(R XbR u87 87)⟩,Xje,XvQ,(R XuW u78 78)⟩⟩,⟨⟨⟨Xej,(R (R Xvi u63 63) u127 127),Xej,Xej⟩,(R u92 (zu 26 1 [27,30,58] (by decide)) 92),bk49.1.2.1.2.2.2,(R (R (R Xza u63 63) u78 78) u127 127)⟩,⟨⟨Xpg,XyU,Xpg,Xpg⟩,XhB,bk49.2.2.2.1.1,(R (R Xuv u63 63) u127 127)⟩,⟨⟨(R (R Xph u80 80) u111 111),(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R (R Xph u80 80) u111 111),(R (R Xph u80 80) u111 111)⟩,(R Xgm u47 47),XzS,(zp true [11,26,35] [] 0 0 (by decide))⟩,⟨(R (R XjJ u88 88) u94 94),(R u60 Xgf 60),Xsp,(R (R (R XxG u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨Xaz,Xtq,Xaz,Xaz⟩,(R u24 (R u23 XjC 23) 24),XgT,Xzg⟩,⟨⟨XbE,(zp true [25,26,38] [] 0 0 (by decide)),XbE,XbE⟩,(zu 28 0 [30,24,20] (by decide)),bk113.2.1.1.2.2.2,(zp true [25,26] [16] 0 0 (by decide))⟩,⟨⟨Xbl,(zp true [31,38,61] [] 0 0 (by decide)),Xbl,Xbl⟩,XgD,XpN,(zp true [7,25,47] [] 0 0 (by decide))⟩,⟨⟨XaS,(R (R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),XaS,XaS⟩,Xep,XwO,(R XvR u78 78)⟩⟩,⟨⟨⟨XdN,XqR,XdN,XdN⟩,Xhh,XiS,(R (R XyF u63 63) u127 127)⟩,⟨⟨(R Xay u87 87),(zp true [25,37,61] [] 0 0 (by decide)),(R Xay u87 87),(R Xay u87 87)⟩,(R u23 XgX 23),bk113.2.1.2.2.2.2,XwE⟩,⟨⟨(R (R Xcv u16 16) u28 28),(R (R XpD u63 63) u127 127),(R (R Xcv u16 16) u28 28),(R (R Xcv u16 16) u28 28)⟩,Xiv,(R (R u60 (R XpW u28 28) 60) u64 64),(R (R XyW u63 63) u127 127)⟩,⟨⟨(R u24 XcE 24),Xuo,(R u24 XcE 24),(R u24 XcE 24)⟩,(R u120 Xes 120),XuD,(R XqQ u78 78)⟩⟩,⟨⟨⟨Xdf,(R (R Xyk u63 63) u127 127),Xdf,Xdf⟩,(R u92 XhH 92),bk113.1.1.1.2.2.2,(R (R Xss u63 63) u127 127)⟩,⟨⟨(R (R (R Xpi u70 70) u80 80) u88 88),(zp true [26,31,35] [] 0 0 (by decide)),(R (R (R Xpi u70 70) u80 80) u88 88),(R (R (R Xpi u70 70) u80 80) u88 88)⟩,(R u49 Xiz 49),Xyl,(R (R XpU u63 63) u127 127)⟩,⟨⟨XbW,(R (R XsK u30 30) u94 94),XbW,XbW⟩,XfP,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64),(R (R Xzf u63 63) u127 127)⟩,⟨⟨(R Xbf u87 87),(R (R XyC u30 30) u94 94),(R Xbf u87 87),(R Xbf u87 87)⟩,Xis,XpF,(R (R (R Xta u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Xpj,Xtj,Xpj,Xpj⟩,(R u92 XiW 92),bk49.1.2.1.1.2.2,Xuu⟩,⟨⟨Xaf,(R (R XwM u63 63) u127 127),Xaf,Xaf⟩,XgA,bk113.2.2.2.2.2.2,(zp true [7,11,61] [] 0 0 (by decide))⟩,⟨⟨(R u49 Xdm 49),(R (R Xwt u30 30) u94 94),(R u49 Xdm 49),(R u49 Xdm 49)⟩,(R XgV u111 111),XeM,Xrp⟩,⟨(R (R (R Xhl u70 70) u88 88) u94 94),(R u60 Xgz 60),XsZ,(R Xzh u78 78)⟩⟩⟩,⟨⟨⟨⟨XdJ,XtZ,XdJ,XdJ⟩,Xhd,(R (R u109 (R Xjg u105 105) 109) u111 111),XzM⟩,⟨⟨(R u6 Xbg 6),(R (R XuJ u63 63) u127 127),(R u6 Xbg 6),(R u6 Xbg 6)⟩,(R XfW u94 94),(R u60 Xzi 60),(R (R Xqk u63 63) u127 127)⟩,⟨⟨XcG,(R (R Xvk u63 63) u127 127),XcG,XcG⟩,XgU,(R Xqs u124 124),(zp true [7,26,41] [] 0 0 (by decide))⟩,⟨⟨Xat,(R (R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),Xat,Xat⟩,(R u120 XeI 120),XqA,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xeb,(R (R XrC u63 63) u127 127),Xeb,Xeb⟩,XhC,Xjm,XpI⟩,⟨⟨(R XaN u87 87),Xuc,(R XaN u87 87),(R XaN u87 87)⟩,XfZ,Xqq,(zp true [31,61] [16] 1 0 (by decide))⟩,⟨⟨(R u92 Xad 92),(R (R Xqn u63 63) u127 127),(R u92 Xad 92),(R u92 Xad 92)⟩,Xhc,Xqy,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78)⟩,⟨⟨(R u92 Xdi 92),Xuw,(R u92 Xdi 92),(R u92 Xdi 92)⟩,(R Xju u41 41),(zb 28 2 (by decide)),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xcm,(R (R XtH u63 63) u127 127),Xcm,Xcm⟩,(R XjN u28 28),bk113.1.1.2.2.1,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78)⟩,⟨⟨Xck,(zp true [26,31,61] [] 0 0 (by decide)),Xck,Xck⟩,XiT,(R (R XrN u87 87) u127 127),(R (R (zp true [41,62] [16] 1 0 (by decide)) u63 63) u127 127)⟩,⟨⟨(R (R Xav u16 16) u30 30),XvU,(R (R Xav u16 16) u30 30),(R (R Xav u16 16) u30 30)⟩,(R Xjt u70 70),(R (R XqF u30 30) u64 64),Xqe⟩,⟨⟨(R u6 Xcz 6),(R (R Xxg u30 30) u94 94),(R u6 Xcz 6),(R u6 Xcz 6)⟩,XeV,(zb 38 1 (by decide)),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XcJ,(R (R XtQ u63 63) u127 127),XcJ,XcJ⟩,(R u92 Xjq 92),bk113.1.2.2.2.1,Xvh⟩,⟨⟨Xau,(R (R Xva u63 63) u127 127),Xau,Xau⟩,XgQ,(R u60 Xsd 60),(R Xrn u78 78)⟩,⟨⟨(R u113 XaA 113),(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u113 XaA 113),(R u113 XaA 113)⟩,XfX,Xtv,(R (R XzT u63 63) u127 127)⟩,⟨(R u24 (R u23 XhF 23) 24),XgP,XtE,(zp true [14,19,25] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xab,Xzs,Xab,Xab⟩,Xhx,XjA,Xxk⟩,⟨⟨(R u23 XcP 23),Xvu,(R u23 XcP 23),(R u23 XcP 23)⟩,Xgp,(R u120 XsL 120),XxU⟩,⟨⟨XdV,(R (R XvN u63 63) u127 127),XdV,XdV⟩,Xjh,(R u60 bk43.2.2.2.2.1.1 60),(R (R XwH u63 63) u127 127)⟩,⟨⟨(R XdT u87 87),(R (R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R XdT u87 87),(R XdT u87 87)⟩,(R u120 Xfb 120),Xrh,(R (R (R XuP u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨Xpk,(R (R XpS u63 63) u127 127),Xpk,Xpk⟩,(R (R XgS u28 28) u30 30),(R (R XfJ u47 47) u64 64),Xtx⟩,⟨⟨(R u24 Xdj 24),(R (R XpM u63 63) u127 127),(R u24 Xdj 24),(R u24 Xdj 24)⟩,(R (R Xgt u87 87) u127 127),(R u120 XyS 120),Xvz⟩,⟨⟨XdB,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),XdB,XdB⟩,Xhw,bk109.2.2.2.1.2.1,(R Xvc u78 78)⟩,⟨⟨(R u23 Xdw 23),(R (R XrW u30 30) u94 94),(R u23 Xdw 23),(R u23 Xdw 23)⟩,(R XiL u105 105),Xqf,(R XwJ u78 78)⟩⟩,⟨⟨⟨XcD,(R (R XrM u63 63) u127 127),XcD,XcD⟩,(R XiP u28 28),bk113.1.1.2.2.2.2,(R XvE u78 78)⟩,⟨⟨XbG,(zp true [26,37,41] [] 0 0 (by decide)),XbG,XbG⟩,Xer,(R u128 (R u120 Xvj 120) 128),(R (R Xrf u63 63) u127 127)⟩,⟨⟨(R (R XcR u16 16) u47 47),XwD,(R (R XcR u16 16) u47 47),(R (R XcR u16 16) u47 47)⟩,(R XjK u70 70),(R u128 (R u120 Xzn 120) 128),(zp true [11,25,47] [] 0 0 (by decide))⟩,⟨⟨(R u24 (R u6 XdP 6) 24),Xvp,(R u24 (R u6 XdP 6) 24),(R u24 (R u6 XdP 6) 24)⟩,XfN,XrA,(R XwP u78 78)⟩⟩,⟨⟨⟨XcW,(R (R XrT u63 63) u127 127),XcW,XcW⟩,(R u92 XjG 92),bk113.1.2.1.2.1,XtP⟩,⟨⟨XaK,(R (R Xyn u63 63) u127 127),XaK,XaK⟩,XfT,(R u60 XsP 60),(zp true [7,14,28] [] 0 0 (by decide))⟩,⟨⟨XdX,(R (R XtA u30 30) u94 94),XdX,XdX⟩,Xgr,XsY,(R (R XuF u63 63) u127 127)⟩,⟨(R u24 (R u23 Xjx 23) 24),XfS,XzF,(zp true [14,19,47] [] 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xbm,Xvr,Xbm,Xbm⟩,(R u24 (R u23 Xfn 23) 24),(R (R u45 (R Xfi u41 41) 45) u47 47),Xys⟩,⟨⟨Xcy,(zp true [25,26,31] [] 0 0 (by decide)),Xcy,Xcy⟩,(R (R u92 XiG 92) u124 124),bk113.2.1.2.1.1,XpA⟩,⟨⟨(R Xdg u78 78),(zp true [31,37,41] [] 0 0 (by decide)),(R Xdg u78 78),(R Xdg u78 78)⟩,XhE,Xry,(R (R XuL u63 63) u127 127)⟩,⟨⟨XbD,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),XbD,XbD⟩,Xif,XyX,(R (R XxP u63 63) u127 127)⟩⟩,⟨⟨⟨(R u6 Xcw 6),(zp true [14,31,37] [] 0 0 (by decide)),(R u6 Xcw 6),(R u6 Xcw 6)⟩,(zu 24 1 [25,8,56] (by decide)),XeD,XqI⟩,⟨⟨Xbk,(R (R Xtt u63 63) u127 127),Xbk,Xbk⟩,(R u23 Xib 23),bk113.2.2.1.1.2.1,(R (R Xrw u63 63) u127 127)⟩,⟨⟨Xcg,(R (R Xzm u63 63) u127 127),Xcg,Xcg⟩,XjB,(R (R Xup u124 124) u127 127),(R (R XqX u63 63) u127 127)⟩,⟨⟨Xcn,(R (R (zp false [15,39,57] [] 0 0 (by decide)) u16 16) u80 80),Xcn,Xcn⟩,(R u120 XgN 120),Xrq,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XdS,(zp true [19,26,31] [] 0 0 (by decide)),XdS,XdS⟩,XiK,(R (R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80) u111 111),(R (R XwK u63 63) u127 127)⟩,⟨⟨(R (R (R Xpl u70 70) u80 80) u88 88),(zp true [26,28,41] [] 0 0 (by decide)),(R (R (R Xpl u70 70) u80 80) u88 88),(R (R (R Xpl u70 70) u80 80) u88 88)⟩,(R u128 (R u92 Xiy 92) 128),(R u120 XuY 120),(R (R Xum u63 63) u127 127)⟩,⟨⟨XcN,Xrj,XcN,XcN⟩,(R u6 Xfr 6),(R XzK u127 127),Xrg⟩,⟨⟨(R XcX u87 87),(zp false [20,54,57] [] 0 0 (by decide)),(R XcX u87 87),(R XcX u87 87)⟩,Xfk,(zb 34 4 (by decide)),(R Xxz u78 78)⟩⟩,⟨⟨⟨Xce,(zp true [19,47,61] [] 0 0 (by decide)),Xce,Xce⟩,(R u92 XgJ 92),bk49.1.2.2.1.1,(R (R (R XrL u63 63) u78 78) u127 127)⟩,⟨⟨XbV,(R (R XrE u63 63) u127 127),XbV,XbV⟩,(zl 33 1 [32,35,37,41,1] (by decide)),bk113.2.2.2.1.2.2,(zp true [7,11,21] [] 0 0 (by decide))⟩,⟨⟨(R (R Xpm u80 80) u111 111),(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R (R Xpm u80 80) u111 111),(R (R Xpm u80 80) u111 111)⟩,(R XhG u47 47),XpE,XvO⟩,⟨(R (R (zl 21 1 [20,23,17,5,53] (by decide)) u70 70) u88 88),XhA,XuV,(R (R (R Xyt u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨Xby,(zp true [14,25,41] [] 0 0 (by decide)),Xby,Xby⟩,(R u24 XjS 24),XeS,XrQ⟩,⟨⟨(R u6 Xpn 6),Xsc,(R u6 Xpn 6),(R u6 Xpn 6)⟩,(R Xfh u30 30),bk113.2.1.1.1.2.1,(zp true [25,26] [32] 0 0 (by decide))⟩,⟨⟨Xcp,(R (R Xqc u63 63) u127 127),Xcp,Xcp⟩,XhZ,Xsn,XsQ⟩,⟨⟨XbT,(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),XbT,XbT⟩,XfM,XzE,(R XyE u78 78)⟩⟩,⟨⟨⟨XaR,(zp true [14,31,61] [] 0 0 (by decide)),XaR,XaR⟩,XiF,XeX,Xrs⟩,⟨⟨Xbw,(R (R XyK u63 63) u127 127),Xbw,Xbw⟩,Xit,bk113.2.1.2.2.2.1,(zp true [31,38] [16] 1 0 (by decide))⟩,⟨⟨(R (R Xdx u16 16) u28 28),Xse,(R (R Xdx u16 16) u28 28),(R (R Xdx u16 16) u28 28)⟩,XjR,(R u60 (R Xsx u28 28) 60),(R (R XrG u63 63) u127 127)⟩,⟨⟨(R u92 XaM 92),(R (R XzC u30 30) u94 94),(R u92 XaM 92),(R u92 XaM 92)⟩,XfQ,Xxh,(R XvZ u78 78)⟩⟩,⟨⟨⟨Xeg,Xrd,Xeg,Xeg⟩,Xjd,bk113.1.1.1.1.2.2,(R XuX u78 78)⟩,⟨⟨(R (R Xpo u80 80) u88 88),Xqr,(R (R Xpo u80 80) u88 88),(R (R Xpo u80 80) u88 88)⟩,(R u113 XeE 113),Xre,(R (R Xsv u63 63) u127 127)⟩,⟨⟨Xde,(R (R Xvs u30 30) u94 94),Xde,Xde⟩,Xgg,(R (R XsE u30 30) u64 64),(zp true [11,19,47] [] 0 0 (by decide))⟩,⟨⟨Xcj,(R (R Xwz u30 30) u94 94),Xcj,Xcj⟩,(R (R u43 (R XjO u41 41) 43) u47 47),(zb 35 5 (by decide)),(R XvC u78 78)⟩⟩,⟨⟨⟨Xct,XvL,Xct,Xct⟩,(R u92 Xfc 92),bk113.1.2.1.2.2.2,XwQ⟩,⟨⟨Xbh,XzB,Xbh,Xbh⟩,XhV,(R Xxb u105 105),(R (R Xqb u63 63) u127 127)⟩,⟨⟨(R u49 Xbn 49),(R (R XsO u30 30) u94 94),(R u49 Xbn 49),(R u49 Xbn 49)⟩,(R Xiq u111 111),Xlm,(zp true [11,28,35] [] 0 0 (by decide))⟩,⟨(R u24 (R u23 XiI 23) 24),XhU,XvB,(R (R (R XrR u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨XaP,(zp true [14,26,35] [] 0 0 (by decide)),XaP,XaP⟩,(zu 24 0 [26,28,8] (by decide)),Xfm,Xpy⟩,⟨⟨XdE,(zp true [25,28,37] [] 0 0 (by decide)),XdE,XdE⟩,(R Xhp u94 94),(R u60 XrS 60),(R (R (zp true [25,62] [32] 0 0 (by decide)) u63 63) u127 127)⟩,⟨⟨XaO,(R (R XxM u63 63) u127 127),XaO,XaO⟩,Xip,(R XsW u124 124),XvY⟩,⟨⟨(R XdD u87 87),(R (R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R XdD u87 87),(R XdD u87 87)⟩,Xge,Xth,(R XwA u78 78)⟩⟩,⟨⟨⟨Xae,(zp true [14,41,61] [] 0 0 (by decide)),Xae,Xae⟩,XiZ,Xfq,Xsi⟩,⟨⟨(R XbO u87 87),(zp true [25,41,61] [] 0 0 (by decide)),(R XbO u87 87),(R XbO u87 87)⟩,Xht,(R Xye u56 56),Xsl⟩,⟨⟨(R u92 Xpp 92),(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),(R u92 Xpp 92),(R u92 Xpp 92)⟩,bk45.1.1.2.2.2.2,bk45.2.2.2.1.2.1,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78)⟩,⟨⟨Xek,XzJ,Xek,Xek⟩,(R Xfx u41 41),(zb 28 5 (by decide)),(R (zp true [13,25,35] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xpq,(zp true [19,31,38] [] 0 0 (by decide)),Xpq,Xpq⟩,(R XeB u28 28),bk113.1.1.2.1.2.1,(R (zp true [13,25] [32] 0 0 (by decide)) u78 78)⟩,⟨⟨(R Xbs u105 105),(R (R Xyf u63 63) u127 127),(R Xbs u105 105),(R Xbs u105 105)⟩,XeZ,(R u128 (R u120 XwS 120) 128),(R (R Xqx u63 63) u127 127)⟩,⟨⟨XdG,XyH,XdG,XdG⟩,(R Xfw u70 70),(R u128 XyA 128),(R (R XsF u63 63) u127 127)⟩,⟨⟨(R u6 XaF 6),(R (R Xpx u30 30) u94 94),(R u6 XaF 6),(R u6 XaF 6)⟩,XfH,(zb 38 2 (by decide)),(R (R (R Xwi u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨XdL,(R (R Xws u63 63) u127 127),XdL,XdL⟩,(R u92 Xfu 92),bk113.1.2.2.1.2.2,XxJ⟩,⟨⟨Xbu,(R (R XxC u63 63) u127 127),Xbu,Xbu⟩,Xim,(R u60 XuK 60),(R (R (R XtS u63 63) u78 78) u127 127)⟩,⟨⟨(R u113 Xbz 113),(R (R Xud u30 30) u94 94),(R u113 Xbz 113),(R u113 Xbz 113)⟩,Xhq,XyN,(zp true [11,35,41] [] 0 0 (by decide))⟩,⟨(R u24 (R u23 Xjc 23) 24),Xil,Xwh,(zp true [14,19,26] [] 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u65 Xbd 65),XpJ,(R u65 Xbd 65),(R u65 Xbd 65)⟩,Xgw,XfF,Xqh⟩,⟨⟨(R u23 XaY 23),(zp true [25,31,38] [] 0 0 (by decide)),(R u23 XaY 23),(R u23 XaY 23)⟩,XhJ,(R Xvt u124 124),XqM⟩,⟨⟨Xbb,(R (R Xyz u63 63) u127 127),Xbb,Xbb⟩,Xid,(R u60 bk43.2.2.2.1.2.2 60),XpO⟩,⟨⟨XaX,(R (R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),XaX,XaX⟩,Xgx,XtM,(R Xxq u78 78)⟩⟩,⟨⟨⟨XdC,(R (R Xst u63 63) u127 127),XdC,XdC⟩,(R u92 Xio 92),(R (R Xhb u16 16) u47 47),Xwb⟩,⟨⟨(R u24 Xaa 24),(R (R Xsm u63 63) u127 127),(R u24 Xaa 24),(R u24 Xaa 24)⟩,(R (R XhN u87 87) u127 127),Xul,(R (R XqT u63 63) u127 127)⟩,⟨⟨XaG,XzG,XaG,XaG⟩,XiU,bk109.2.2.2.1.1,(R XxE u78 78)⟩,⟨⟨(R u23 XaC 23),XzR,(R u23 XaC 23),(R u23 XaC 23)⟩,(R XeQ u105 105),Xvn,(R Xzw u78 78)⟩⟩,⟨⟨⟨XdH,(R (R XwR u63 63) u127 127),XdH,XdH⟩,(R u92 Xgs 92),bk113.1.1.2.2.2.1,(R Xrc u78 78)⟩,⟨⟨XcM,(zp true [26,37,61] [] 0 0 (by decide)),XcM,XcM⟩,XfO,(R u128 (R u120 XqD 120) 128),(R (R XtI u63 63) u127 127)⟩,⟨⟨(R (R XdU u16 16) u47 47),(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R (R XdU u16 16) u47 47),(R (R XdU u16 16) u47 47)⟩,Xex,(R u128 (R u120 XrX 120) 128),(zp true [11,25,61] [] 0 0 (by decide))⟩,⟨⟨(R u6 XaT 6),XxQ,(R u6 XaT 6),(R u6 XaT 6)⟩,(R u60 Xhf 60),XwI,(R (R (R XpX u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨XdY,(R (R Xxa u63 63) u127 127),XdY,XdY⟩,(R u92 Xet 92),bk49.2.1.2.1.2.1,Xzj⟩,⟨⟨XbL,(zp true [31,35,38] [] 0 0 (by decide)),XbL,XbL⟩,Xhk,(R u60 XxX 60),XrU⟩,⟨⟨Xbe,(R (R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),Xbe,Xbe⟩,XhL,Xyh,(R (R Xxj u63 63) u127 127)⟩,⟨(R u24 (R u23 XfA 23) 24),Xhj,(zb 51 0 (by decide)),Xsb⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xcr,(R (R XxS u63 63) u127 127),Xcr,Xcr⟩,(R u24 (R u23 XgH 23) 24),Xjv,Xsf⟩,⟨⟨Xdz,(zp true [25,26,35] [] 0 0 (by decide)),Xdz,Xdz⟩,(R (R u92 XeL 92) u124 124),bk113.2.1.1.2.1,(R (R (zp true [21,62] [16] 1 0 (by decide)) u63 63) u127 127)⟩,⟨⟨Xei,(R (R XwT u63 63) u127 127),Xei,Xei⟩,Xjb,Xue,(zp true [7,21,25] [] 0 0 (by decide))⟩,⟨⟨XcK,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),XcK,XcK⟩,Xiw,XrH,(R (R XqH u63 63) u127 127)⟩⟩,⟨⟨⟨(R u6 Xdy 6),Xvy,(R u6 Xdy 6),(R u6 Xdy 6)⟩,Xii,Xga,Xtp⟩,⟨⟨Xco,(zp true [25,35,61] [] 0 0 (by decide)),Xco,Xco⟩,Xjz,bk113.2.2.1.1.1,(zp true [31,35] [16] 1 0 (by decide))⟩,⟨⟨(R (R Xao u16 16) u28 28),(R (R XrV u63 63) u127 127),(R (R Xao u16 16) u28 28),(R (R Xao u16 16) u28 28)⟩,XfG,(R (R u60 XwN 60) u64 64),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u63 63) u127 127)⟩,⟨⟨(R u24 Xdr 24),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),(R u24 Xdr 24),(R u24 Xdr 24)⟩,Xij,Xzp,(R Xvx u78 78)⟩⟩,⟨⟨⟨XaW,XvF,XaW,XaW⟩,(R u92 XeP 92),(R u49 Xgv 49),(R (R Xzx u63 63) u127 127)⟩,⟨⟨(R (R Xpr u70 70) u80 80),(zp true [26,28,61] [] 0 0 (by decide)),(R (R Xpr u70 70) u80 80),(R (R Xpr u70 70) u80 80)⟩,XfI,(R u120 XxA 120),(R (R XwL u63 63) u127 127)⟩,⟨⟨XdR,(R (R Xxm u30 30) u94 94),XdR,XdR⟩,XgM,Xqd,XtL⟩,⟨⟨(R XdZ u87 87),(R (R XvI u30 30) u94 94),(R XdZ u87 87),(R XdZ u87 87)⟩,XfD,(zb 35 0 (by decide)),(R Xqt u78 78)⟩⟩,⟨⟨⟨Xam,(R (R XxK u63 63) u127 127),Xam,Xam⟩,(R u92 Xig 92),bk49.1.2.1.2.2.1,(zp true [14,19] [16] 0 0 (by decide))⟩,⟨⟨Xdd,(zp true [26,47,61] [] 0 0 (by decide)),Xdd,Xdd⟩,XiY,bk113.2.2.2.2.1.1,(zp true [7,11,26] [] 0 0 (by decide))⟩,⟨⟨(R Xcq u111 111),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R Xcq u111 111),(R Xcq u111 111)⟩,(R Xjy u111 111),(zb 0 3 (by decide)),(zp true [11,26,61] [] 0 0 (by decide))⟩,⟨(R (R (R Xew u70 70) u88 88) u94 94),(R u60 XiX 60),Xxy,(R (R (R XtN u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨XcH,XyG,XcH,XcH⟩,(R (R u24 Xeo 24) u56 56),Xgq,Xuy⟩,⟨⟨(R u6 Xdb 6),(zp true [25,26,47] [] 0 0 (by decide)),(R u6 Xdb 6),(R u6 Xdb 6)⟩,(R XgC u30 30),XtO,(zp true [25,31] [16] 1 0 (by decide))⟩,⟨⟨Xdt,(zp true [31,41,47] [] 0 0 (by decide)),Xdt,Xdt⟩,Xjw,(R XuU u124 124),(R (R Xvv u63 63) u127 127)⟩,⟨⟨Xda,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Xda,Xda⟩,(R u120 Xhe 120),Xsy,(R XtW u78 78)⟩⟩,⟨⟨⟨XbS,(R (R Xty u63 63) u127 127),XbS,XbS⟩,XeK,Xgu,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R XcF u87 87),(zp true [25,38,61] [] 0 0 (by decide)),(R XcF u87 87),(R XcF u87 87)⟩,(R u23 XjP 23),XuS,Xzu⟩,⟨⟨(R (R XaD u16 16) u28 28),(R (R XuM u63 63) u127 127),(R (R XaD u16 16) u28 28),(R (R XaD u16 16) u28 28)⟩,Xen,(R (R u60 (R Xvb u28 28) 60) u64 64),(R Xuq u78 78)⟩,⟨⟨XbN,(R (R XtJ u30 30) u94 94),XbN,XbN⟩,Xfg,XzU,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xah,(zp true [19,28,47] [] 0 0 (by decide)),Xah,Xah⟩,(R XfC u94 94),bk113.1.1.1.1.2.1,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78)⟩,⟨⟨(R (R (R Xps u70 70) u80 80) u88 88),XsU,(R (R (R Xps u70 70) u80 80) u88 88),(R (R (R Xps u70 70) u80 80) u88 88)⟩,(R u113 Xgb 113),(R u120 Xwl 120),XuZ⟩,⟨⟨Xef,(R (R XqK u30 30) u94 94),Xef,Xef⟩,XgB,(R (R Xvl u30 30) u64 64),XwV⟩,⟨⟨(R u24 (R u6 Xar 6) 24),(R (R Xzo u30 30) u94 94),(R u24 (R u6 Xar 6) 24),(R u24 (R u6 Xar 6) 24)⟩,Xhs,XuO,(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XaB,(R (R Xyx u63 63) u127 127),XaB,XaB⟩,(R u92 Xgy 92),bk113.1.2.1.2.2.1,XzH⟩,⟨⟨Xcl,(R (R XpV u63 63) u127 127),Xcl,Xcl⟩,Xjs,XzP,(R XxL u78 78)⟩,⟨⟨(R u113 Xcs 113),(R (R XxW u30 30) u94 94),(R u113 Xcs 113),(R u113 Xcs 113)⟩,(R XjM u111 111),XeY,(R (R Xwy u63 63) u127 127)⟩,⟨(R u24 (R u23 XeO 23) 24),Xjr,Xyi,(R (R (R XwX u63 63) u78 78) u127 127)⟩⟩⟩,⟨⟨⟨⟨XcV,XwC,XcV,XcV⟩,XiB,XgG,Xsa⟩,⟨⟨(R u23 XaJ 23),(R (R Xql u63 63) u127 127),(R u23 XaJ 23),(R u23 XaJ 23)⟩,(R XiM u94 94),(R u60 Xuz 60),(R (R XsM u63 63) u127 127)⟩,⟨⟨XbP,(R (R XqE u63 63) u127 127),XbP,XbP⟩,XiN,(R Xyg u124 124),(R (R XyM u63 63) u127 127)⟩,⟨⟨(R XaI u87 87),(R (R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R XaI u87 87),(R XaI u87 87)⟩,(R u120 Xhy 120),XvJ,(R XpG u78 78)⟩⟩,⟨⟨⟨Xas,(R (R Xuk u63 63) u127 127),Xas,Xas⟩,Xff,(R XgK u78 78),Xxs⟩,⟨⟨XcT,(R (R XwF u63 63) u127 127),XcT,XcT⟩,XiR,(R XqS u56 56),(R (R Xxu u63 63) u127 127)⟩,⟨⟨(R Xpt u80 80),(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R Xpt u80 80),(R Xpt u80 80)⟩,XeG,bk45.2.2.2.1.1,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78)⟩,⟨⟨(R Xcf u88 88),(R (R XtU u30 30) u94 94),(R Xcf u88 88),(R Xcf u88 88)⟩,(R XfV u105 105),XuE,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xaw,(zp true [19,31,47] [] 0 0 (by decide)),Xaw,Xaw⟩,(R XfY u28 28),bk113.1.1.2.1.1,(R Xqv u78 78)⟩,⟨⟨XcA,(zp true [26,35,61] [] 0 0 (by decide)),XcA,XcA⟩,XhP,(R u128 (R u120 Xqa 120) 128),(R (R Xtf u63 63) u127 127)⟩,⟨⟨(R (R XaL u16 16) u47 47),Xru,(R (R XaL u16 16) u47 47),(R (R XaL u16 16) u47 47)⟩,(R XgR u70 70),(R u128 XtV 128),Xvm⟩,⟨⟨(R u24 (R u6 XbF 6) 24),(R (R XuG u30 30) u94 94),(R u24 (R u6 XbF 6) 24),(R u24 (R u6 XbF 6) 24)⟩,(R (R u107 (R Xix u105 105) 107) u111 111),XxZ,(R XrJ u78 78)⟩⟩,⟨⟨⟨XaQ,(R (R Xzk u63 63) u127 127),XaQ,XaQ⟩,(R u92 XgO 92),bk113.2.1.1.1.1,(R (R Xyw u63 63) u127 127)⟩,⟨⟨XcC,(R (R Xtg u63 63) u127 127),XcC,XcC⟩,XjI,(R u60 Xxn 60),Xzl⟩,⟨⟨XcI,(R (R XsV u30 30) u94 94),XcI,XcI⟩,XiO,(zb 9 0 (by decide)),(zp true [11,35,47] [] 0 0 (by decide))⟩,⟨(R u24 (R u23 XgE 23) 24),XjH,XyY,Xpz⟩⟩⟩,⟨⟨⟨⟨(R u6 Xch 6),(R (R Xsj u63 63) u127 127),(R u6 Xch 6),(R u6 Xch 6)⟩,XhR,XgY,XsJ⟩,⟨⟨XbZ,XxV,XbZ,XbZ⟩,Xjf,bk49.2.2.1.1.2.2,(R (R Xts u63 63) u127 127)⟩,⟨⟨Xcc,(R (R Xro u63 63) u127 127),Xcc,Xcc⟩,(zu 35 1 [39,43,3] (by decide)),(R u60 bk43.2.2.2.1.2.1 60),Xso⟩,⟨⟨(R u24 XbY 24),(R (R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30) u80 80) u94 94),(R u24 XbY 24),(R u24 XbY 24)⟩,(R u120 XhS 120),XsG,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨XaH,(zp true [19,25,31] [] 0 0 (by decide)),XaH,XaH⟩,(R u92 XjL 92),(R (R (R XiA u16 16) u47 47) u64 64),XyR⟩,⟨⟨(R u24 (R u6 Xbc 6) 24),XuT,(R u24 (R u6 Xbc 6) 24),(R u24 (R u6 Xbc 6) 24)⟩,(R (R Xjl u87 87) u127 127),(R u120 Xzz 120),Xwe⟩,⟨⟨XbH,Xvf,XbH,XbH⟩,Xfa,bk109.2.2.1.2.2.2,(R (R (R Xqz u63 63) u78 78) u127 127)⟩,⟨⟨(R u23 XbB 23),(R (R Xrz u30 30) u94 94),(R u23 XbB 23),(R u23 XbB 23)⟩,(R Xgo u105 105),XxO,(R (R (R XpQ u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨XcS,(R (R XpZ u63 63) u127 127),XcS,XcS⟩,(R u92 XhM 92),bk113.1.2.1.1.2.2,(R XtG u78 78)⟩,⟨⟨XdQ,(R (R Xtz u63 63) u127 127),XdQ,XdQ⟩,Xhg,(R u128 (R u120 Xtk 120) 128),(R (R Xwm u63 63) u127 127)⟩,⟨⟨(R (R Xpu u80 80) u111 111),(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R (R Xpu u80 80) u111 111),(R (R Xpu u80 80) u111 111)⟩,(R Xhm u47 47),(R u128 (R u120 XuB 120) 128),(R (R Xtn u63 63) u127 127)⟩,⟨⟨XbU,(zp false [30,54,57] [] 0 0 (by decide)),XbU,XbU⟩,XiD,XpP,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨Xpv,(R (R XzO u63 63) u127 127),Xpv,Xpv⟩,(R (R u92 XfR 92) u124 124),bk49.2.1.1.2.2.2,(zp true [19,47] [16] 0 0 (by decide))⟩,⟨⟨(R XcQ u78 78),(zp true [31,35,47] [] 0 0 (by decide)),(R XcQ u78 78),(R XcQ u78 78)⟩,XiH,(R u60 XqO 60),Xxc⟩,⟨⟨Xci,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Xci,Xci⟩,Xjj,XqY,Xqg⟩,⟨(R u23 (zu 22 0 [20,18,54] (by decide)) 23),Xgj,Xsz,(R (R XuI u63 63) u127 127)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p18668 ok18668)
