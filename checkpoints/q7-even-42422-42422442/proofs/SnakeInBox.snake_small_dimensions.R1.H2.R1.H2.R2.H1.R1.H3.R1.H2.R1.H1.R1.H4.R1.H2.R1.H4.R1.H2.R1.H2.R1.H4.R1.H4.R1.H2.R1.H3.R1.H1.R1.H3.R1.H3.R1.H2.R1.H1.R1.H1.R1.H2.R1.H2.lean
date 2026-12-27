import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s22357 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 57349) (lf 57349)) (node (lf 57727112241161) (lf 131955086458956) (lf 57727112241161) (lf 57727112241161)) (lf 130306960629957) (lf 1080994218402152652)) (node (node (lf 1006739467) (lf 14228676692) (lf 1006739467) (lf 1006739467)) (node (lf 12953460909) (lf 122606687879206) (lf 12953460909) (lf 12953460909)) (lf 102762974708232082422267924) (lf 134706416615636)) (node (node (lf 7748434236364146507923) (lf 15033171996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639465) (lf 17181696062) (lf 3825639465) (lf 3825639465)) (lf 2056395) (lf 3547567)) (node (node (lf 12550627475) (lf 14227767336) (lf 12550627475) (lf 12550627475)) (node (lf 125907840344261) (lf 792723705108496420) (lf 125907840344261) (lf 125907840344261)) (lf 7315693637) (lf 3547567))) (node (node (node (lf 1597579) (lf 13087473688) (lf 1597579) (lf 1597579)) (node (lf 1342130965958639626) (lf 1004384089891045384) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8781650092566125297862) (lf 16175194319)) (node (node (lf 9887797112474035109892) (lf 6862900447727854010392) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 1004396186398179364) (lf 12148170899) (lf 12148170899)) (lf 974919) (lf 1693418338862825560)) (node (node (lf 99516071190661) (lf 7822230222052832739358) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959775259) (lf 6125057697579801018376) (lf 3959775259) (lf 3959775259)) (lf 778319) (lf 3277077)) (node (node (lf 123705863954585) (lf 1008922876307046484) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503843527) (lf 134151156957246) (lf 15503843527) (lf 15503843527)) (lf 7449944167) (lf 3440975))) (node (node (node (lf 11074084997) (lf 1409187) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 122606285062156) (lf 97318390243469) (lf 97318390243469)) (lf 123709085573325) (lf 13577312604388730732592)) (node (node (lf 13892706439) (lf 105563317338136) (lf 13892706439) (lf 13892706439)) (node (lf 7852204085) (lf 1004399485335765034) (lf 7852204085) (lf 7852204085)) (lf 5973385289) (lf 1144052310303654074)) (node (node (lf 1253527) (lf 123155906297886) (lf 1253527) (lf 1253527)) (node (lf 173727132631092) (lf 1153022668803866632) (lf 173727132631092) (lf 173727132631092)) (lf 141302345375905) (lf 3195173)) (node (node (lf 1466531) (lf 113261777895476) (lf 1466531) (lf 1466531)) (node (lf 128107132035271) (lf 1153022670682914852) (lf 128107132035271) (lf 128107132035271)) (lf 7047028777) (lf 3440993))) (node (node (node (lf 13355835527) (lf 13087752250) (lf 13355835527) (lf 13355835527)) (node (lf 11476983951) (lf 122606285078542) (lf 11476983951) (lf 11476983951)) (lf 15101206729) (lf 9445818464106941382832)) (node (node (lf 14027071629) (lf 131948911853596) (lf 14027071629) (lf 14027071629)) (node (lf 828761849185206420) (lf 1062972119417978928) (lf 828761849185206420) (lf 828761849185206420)) (lf 761883) (lf 141303419248833)) (node (node (lf 101715094446217) (lf 1144016568389681192) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441873584) (lf 882793497827508244) (lf 140750441873584) (lf 140750441873584)) (lf 1990885) (lf 3178801)) (node (node (lf 1324114368224616482) (lf 109964048269376) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 15772262603) (lf 140749836894264) (lf 15772262603) (lf 15772262603)) (lf 15906726059) (lf 3244399)))) (node (node (node (node (lf 90119) (lf 3359103) (lf 90119) (lf 90119)) (node (lf 31338833158153) (lf 123159127523406) (lf 31338833158153) (lf 31338833158153)) (lf 8707800064226900869260) (lf 1957999)) (node (node (lf 5033517067) (lf 15033172003) (lf 5033517067) (lf 5033517067)) (node (lf 16174817457) (lf 122607895838776) (lf 16174817457) (lf 16174817457)) (lf 9003002018649834406084) (lf 134705476960436)) (node (node (lf 15944596496389) (lf 864777994169024542) (lf 15944596496389) (lf 15944596496389)) (node (lf 4362543129) (lf 1062972121565462608) (lf 4362543129) (lf 4362543129)) (lf 1810525) (lf 3293449)) (node (node (lf 1946329101) (lf 16107044904) (lf 1946329101) (lf 1946329101)) (node (lf 125908377247941) (lf 1098968479770247204) (lf 125908377247941) (lf 125908377247941)) (lf 6778560549) (lf 3293509))) (node (node (node (lf 1089541) (lf 107212987236382) (lf 1089541) (lf 1089541)) (node (lf 11611234443) (lf 1004403881100640264) (lf 11611234443) (lf 11611234443)) (lf 8781650092016033906830) (lf 17114718439)) (node (node (lf 13758472325) (lf 1008889885857480728) (lf 13758472325) (lf 13758472325)) (node (lf 12550824083) (lf 1004417077119418404) (lf 12550824083) (lf 12550824083)) (lf 1827033) (lf 1693418338057388088)) (node (node (lf 810731505810817156) (lf 7084387480700872769566) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 138001260109995) (lf 8560027915313891016712) (lf 138001260109995) (lf 138001260109995)) (lf 1827023) (lf 3473689)) (node (node (lf 12953329817) (lf 15033794656) (lf 12953329817) (lf 12953329817)) (node (lf 40136939708425) (lf 1044949473497514064) (lf 40136939708425) (lf 40136939708425)) (lf 16577798375) (lf 3424597))) (node (node (node (lf 13221601413) (lf 1008913530995081268) (lf 13221601413) (lf 13221601413)) (node (lf 792728653582860428) (lf 1004399483322499084) (lf 792728653582860428) (lf 792728653582860428)) (lf 132505178595529) (lf 132507192074417)) (node (node (lf 13892706443) (lf 113259898847256) (lf 13892706443) (lf 13892706443)) (node (lf 7852171285) (lf 1044957720505810986) (lf 7852171285) (lf 7852171285)) (lf 794713) (lf 14093884496544365527102)) (node (node (lf 1302679) (lf 105564659515432) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 8560226073697495678984) (lf 69823350956063) (lf 69823350956063)) (lf 9445746397716005126304) (lf 3326245)) (node (node (lf 10773348927599102173218) (lf 131953475846196) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 128107668971721) (lf 8560118003799113007142) (lf 128107668971721) (lf 128107668971721)) (lf 1080992019110461640) (lf 3539297))) (node (node (node (lf 22541666164743) (lf 13087801408) (lf 22541666164743) (lf 22541666164743)) (node (lf 96768433111182) (lf 1004417075643023374) (lf 96768433111182) (lf 96768433111182)) (lf 696403) (lf 7852679219)) (node (node (lf 792721504878035080) (lf 864790088797028380) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 12416606359) (lf 1004410480989077554) (lf 12416606359) (lf 12416606359)) (lf 1007643) (lf 1157564758318907584)) (node (node (lf 7969714099905612644488) (lf 1080969471201902632) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1597507) (lf 9002749779680795328532) (lf 1597507) (lf 1597507)) (lf 1990887) (lf 3162419)) (node (node (lf 1368199) (lf 123158187999296) (lf 1368199) (lf 1368199)) (node (lf 1679437) (lf 8707800052675719594040) (lf 1679437) (lf 1679437)) (lf 1941613) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3473791) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 131955623329876) (lf 57728186064937) (lf 57728186064937)) (lf 61028331806735) (lf 13503521126143666995278)) (node (node (lf 13624254603) (lf 16107044899) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 127558315409512) (lf 16174686381) (lf 16174686381)) (lf 9003002017000365523092) (lf 974951)) (node (node (lf 46731190509573) (lf 1008893184392364062) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953526425) (lf 140753462091886) (lf 12953526425) (lf 12953526425)) (lf 6241820749) (lf 3293453)) (node (node (lf 10551960982613777399830) (lf 864793394579767354) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 7822338331541218279556) (lf 1044931881311469616) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15638241445) (lf 3424585))) (node (node (node (lf 1409392645) (lf 107214866432040) (lf 1409392645) (lf 1409392645)) (node (lf 15772115115) (lf 936823495659749384) (lf 15772115115) (lf 15772115115)) (lf 62127843434573) (lf 62129856946281)) (node (node (lf 43432789794827) (lf 11543969816) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 140752454975524) (lf 1482805) (lf 1482805)) (lf 1827015) (lf 8523833403)) (node (node (lf 954862087250813060) (lf 7822284265248361283614) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 137451504222362) (lf 8560036922513145774088) (lf 137451504222362) (lf 137451504222362)) (lf 12986944728738600517712) (lf 3440925)) (node (node (lf 1008911880453079192) (lf 7527109350565335220276) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 57729259970569) (lf 140753058922600) (lf 57729259970569) (lf 57729259970569)) (lf 16040911015) (lf 3424599))) (node (node (node (lf 7231862348606289805445) (lf 13087703092) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062944631225090188) (lf 122604942245900) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 16174948559) (lf 141303419347153)) (node (node (lf 10805698701) (lf 9371900836136794882072) (lf 10805698701) (lf 10805698701)) (node (lf 134702591025331) (lf 828759094029910064) (lf 134702591025331) (lf 134702591025331)) (lf 729113) (lf 9445881521099734106334)) (node (node (lf 31337759285257) (lf 1080962874132037672) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362592305) (lf 1153035862943596552) (lf 4362592305) (lf 4362592305)) (lf 942181) (lf 3260711)) (node (node (lf 125906229502117) (lf 105565599039546) (lf 125906229502117) (lf 125906229502117)) (node (lf 8560226109437932765320) (lf 8781478938181588418608) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 131957033582792) (lf 3342697))) (node (node (node (lf 10268778631) (lf 1080973874818842696) (lf 10268778631) (lf 10268778631)) (node (lf 130853696225422) (lf 122606285127700) (lf 130853696225422) (lf 130853696225422)) (lf 1728707) (lf 9224480056519836713138)) (node (node (lf 936845490254889096) (lf 12482723868) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 135252279705750) (lf 1044957721445335096) (lf 135252279705750) (lf 135252279705750)) (lf 2056413) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 927851479636181032) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1663171) (lf 9002839851673342902292) (lf 1663171) (lf 1663171)) (lf 1990851) (lf 3178813)) (node (node (lf 31338833174565) (lf 8265060189303468556360) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 1153051259327840312) (lf 51132458639373) (lf 51132458639373)) (lf 1639371844329701452) (lf 3277173)))) (node (node (node (node (lf 1138823) (lf 954870333587488792) (lf 1138823) (lf 1138823)) (node (lf 89464347826477860678565896) (lf 139653010145376) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 100949364644900102929432590) (lf 132507192058063)) (node (node (lf 13624500363) (lf 17047249022) (lf 13624500363) (lf 13624500363)) (node (lf 11289920812058490978322) (lf 134155385176180) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 680007) (lf 2089207)) (node (node (lf 83418980840616371656237060) (lf 954857689606422558) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4228341811) (lf 738678308946083848) (lf 4228341811) (lf 4228341811)) (lf 15101305037) (lf 3391763)) (node (node (lf 999887088878043278) (lf 1080976072298594380) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 5302198343) (lf 1044936279357980728) (lf 5302198343) (lf 5302198343)) (lf 16443547845) (lf 3391821))) (node (node (node (lf 4630683653) (lf 1335336) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577771) (lf 1071979315988381704) (lf 130304007577771) (lf 130304007577771)) (lf 53331750395977) (lf 62129722695729)) (node (node (lf 1171595) (lf 98966247473176) (lf 1171595) (lf 1171595)) (node (lf 7852171315) (lf 1004417077253636134) (lf 7852171315) (lf 7852171315)) (lf 1630359) (lf 17114816747)) (node (node (lf 2080563219) (lf 113260301500446) (lf 2080563219) (lf 2080563219)) (node (lf 4362559517) (lf 8560081958509419560968) (lf 4362559517) (lf 4362559517)) (lf 1585320401457315920) (lf 3473695)) (node (node (lf 417827) (lf 9371783757939645825076) (lf 417827) (lf 417827)) (node (lf 99135754527523827993837576) (lf 6789194542823244169252) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 1908841) (lf 3539291))) (node (node (node (lf 2617368583) (lf 878307492936286266) (lf 2617368583) (lf 2617368583)) (node (lf 16040468651) (lf 1062972117002059788) (lf 16040468651) (lf 16040468651)) (lf 132506252353741) (lf 141303419117745)) (node (node (lf 14027202703) (lf 864777994168942620) (lf 14027202703) (lf 14027202703)) (node (lf 101716973625493) (lf 1004410480854859824) (lf 101716973625493) (lf 101716973625493)) (lf 15101272265) (lf 1148555360443678942)) (node (node (lf 10330573028832560988168) (lf 927843783054671912) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115288670369) (lf 8560117989505461846028) (lf 106115288670369) (lf 106115288670369)) (lf 942187) (lf 3195179)) (node (node (lf 1026915284114751620) (lf 116560715481146) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8560226095687728234544) (lf 1663051) (lf 1663051)) (lf 7449960491) (lf 3260781))) (node (node (node (lf 13490004101) (lf 13691805772) (lf 13490004101) (lf 13490004101)) (node (lf 167130062790696) (lf 1004410478975811604) (lf 167130062790696) (lf 167130062790696)) (lf 64327135043605) (lf 7852433461)) (node (node (lf 3422724115) (lf 13422362652) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 127558314950718) (lf 1515577) (lf 1515577)) (lf 1826971) (lf 3252619)) (node (node (lf 3959676955) (lf 1144026463994478632) (lf 3959676955) (lf 3959676955)) (node (lf 97926681079912863791333380) (lf 8560226080294565445652) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876069) (lf 3350935)) (node (node (lf 26940786663433) (lf 131954818023496) (lf 26940786663433) (lf 26940786663433)) (node (lf 100344237589254090412032012) (lf 1153049061915164752) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 132507057823949) (lf 3424633))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 90117) (lf 90117)) (node (lf 31339370061861) (lf 139651667968076) (lf 31339370061861) (lf 31339370061861)) (lf 130305886822541) (lf 1080994218402152620)) (node (node (lf 2885787659) (lf 1144030864524427348) (lf 2885787659) (lf 2885787659)) (node (lf 1450157) (lf 122606956314666) (lf 1450157) (lf 1450157)) (lf 134704738771093) (lf 134706416615604)) (node (node (lf 1220629) (lf 16107044892) (lf 1220629) (lf 1220629)) (node (lf 3825639449) (lf 1062972120760156228) (lf 3825639449) (lf 3825639449)) (lf 1663131) (lf 3383707)) (node (node (lf 12550627467) (lf 1144030862041055272) (lf 12550627467) (lf 12550627467)) (node (lf 112713432342661) (lf 801730904363253796) (lf 112713432342661) (lf 112713432342661)) (lf 7315693605) (lf 3178821))) (node (node (node (lf 1335443) (lf 107215269134364) (lf 1335443) (lf 1335443)) (node (lf 10994736881380117200906) (lf 1004392885984198664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 8191291231262545068174) (lf 140203773485263)) (node (node (lf 11610988683) (lf 86871619387416) (lf 11610988683) (lf 11610988683)) (node (lf 16308936883) (lf 1004399484933111844) (lf 16308936883) (lf 16308936883)) (lf 581655) (lf 1693418338862825528)) (node (node (lf 117108257235077) (lf 8855247890182446678046) (lf 117108257235077) (lf 117108257235077)) (node (lf 8254873643) (lf 6493992579054663139336) (lf 8254873643) (lf 8254873643)) (lf 1040479) (lf 3375385)) (node (node (lf 12953329823) (lf 1080980470345105492) (lf 12953329823) (lf 12953329823)) (node (lf 13893165191) (lf 17181179966) (lf 13893165191) (lf 13893165191)) (lf 7047274535) (lf 3457359))) (node (node (node (lf 13221568645) (lf 1597612) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 1004392886252634124) (lf 130304007577765) (lf 130304007577765)) (lf 132505178595533) (lf 132507192107241)) (node (node (lf 1302671) (lf 7822320290746845429784) (lf 1302671) (lf 1302671)) (node (lf 31339638464533) (lf 122606955511850) (lf 31339638464533) (lf 31339638464533)) (lf 729173) (lf 2089087)) (node (node (lf 10671546515) (lf 131951999451166) (lf 10671546515) (lf 10671546515)) (node (lf 173727132581916) (lf 936823494652968968) (lf 173727132581916) (lf 173727132581916)) (lf 9445746397716005191888) (lf 3227941)) (node (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 128107132035269) (lf 1153055656032239652) (lf 128107132035269) (lf 128107132035269)) (lf 108807456308923179341512744) (lf 3473761))) (node (node (node (lf 13356032135) (lf 954870336271843392) (lf 13356032135) (lf 13356032135)) (node (lf 16040419495) (lf 1004392886386851854) (lf 16040419495) (lf 16040419495)) (lf 16174948553) (lf 9445818463007429755056)) (node (node (lf 11879587977) (lf 327708) (lf 11879587977) (lf 11879587977)) (node (lf 1098979476296319124) (lf 1071979318672736304) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1007699) (lf 141304291786976)) (node (node (lf 119309428007061) (lf 900825483422728232) (lf 119309428007061) (lf 119309428007061)) (node (lf 140750441873568) (lf 1044923084413141012) (lf 140750441873568) (lf 140750441873568)) (lf 1876163) (lf 3211569)) (node (node (lf 10847144904496058220550) (lf 112163071557696) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758980235) (lf 7674728341350577111096) (lf 13758980235) (lf 13758980235)) (lf 16040943787) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 57728185999397) (lf 131955220676686) (lf 57728185999397) (lf 57728185999397)) (lf 8707854109071898132620) (lf 62129856897103)) (node (node (lf 9597722763) (lf 15033172035) (lf 9597722763) (lf 9597722763)) (node (lf 1974449) (lf 14966587454) (lf 1974449) (lf 1974449)) (lf 8117540287063797563540) (lf 2023543)) (node (node (lf 29139004497941) (lf 918821190502776862) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825541145) (lf 1062977070374420584) (lf 3825541145) (lf 3825541145)) (lf 6510321749) (lf 3178765)) (node (node (lf 10478164980977407000588) (lf 17046683688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111747289221) (lf 828759099197292592) (lf 117111747289221) (lf 117111747289221)) (lf 15906709733) (lf 3342661))) (node (node (node (lf 872488965) (lf 864780749256523806) (lf 872488965) (lf 872488965)) (node (lf 15772000427) (lf 122604673810440) (lf 15772000427) (lf 15772000427)) (lf 1712209) (lf 17114718415)) (node (node (lf 13758734477) (lf 10200875032) (lf 13758734477) (lf 13758734477)) (node (lf 16308986035) (lf 1044957720103157796) (lf 16308986035) (lf 16308986035)) (lf 1777863) (lf 1693417238545760312)) (node (node (lf 954846693886673028) (lf 7379535385880762466334) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 102816283967642) (lf 6494001586253917896712) (lf 102816283967642) (lf 102816283967642)) (lf 2089183) (lf 3490073)) (node (node (lf 15100813465) (lf 16107536496) (lf 15100813465) (lf 15100813465)) (node (lf 57729259986953) (lf 1098992669026058320) (lf 57729259986953) (lf 57729259986953)) (lf 15638257863) (lf 3473749))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (node (lf 1062946280693907620) (lf 1004400582834143244) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 14027448521) (lf 141303419363537)) (node (node (lf 13892706439) (lf 8265096191712208519192) (lf 13892706439) (lf 13892706439)) (node (lf 64324987297813) (lf 1099000916034355242) (lf 64324987297813) (lf 64324987297813)) (lf 6510288921) (lf 14093884494345342271550)) (node (node (lf 1237127) (lf 112161729380392) (lf 1237127) (lf 1237127)) (node (lf 69823216705567) (lf 8707800026287440527368) (lf 69823216705567) (lf 69823216705567)) (lf 9445746397715736690848) (lf 3162407)) (node (node (lf 10773348921001831055364) (lf 9372026952319524274228) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 128107132035209) (lf 1153022670817132582) (lf 128107132035209) (lf 128107132035209)) (lf 131957033582820) (lf 3162467))) (node (node (node (lf 40133852209157) (lf 1144021520621748288) (lf 40133852209157) (lf 40133852209157)) (node (lf 130853696258214) (lf 1044957718626762766) (lf 130853696258214) (lf 130853696258214)) (lf 942163) (lf 16846332147)) (node (node (lf 936836692953890952) (lf 12080021532) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 16577405107) (lf 122607895035960) (lf 16577405107) (lf 16577405107)) (lf 104576584825608356753915930) (lf 1157564758318907584)) (node (node (lf 7969822190145161576596) (lf 12885426216) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 565315) (lf 8560081965106489327636) (lf 565315) (lf 565315)) (lf 1892547) (lf 3195187)) (node (node (lf 1892519) (lf 131954281152576) (lf 1892519) (lf 1892519)) (node (lf 59928551710789) (lf 8781587028970692018232) (lf 59928551710789) (lf 59928551710789)) (lf 1639371844329750628) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506559) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 9372026969911710318676) (lf 57727649128457) (lf 57727649128457)) (lf 100949364644900102929465414) (lf 140203907735787)) (node (node (lf 10403045515) (lf 16107044931) (lf 10403045515) (lf 10403045515)) (node (lf 16174817457) (lf 129757338665068) (lf 16174817457) (lf 16174817457)) (lf 729159) (lf 17114783987)) (node (node (lf 46732801187861) (lf 1080950779504033822) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288703129) (lf 7674476113383164837896) (lf 106115288703129) (lf 106115288703129)) (lf 6241820701) (lf 3326221)) (node (node (lf 10551960982613777399822) (lf 12483657786) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 140749300826160) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16443613413) (lf 3457353))) (node (node (node (lf 2483134469) (lf 109964249595944) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 1004417075240370184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 53331750412361) (lf 62129856946225)) (node (node (lf 43432789794823) (lf 6862999526919656341528) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579237) (lf 1004399485067329574) (lf 31339638579237) (lf 31339638579237)) (lf 2023647) (lf 8255332411)) (node (node (lf 1237015) (lf 105563719991326) (lf 1237015) (lf 1237015)) (node (lf 1126002723126591642) (lf 7674611221371986198536) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 12986944728738600517712) (lf 3359007)) (node (node (lf 303139) (lf 7822257255745224917044) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 140753864228980) (lf 57729796874249) (lf 57729796874249)) (lf 16577781927) (lf 3359067))) (node (node (node (lf 1105927) (lf 1144013269854748707) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1004410478438940684) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 123709085556937) (lf 141303419347121)) (node (node (lf 14026924173) (lf 123155503644696) (lf 14026924173) (lf 14026924173)) (node (lf 99517816152213) (lf 1004403883784994864) (lf 99517816152213) (lf 99517816152213)) (lf 15101272277) (lf 1153061709118619870)) (node (node (lf 10330428896601853558792) (lf 12080021544) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 8560027917512914272268) (lf 35738356228145) (lf 35738356228145)) (lf 827427) (lf 3326247)) (node (node (lf 125905692565637) (lf 109963645616186) (lf 125905692565637) (lf 125905692565637)) (node (lf 8560262138234951729288) (lf 1153022671488221232) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 131957033566408) (lf 3178861))) (node (node (node (lf 13490004103) (lf 13423370312) (lf 13490004103) (lf 13490004103)) (node (lf 130853293572238) (lf 1004396185324437524) (lf 130853293572238) (lf 130853293572238)) (lf 1990867) (lf 2007157)) (node (node (lf 936845490254872712) (lf 12885426204) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 1107986675349635222) (lf 1062950674377629752) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 1810587) (lf 3195139)) (node (node (lf 1269787) (lf 1008916274136809512) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 1153022669609173012) (lf 1613893) (lf 1613893)) (lf 1990819) (lf 3195197)) (node (node (lf 22542605918217) (lf 116561655005256) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1153055657374416952) (lf 59928551661581) (lf 59928551661581)) (lf 132507057873101) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 1008913529116033048) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 139654083887216) (lf 1400875) (lf 1400875)) (lf 100949364644899552838074382) (lf 16175194343)) (node (node (lf 7453250302387237781643) (lf 864774695634042904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031319405306755432466) (lf 17181179987) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 974931) (lf 2023655)) (node (node (lf 99516071190675) (lf 11544018974) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341803) (lf 792721504474628104) (lf 4228341803) (lf 4228341803)) (lf 14832804045) (lf 3424531)) (node (node (lf 999887088878010510) (lf 13691617356) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13893181639) (lf 1098979474886524984) (lf 13893181639) (lf 13893181639)) (lf 16443547813) (lf 3457357))) (node (node (node (lf 4630814725) (lf 1597480) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 1099000913752653832) (lf 95119232770189) (lf 95119232770189)) (lf 62127843418185) (lf 62129454063665)) (node (node (lf 13892706443) (lf 9371756720948718764056) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412517) (lf 1044957720237375526) (lf 64324987412517) (lf 64324987412517)) (lf 2023575) (lf 17114816699)) (node (node (lf 10268893331) (lf 8855392005370522796062) (lf 10268893331) (lf 10268893331)) (node (lf 3959857181) (lf 7674647250169005228040) (lf 3959857181) (lf 3959857181)) (lf 141302345474209) (lf 3490079)) (node (node (lf 1351843) (lf 105565196386356) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877768) (lf 8560081973902582349860) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 7584161865) (lf 3318163))) (node (node (node (lf 9597689991) (lf 12482723875) (lf 9597689991) (lf 9597689991)) (node (lf 11879637135) (lf 1071979316256817164) (lf 11879637135) (lf 11879637135)) (lf 15101206733) (lf 9445818464107210014896)) (node (node (lf 10805682313) (lf 10603446300) (lf 10805682313) (lf 10805682313)) (node (lf 134702591025317) (lf 936845485086998576) (lf 134702591025317) (lf 134702591025317)) (lf 15101272217) (lf 141304358904033)) (node (node (lf 10330573028832560971784) (lf 1008908577555300392) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197695665) (lf 7674728317161321299980) (lf 141300197695665) (lf 141300197695665)) (lf 106994141370981130044981282) (lf 3244331)) (node (node (lf 1026919682161262724) (lf 123157785346106) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5302231115) (lf 1153035865627951152) (lf 5302231115) (lf 5302231115)) (lf 16040960235) (lf 3309933))) (node (node (node (lf 110511187370117) (lf 1008919579315667022) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369155863667154984) (lf 1044957719029415956) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 102762974726248130400632900) (lf 13724904574675183108148)) (node (node (lf 82814444134824463330082835) (lf 13690830876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953542169) (lf 129757338239038) (lf 35737953542169) (lf 35737953542169)) (lf 1728715) (lf 3285391)) (node (node (lf 10671579283) (lf 1008919572671741992) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115941660810297348) (lf 9002947938064399990804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7315726437) (lf 3375425)) (node (node (lf 57727649128487) (lf 139651399532616) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947084) (lf 1153051260938453072) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507057823917) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (node (lf 26940786647049) (lf 116562057658446) (lf 26940786647049) (lf 26940786647049)) (lf 8707854109071898132676) (lf 8855504637150434525356)) (node (node (lf 2885804043) (lf 1144030866671910996) (lf 2885804043) (lf 2885804043)) (node (lf 16174686381) (lf 122607358967856) (lf 16174686381) (lf 16174686381)) (lf 134705007206597) (lf 134706416484532)) (node (node (lf 15944596496403) (lf 17046683676) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953443865) (lf 1099000917779185732) (lf 35737953443865) (lf 35737953443865)) (lf 2056347) (lf 3178761)) (node (node (lf 837756402512576650) (lf 15033172008) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125908377215173) (lf 828752502127525924) (lf 125908377215173) (lf 125908377215173)) (lf 7852564549) (lf 3227973))) (node (node (node (lf 1597587) (lf 1335324) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1004396184519131144) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 8781650092566125297806) (lf 17114718443)) (node (node (lf 13758472331) (lf 9371657641756916432920) (lf 13758472331) (lf 13758472331)) (node (lf 102816485367955) (lf 1004403882979688484) (lf 102816485367955) (lf 102816485367955)) (lf 974871) (lf 1693418338862694456)) (node (node (lf 117110136316053) (lf 98966650126366) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638576115755) (lf 6789140484234552836104) (lf 34638576115755) (lf 34638576115755)) (lf 778271) (lf 3408153)) (node (node (lf 15100813471) (lf 14228488276) (lf 15100813471) (lf 15100813471)) (node (lf 8486430125394151096454) (lf 936856485370658884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927719) (lf 3375445))) (node (node (node (lf 10000375941) (lf 837768490630152227) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 1004393985764278284) (lf 130304007577741) (lf 130304007577741)) (lf 14027448525) (lf 141303419363565)) (node (node (lf 13892837519) (lf 109961363914776) (lf 13892837519) (lf 13892837519)) (node (lf 3557072917) (lf 1004410480452206634) (lf 3557072917) (lf 3557072917)) (lf 5973385241) (lf 14093884496544902529118)) (node (node (lf 1237139) (lf 9372026940224896368670) (lf 1237139) (lf 1237139)) (node (lf 35738356244511) (lf 140746615668744) (lf 35738356244511) (lf 35738356244511)) (lf 8302034753247350751392) (lf 3260709)) (node (node (lf 55528894308389) (lf 9371900851529957670964) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107668906181) (lf 6789194543922755797030) (lf 128107668906181) (lf 128107668906181)) (lf 132506789404873) (lf 3490145))) (node (node (node (lf 7305658333200028598407) (lf 1008913531800387648) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16040419471) (lf 1004399483456716814) (lf 16040419471) (lf 16040419471)) (lf 16175079633) (lf 1990771)) (node (node (lf 14027071625) (lf 112161729380380) (lf 14027071625) (lf 14027071625)) (node (lf 1098979476296204436) (lf 1099000916437008432) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1007691) (lf 141304291786944)) (node (node (lf 101715631349897) (lf 927847081589604392) (lf 101715631349897) (lf 101715631349897)) (node (lf 140750441808032) (lf 1098966279941685268) (lf 140750441808032) (lf 140750441808032)) (lf 1876131) (lf 3244337)) (node (node (lf 10847144904496058220550) (lf 113262583201856) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893197963) (lf 8560172056890246201400) (lf 13893197963) (lf 13893197963)) (lf 15772246187) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 139651802185806) (lf 57727112224777) (lf 57727112224777)) (lf 8707854107422429315212) (lf 69826572574799)) (node (node (lf 10403029131) (lf 15033983072) (lf 10403029131) (lf 10403029131)) (node (lf 12953460909) (lf 114359947386960) (lf 12953460909) (lf 12953460909)) (lf 9003002018649834406036) (lf 974963)) (node (node (lf 46731190542357) (lf 927828389891735582) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526453) (lf 1099005867393450088) (lf 12953526453) (lf 12953526453)) (lf 6510321741) (lf 3244301)) (node (node (lf 1302559) (lf 864790096044884020) (lf 1302559) (lf 1302559)) (node (lf 125907840311429) (lf 96767761170480) (lf 125907840311429) (lf 125907840311429)) (lf 16443580645) (lf 3375433))) (node (node (node (lf 2483101701) (lf 878307491057238046) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 936823494854443016) (lf 102815948431499) (lf 102815948431499)) (lf 44535523156041) (lf 9372026984762366017742)) (node (node (lf 918828891447050372) (lf 954857689203769368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308920467) (lf 1062972118612672548) (lf 16308920467) (lf 16308920467)) (lf 2023641) (lf 2056315)) (node (node (lf 954862087250813074) (lf 8855274911780210950174) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 137451504287914) (lf 6789149491433807593480) (lf 137451504287914) (lf 137451504287914)) (lf 1826975) (lf 3522841)) (node (node (lf 123708011454617) (lf 17047060606) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729796874309) (lf 140751448309840) (lf 57729796874309) (lf 57729796874309)) (lf 15638257831) (lf 3539285))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 1004403881369075724) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 132506252353743) (lf 141303419347177)) (node (node (lf 13892837519) (lf 8855392002071987912728) (lf 13892837519) (lf 13892837519)) (node (lf 101716973740197) (lf 140752455024682) (lf 101716973740197) (lf 101716973740197)) (lf 729161) (lf 141304358985975)) (node (node (lf 1253401) (lf 1409064) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 8781587002582412951560) (lf 1581121) (lf 1581121)) (lf 843877) (lf 3211559)) (node (node (lf 10773348927598900822020) (lf 139650057355316) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8560262142083443769540) (lf 7674674293757002055728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1080992019110461640) (lf 3309923))) (node (node (node (lf 40134926082057) (lf 918844288233209928) (lf 40134926082057) (lf 40134926082057)) (node (lf 1071953479747289230) (lf 1062972117136277518) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 679955) (lf 16443662515)) (node (node (lf 936845489046913160) (lf 1144013269854748700) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 101167016493206) (lf 936849883133509688) (lf 101167016493206) (lf 101167016493206)) (lf 1827037) (lf 141303352131776)) (node (node (lf 7969822186296669536392) (lf 1144019866924613672) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 9002803822876323872788) (lf 1614019) (lf 1614019)) (lf 1990891) (lf 3227955)) (node (node (lf 15503515783) (lf 139650862661696) (lf 15503515783) (lf 15503515783)) (node (lf 42336231399437) (lf 8707908139066776682552) (lf 42336231399437) (lf 42336231399437)) (lf 13429734148749317144652) (lf 3178869)))) (node (node (node (node (lf 1335429) (lf 1597475) (lf 1335429) (lf 1335429)) (node (lf 57728185999369) (lf 139652204838996) (lf 57728185999369) (lf 57728185999369)) (lf 100948774286038799349235726) (lf 16175194347)) (node (node (lf 11476787339) (lf 16107724912) (lf 11476787339) (lf 11476787339)) (node (lf 11289668610479358230546) (lf 130856850292846) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 974937) (lf 2023667)) (node (node (lf 83418980840614172431630340) (lf 10603528222) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105565532881048) (lf 7674485120582419595272) (lf 105565532881048) (lf 105565532881048)) (lf 6241755165) (lf 3162383)) (node (node (lf 8191075032088930599054) (lf 12886310976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8412670170696942895236) (lf 1098976176351641650) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933) (lf 3539273))) (node (node (node (lf 4630618117) (lf 123158389325864) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 1044957718224109576) (lf 97318390292645) (lf 97318390292645)) (lf 62127843434569) (lf 62129856913457)) (node (node (lf 1216014781350232070) (lf 7822230218754297856024) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 3557187621) (lf 1004403883113906214) (lf 3557187621) (lf 3557187621)) (lf 1826967) (lf 8255266875)) (node (node (lf 2080579607) (lf 109961766567966) (lf 2080579607) (lf 2080579607)) (node (lf 1126002723126591642) (lf 6789194527430081380360) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1585320401457348696) (lf 3408159)) (node (node (lf 319523) (lf 8855274923874838855732) (lf 319523) (lf 319523)) (node (lf 99135754527527676485877828) (lf 6494001601647080685604) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15503777959) (lf 3391835))) (node (node (node (lf 1006706695) (lf 1144013269854871604) (lf 1006706695) (lf 1006706695)) (node (lf 11879669927) (lf 1004417075508805644) (lf 11879669927) (lf 11879669927)) (lf 132505178579145) (lf 141303419314385)) (node (node (lf 10805698697) (lf 131951596797976) (lf 10805698697) (lf 10805698697)) (node (lf 134702322573477) (lf 122607358165040) (lf 134702322573477) (lf 134702322573477)) (lf 14564368585) (lf 1153061709118554334)) (node (node (lf 10330573011789929414664) (lf 864793387331960872) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362543153) (lf 8560081960708442816524) (lf 4362543153) (lf 4362543153)) (lf 876647) (lf 3457321)) (node (node (lf 810742502000967812) (lf 112162668904506) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8560262142083443769480) (lf 140749300023344) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7449976939) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 954875284275494988) (lf 110511187370119) (lf 110511187370119)) (node (lf 1450033) (lf 1004399483859370004) (lf 1450033) (lf 1450033)) (lf 1728659) (lf 7852679253)) (node (node (lf 1543675923) (lf 1008916274136809500) (lf 1543675923) (lf 1543675923)) (node (lf 135252279607446) (lf 122608700391486) (lf 135252279607446) (lf 135252279607446)) (lf 1827019) (lf 3219847)) (node (node (lf 2080612379) (lf 13422362664) (lf 2080612379) (lf 2080612379)) (node (lf 46734412161093) (lf 140747420975124) (lf 46734412161093) (lf 46734412161093)) (lf 1597603) (lf 3244349)) (node (node (lf 57727112241189) (lf 9371900862525073948744) (lf 57727112241189) (lf 57727112241189)) (node (lf 59929625468941) (lf 1044949469739221054) (lf 59929625468941) (lf 59929625468941)) (lf 132507057873069) (lf 3375481)))) (node (node (node (node (lf 1597575) (lf 10200834072) (lf 1597575) (lf 1597575)) (node (lf 1342104577679573002) (lf 1004379691844468744) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 113813078204559) (lf 140203907735759)) (node (node (lf 1155085) (lf 10200776728) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 17181696160) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 679959) (lf 7986913337)) (node (node (lf 117108257235091) (lf 7379508364282998194206) (lf 117108257235091) (lf 117108257235091)) (node (lf 8254906427) (lf 936836692550746120) (lf 8254906427) (lf 8254906427)) (lf 1826911) (lf 3178773)) (node (node (lf 999886538786652302) (lf 954876382243618894) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503794375) (lf 140749837697080) (lf 15503794375) (lf 15503794375)) (lf 15369543845) (lf 3359055))) (node (node (node (lf 9463472261) (lf 139651063988264) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 1004380791624548364) (lf 130303739125925) (lf 130303739125925)) (lf 62128917192781) (lf 13577312605488510992432)) (node (node (lf 10671480967) (lf 7084387477402337886232) (lf 10671480967) (lf 10671480967)) (node (lf 3825639461) (lf 1062972118746890278) (lf 3825639461) (lf 3825639461)) (lf 9076798002143725928598) (lf 16846315707)) (node (node (lf 10671562903) (lf 116558836432926) (lf 10671562903) (lf 10671562903)) (node (lf 4362510365) (lf 7674674271766769500168) (lf 4362510365) (lf 4362510365)) (lf 123709622460577) (lf 3522847)) (node (node (lf 1368227) (lf 109963242962996) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485861384) (lf 8560118002699601379364) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 7584161833) (lf 3375457))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (node (lf 16040468647) (lf 1099000914021089292) (lf 16040468647) (lf 16040468647)) (lf 16174948557) (lf 8892402629997261095088)) (node (node (lf 14026907785) (lf 109955994943516) (lf 14026907785) (lf 14026907785)) (node (lf 134702591025301) (lf 1004417077924724784) (lf 134702591025301) (lf 134702591025301)) (lf 14564270233) (lf 141304358904001)) (node (node (lf 88520954912905) (lf 1080966172666970152) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197630113) (lf 6789194530728616263694) (lf 141300197630113) (lf 141300197630113)) (lf 1892581) (lf 3260715)) (node (node (lf 8412526040113556504708) (lf 131953878499386) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5302214667) (lf 7674674294856513683506) (lf 5302214667) (lf 5302214667)) (lf 16846266603) (lf 3342701))) (node (node (node (lf 13490135177) (lf 13826023502) (lf 13490135177) (lf 13490135177)) (node (lf 167133284016168) (lf 1062972117538930708) (lf 167133284016168) (lf 167133284016168)) (lf 102762089264516544363790356) (lf 134706483601589)) (node (node (lf 10403094675) (lf 13825064988) (lf 10403094675) (lf 10403094675)) (node (lf 4362543157) (lf 130856849883198) (lf 4362543157) (lf 4362543157)) (lf 2056403) (lf 3293443)) (node (node (lf 10671579275) (lf 13825065000) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115943859833552900) (lf 9003056024455457079316) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047258149) (lf 3440961)) (node (node (lf 31338833174537) (lf 116561923440716) (lf 31338833174537) (lf 31338833174537)) (node (lf 130305886871749) (lf 1153052360450097232) (lf 130305886871749) (lf 130305886871749)) (lf 132507057627309) (lf 3473785))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 57727649128485) (lf 9371900865823608832078) (lf 57727649128485) (lf 57727649128485)) (lf 8117504253868195217548) (lf 1067481769849749676)) (node (node (lf 2885902347) (lf 1080987068958376032) (lf 2885902347) (lf 2885902347)) (node (lf 1581233) (lf 122607493185586) (lf 1581233) (lf 1581233)) (lf 134704470204565) (lf 1103514964915290292)) (node (node (lf 46731190509587) (lf 837756396002148382) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362543145) (lf 1044949469739245648) (lf 4362543145) (lf 4362543145)) (lf 9224371956932425629850) (lf 3211529)) (node (node (lf 15944730714125) (lf 1144037459110920232) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 1044925284241702948) (lf 117111478853765) (lf 117111478853765)) (lf 7852564517) (lf 3260741))) (node (node (node (lf 7158066364012550996100) (lf 1597468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550774955) (lf 1004399483054063624) (lf 12550774955) (lf 12550774955)) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 11610988677) (lf 810731499300388888) (lf 11610988677) (lf 11610988677)) (node (lf 133603213615283) (lf 122606552858660) (lf 133603213615283) (lf 133603213615283)) (lf 103367511432038938879508502) (lf 13872483031964266987576)) (node (node (lf 117110136283269) (lf 9371756724247253647390) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816351084699) (lf 7674584199774221926408) (lf 102816351084699) (lf 102816351084699)) (lf 1843423) (lf 3424537)) (node (node (lf 123708011454623) (lf 1144030865128407124) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 1044942876427747396) (lf 1646665) (lf 1646665)) (lf 16040927463) (lf 3391829))) (node (node (node (lf 11074117765) (lf 837768491234181172) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 1004396184787566604) (lf 130303739076749) (lf 130303739076749)) (lf 123709085573321) (lf 141303419363561)) (node (node (lf 1695887) (lf 112160387203096) (lf 1695887) (lf 1695887)) (node (lf 7852171301) (lf 1004417077522071594) (lf 7852171301) (lf 7852171301)) (lf 6510288969) (lf 14093884496544902398014)) (node (node (lf 10671546503) (lf 139648580960286) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 7674728314962298044424) (lf 69823350956091) (lf 69823350956091)) (lf 9445746397716005191840) (lf 3309861)) (node (node (lf 10773132748219717271556) (lf 123157382692916) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 128106595131529) (lf 8560081975002093977638) (lf 128106595131529) (lf 128106595131529)) (lf 132506789388489) (lf 3514795))) (node (node (node (lf 1122313) (lf 12886237248) (lf 1122313) (lf 1122313)) (node (lf 16040386703) (lf 122605076463630) (lf 16040386703) (lf 16040386703)) (lf 8855446076609906966728) (lf 8255348851)) (node (node (lf 14027202721) (lf 1409052) (lf 14027202721) (lf 14027202721)) (node (lf 12416606375) (lf 122607492382770) (lf 12416606375) (lf 12416606375)) (lf 614427) (lf 141304291655872)) (node (node (lf 6789122479188201341064) (lf 1008911876090232872) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1153027619828400288) (lf 6789140490831622602772) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1925351) (lf 3309873)) (node (node (lf 1324114368157466630) (lf 116561118134336) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8634004080183119200394) (lf 1153029269094957112) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9224444023324234301610) (lf 3441009)))) (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (node (lf 31339370061833) (lf 123159530176596) (lf 31339370061833) (lf 31339370061833)) (lf 8707854109071898083468) (lf 13503584177088541573222)) (node (node (lf 11476770955) (lf 1144037463741677664) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607917) (lf 122609506451536) (lf 132504104607917) (lf 132504104607917)) (lf 9002984002601856041108) (lf 1040503)) (node (node (lf 46732801155093) (lf 954849988058611742) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622745) (lf 1099008066416705644) (lf 12416622745) (lf 12416622745)) (lf 6510321693) (lf 3260685)) (node (node (lf 10551960965571011592206) (lf 12081004596) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172896167502018) (lf 936845490254381104) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15638241477) (lf 3408201))) (node (node (node (lf 4630585349) (lf 13087522846) (lf 4630585349) (lf 4630585349)) (node (lf 12550758539) (lf 950373879711924232) (lf 12550758539) (lf 12550758539)) (lf 53331750412365) (lf 1974385)) (node (node (lf 1171471) (lf 1008900884732313624) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 1071979317867429924) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1777815) (lf 8523833459)) (node (node (lf 954862087049461892) (lf 102265185058846) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 137451504287898) (lf 7674593206973476683784) (lf 137451504287898) (lf 137451504287898)) (lf 1843297) (lf 3391773)) (node (node (lf 15101075617) (lf 7084387492795500675124) (lf 15101075617) (lf 15101075617)) (node (lf 44535120437257) (lf 1099005863165591656) (lf 44535120437257) (lf 44535120437257)) (lf 16040911047) (lf 3359063))) (node (node (node (lf 13221798021) (lf 12080144436) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 116007872479244) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 15101206735) (lf 132507057856689)) (node (node (lf 9597722761) (lf 116558433779736) (lf 9597722761) (lf 9597722761)) (node (lf 101716973740181) (lf 1004400585250062384) (lf 101716973740181) (lf 101716973740181)) (lf 5973286937) (lf 141304358985967)) (node (node (lf 31337759301641) (lf 1008905279020367912) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592313) (lf 9002947931467330224136) (lf 4362592313) (lf 4362592313)) (lf 876645) (lf 3227943)) (node (node (lf 99517413499013) (lf 7822284280641524072506) (lf 99517413499013) (lf 99517413499013)) (node (lf 7969930299079227113608) (lf 8560118009296671146032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 128108541542600) (lf 3342691))) (node (node (node (lf 9740205152082650513412) (lf 1008916280780783688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 130853696258190) (lf 1071979316391034894) (lf 130853696258190) (lf 130853696258190)) (lf 1745107) (lf 16846315699)) (node (node (lf 936845490254889100) (lf 864793387331960860) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 135252279705766) (lf 1044936275599712312) (lf 135252279705766) (lf 135252279705766)) (lf 1810635) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 918844280247222312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1630403) (lf 1153018271562596372) (lf 1630403) (lf 1630403)) (lf 1925315) (lf 3277107)) (node (node (lf 26940786663461) (lf 7600977402648716738632) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 1153049060304551992) (lf 59928551710733) (lf 59928551710733)) (lf 1639370194860933196) (lf 3228021)))) (node (node (node (node (lf 1597573) (lf 878300893584719896) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 131956428636256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 100949364644900102929465358) (lf 140203907735783)) (node (node (lf 13624270987) (lf 17046986878) (lf 13624270987) (lf 13624270987)) (node (lf 11289920815357093109794) (lf 134154579869812) (lf 11289920815357093109794) (lf 11289920815357093109794)) (lf 729111) (lf 17114783975)) (node (node (lf 83418980840616371454885892) (lf 1144001175226744862) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 7674512142180183867400) (lf 1531963) (lf 1531963)) (lf 15101305045) (lf 3358995)) (node (node (lf 999887088878043286) (lf 13423181896) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172895966150788) (lf 101165807681592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15906676901) (lf 3375437))) (node (node (node (lf 2483200005) (lf 131954482479144) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292621) (lf 1062972116733624328) (lf 97318390292621) (lf 97318390292621)) (lf 62128917192783) (lf 62129856716849)) (node (node (lf 10671480971) (lf 8264952076524132401176) (lf 10671480971) (lf 10671480971)) (node (lf 3557187605) (lf 122606687076390) (lf 3557187605) (lf 3557187605)) (lf 2023623) (lf 17114816755)) (node (node (lf 1677910023) (lf 112160789856286) (lf 1677910023) (lf 1677910023)) (node (lf 4362559541) (lf 7674638242969750470664) (lf 4362559541) (lf 4362559541)) (lf 1585320401457348688) (lf 3440927)) (node (node (lf 352291) (lf 102266661453876) (lf 352291) (lf 352291)) (node (lf 99135164195684672269221896) (lf 8560036937906308562980) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 9076870068535266164902) (lf 3440987))) (node (node (node (lf 2617319431) (lf 864793393975787578) (lf 2617319431) (lf 2617319431)) (node (lf 11879669903) (lf 1044957718492545036) (lf 11879669903) (lf 11879669903)) (lf 14027432137) (lf 141303419314353)) (node (node (lf 14027071631) (lf 139648178307096) (lf 14027071631) (lf 14027071631)) (node (lf 134702322573461) (lf 950367285326413872) (lf 134702322573461) (lf 134702322573461)) (lf 14564368537) (lf 1153061708850118878)) (node (node (lf 10330573028832560988180) (lf 918836583665713192) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 8560090967907697573900) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 942183) (lf 3162411)) (node (node (lf 1026919682631049378) (lf 113262180548666) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8560262142083443753096) (lf 7674728336952530599984) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315742763) (lf 3244397))) (node (node (node (lf 10268778629) (lf 1080976073842098252) (lf 10268778629) (lf 10268778629)) (node (lf 62126769446953) (lf 122605479116820) (lf 62126769446953) (lf 62126769446953)) (lf 1744981) (lf 7852564565)) (node (node (lf 1812111379) (lf 1080973869248479260) (lf 1812111379) (lf 1812111379)) (node (lf 135251876954262) (lf 122609505796158) (lf 135251876954262) (lf 135251876954262)) (lf 2056415) (lf 3227907)) (node (node (lf 3959660571) (lf 13690830888) (lf 3959660571) (lf 3959660571)) (node (lf 46734412128261) (lf 9002893894868871446548) (lf 46734412128261) (lf 46734412128261)) (lf 8929278100447367282850) (lf 3277117)) (node (node (lf 31339370061863) (lf 123158724870216) (lf 31339370061863) (lf 31339370061863)) (node (lf 100344827939109294114947140) (lf 8707908152260916215888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130307900154029) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 10201096216) (lf 1204363) (lf 1204363)) (node (lf 1342130966965346338) (lf 1004380791356112904) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 131405532684431) (lf 17114734831)) (node (node (lf 1207006482449645572) (lf 6641539518842936737816) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550840499) (lf 1004393987374891044) (lf 12550840499) (lf 12550840499)) (lf 778263) (lf 7852597305)) (node (node (lf 117110136283283) (lf 7600869293167915466782) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959840811) (lf 1044923083607834632) (lf 3959840811) (lf 3959840811)) (lf 794719) (lf 3227925)) (node (node (lf 10805829785) (lf 13825835086) (lf 10805829785) (lf 10805829785)) (node (lf 13490512007) (lf 127554087092286) (lf 13490512007) (lf 13490512007)) (lf 1892455) (lf 3408207))) (node (node (node (lf 10000343173) (lf 1409059) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 1004384090159480844) (lf 130303739125901) (lf 130303739125901)) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 1171591) (lf 102264782405656) (lf 1171591) (lf 1171591)) (node (lf 3825639445) (lf 1071979318001647654) (lf 3825639445) (lf 3825639445)) (lf 6510288981) (lf 16846250171)) (node (node (lf 10268893319) (lf 9371900839435329765406) (lf 10268893319) (lf 10268893319)) (node (lf 1423172670513905692) (lf 8560117987306438590472) (lf 1423172670513905692) (lf 1423172670513905692)) (lf 141302345441441) (lf 3178789)) (node (node (lf 1400995) (lf 112162266251316) (lf 1400995) (lf 1400995)) (node (lf 128106595147973) (lf 9002839860469435924516) (lf 128106595147973) (lf 128106595147973)) (lf 62129453998121) (lf 3408225))) (node (node (node (lf 11208351879) (lf 12482797626) (lf 11208351879) (lf 11208351879)) (node (lf 16040468623) (lf 140752454778892) (lf 16040468623) (lf 16040468623)) (lf 132506252353737) (lf 9445818464107209818288)) (node (node (lf 11879587981) (lf 123151745089564) (lf 11879587981) (lf 11879587981)) (node (lf 134702322458773) (lf 1044957720908464176) (lf 134702322458773) (lf 134702322458773)) (lf 1007709) (lf 141304358772929)) (node (node (lf 101715631349909) (lf 12482723880) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115221553312) (lf 828750302298963988) (lf 106115221553312) (lf 106115221553312)) (lf 1925349) (lf 3326251)) (node (node (lf 1324080283297005574) (lf 139650460008506) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 13893214411) (lf 936849882932035640) (lf 13893214411) (lf 13893214411)) (lf 15906726091) (lf 3162479))) (node (node (node (lf 900803497552822404) (lf 14228414548) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 167133284139057) (lf 122606553661476) (lf 167133284139057) (lf 167133284139057)) (lf 102762974726248130400632852) (lf 134705544077493)) (node (node (lf 12013707411) (lf 14227767324) (lf 12013707411) (lf 12013707411)) (node (lf 31339638497305) (lf 134155384815678) (lf 31339638497305) (lf 31339638497305)) (lf 1728667) (lf 3350935)) (node (node (lf 12550660251) (lf 1144027563506122792) (lf 12550660251) (lf 12550660251)) (node (lf 117111747322053) (lf 1153055654958497812) (lf 117111747322053) (lf 117111747322053)) (lf 7852630117) (lf 3506497)) (node (node (lf 57728185999399) (lf 123158993305676) (lf 57728185999399) (lf 57728185999399)) (lf 130306155323533) (lf 130307497500845) (lf 3506553))))))
set_option maxRecDepth 524288 in
private def p22357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12c5898b1701060fcc61f87db0445303661a8b4f03aa31b45998b4b0afe00e459b8591169218e460687d30de21d5c1f749998376013c2ce81da929715fc1f985ee83ab2d2c1588039166e06ec62481d703aa2d1c2c8804716922c4c190863907e6266461e894b04ce1972637cc35169e2d2c1588039166e06ec2ea85d7169a2ccc63681d5008e099461e4c6d856206ec15c82c916762c5c02580ff03b6158411382ae986b2d2c15880390376166c0eb81db002600a4023804f00962c4c5a38b1718da30d42eb8b33056e2cec1138c5498db2d2c59b8c6b8c5e18e46018b4918d3169c2e54c35969616041f9836b0b3617b43eb86f90f0a0df423b82b7186a2cea633c1e300b22c522d7c6f90e9d107e0af8b1c80c30dbc030841f0b5e0e92632c5d7043d177e30085dd8bba177c2834c638e96200c3b041ed8aee009c0f68577004e1a6c0a582f498a319b434143ef8486087c58985d7048e2d2a121c083043900e61218c51167a0fbc58b82bf0071316e3a6840f900a1d6201ccb430072318c62d840e98c706dc62b4c5b8636315a207c24318b62d3c6288b3d0376318c023840e98c70fbc58b82430072314459e8b13069e09546308b3298b70fbc58b824318a22cf40dd859b03b2075c02382d516262cec0c480f906320d3c14a8c630ed1315e12a8b32988703e414a4039968600e45a7859b048606ec62b831706322cec16a8c4298af090c5978b4318b62ccc6288b3d069e06d41f78b1718ae2c4c0c4825904ae2d3458a85a500b2079c3a58c638de21dc419f4c57848600e45a7859b0376315a62dc24318a22cf45a1834f165e00e45a7859b036a0fbc58b81bb0636316c630c18901060cfc10e8c5f8fb61dc262ec1bb03b1316e5898c57808e0762620c36d009e16741c9440986da013c2ce839480732cbc1218c51167a00e420448e5836a0782388c6f10c0b1d2c0f0403987de090c62481bb0b220764023803905332c4c58b818905322d1a01cc24318922d1c1f78b170b2200e459d81bb03ae07640238b1303121c442c2871d1666020c62d83e90c0a159c2e547db90061d5a38ec5e10c051c465898b470c9e0a665a5832107e6239201cc1b507de2c5c1218c51167a03e433482990ed21bc43c18c49168e0dac2c2803908f20dec34f83a716922d4432b85d08e071d34402876a87df012c1218c51167a06ec1f782df169e103e0ec859108131a7c5a443ef8096090c0dd81d481bf037c58e4321881e13bc20442438376090c120823516962c4c5998c5718822d1c2ce81db18822d1c2ce82431696090458982351666315c04185d70562317458b8c5f16760b3416a8b4f0afe2cf458b80310312020c2eb81b7146228b4517871d0de21d5c111832306420fbc2f780a10fb60fd63dd871087df06241b683e907ea0fbc1c9839709d613543d9848d0e06145c3de853712011c76018818906da1c2c38e877101420d0c1f4839708ee0c2408c4c5f806206241b68083036e0c7c07c82230eae1bc4385871d0142045c1f48477072d317615885d7036e0b4c16f8b3b169e0c7c33482230eb61be43b682969883090458982351666020c1218b4b0bae06dc2c083f31882316c59d831f04461d5c37887d30bdd316e01a836b05a60b5458b8b4f031211e4050837d0e1a31663f9878498830904589803504862d2c1f9858106d608d45998c570106175c0db81bb03b615842cd8b4f0bde1f4c3eb86f10df21d5c3c2822306fa0c5c18f84791676310458b4c578106175c0db81bb002600a402781cf00962d1c58b836b0b020fcc0c480a10e161c3437886f90eae1e14111837d062e0c7c23c8b3b169e315633682ae98a306ec6248b4718a200a4023804b16262c5c62a81d705620b3416d8b3b169e06e407c866908f2062408b8c4f0e3931560258b17008e2c4c014836b0af216442cb859b16922d2c5a783f308f20df43c187850de21be43a5870d18aa2ccc04181890141315612c825704aa2d3458a8b2f0b420164629c1b503cd31466248b47037607540ec82b105b20b3416d8579162e2cec5a780f908f206e4334867b0fda313e3788769189b0a6c625c319168531260dd804f0b3a0762623c7f30e8531162f280990465310e33682af00260772620c0ff055d252e59781fb129530fe38587830142044c1be4c3d84ea03b261dc51709a6151261cc80b0e6530de2d385c8986b19b416a868698672c9c1628b169863015c2d181e2985f1a3c3548c2d86ae1fe43fd877c8a7b149c29f853d0da214042104c2b8fd61e4a2e9c52709b211842a245d18ba615742e84b2983f607bc5944ad9878a0efc25e4ad795b22b5c25e4a4f949e294425e4c298666309e35f86bd0aed302e605819d07af05f401343d187ae12ac1e84c2586da121c2cc8396984713740b74c218f7e1ea640387a68e63144c23e818b0f521fec3984c1f8e5e201c3df4c1d87b60fe224fc4a5093e1b1a60dc227066130661cd8527088e108a60bc6bb0da9305629586990d761b64132833098272cac59a81ff16713046399880b0e45303e29281790d62064c196c6c702e31cec3e3881282cf05c4257816686570cb4282832a981b175c2f54c0b828605ec0ce4c098b1a1722603c17f032d301628f84bf0a1614d2601cb4d169618cc59b4091899614c2046c08d0122141a600c1b70636087a5ffc1b30395) (ReplayFast.packedGroup 6 0xdb42bb85f50b95154e39f8031164e00cc0d983250aa607342a882968aa700c415a8b2688031cfc0188b27006606cc2be8bff039a082c1f88b3c87fb013461243f180622c9c15a82e716750e5e0c18181004d0d0e2ec8b4c856f1bbc006422383020cba0eac6f3001904660da81e103be169402c8b4d04ca2c5207bc36d0143100c1cb403988020ff42834031856e2d3c01880a10052011c027804b16262d1c01c8b1681eb200c3b440398312075401c8b37146228b407a8223068503d623c858506d61dd437c871f0f0a1fbc08b811906f60df433d80f501ee133c1f883ed0cce13ac3dc83ef82b20766380872c81432d440ec80a08533140420541d98aa62c5c0188b3d056e2d3c0ea81bb0b2e07640ed823d059a2ccc59d81b7063e19a407c829b07de1db43f9875a8143154c58b8031167a0adc5a781d500722cdc5a5857f0bda1c3c5a48639053226ac4488895059a074459d866901f21dc43b486f10fa61fb42f8867b07d202823b8c1d518991bee2ea85a10df51c3e2f682b7169e2d2c2bf8031167a00e40dd859103b6172c166859f0b4e2cec5a68c03037219a42ea88930df717ac2ad87d310061f2a2f6c2b7169e2d2c2bf8553162e00c459e81d5037618bc2f68b490b22191c0ed8b4d059a175459d85eb037219a407c8c4f0fa517b615b8b4f162e00c459e81d500722cdc14c82cd167606e433480f916860c641a8829b068230d43b442998b7207544cc82988aa700c459e81d503760b644cc81db0b222d2414cc3d112a617044de4115883e0c52018c2b7169e075401c8b3706aa045458982990062153c2a885530b0a2d1c6248999047a2ccc04182210eb61be43b685ed162e0b4c59d831f052d17b658981d5187e31820ebc5ad0b95028623b8479072e2d1a018c2990b2e04545898039166e0d5415b8b4f03aa06ec0eb87d90bda076c11e82d316662c5c0db8083031200c41a187710eea1ddc37886f90df61d5c3f7870f044202842ac83e90cf611dc23c8b470fbb0db41cb47d9853204545898039166e0d5415b8b4f03aa00a4027804b168e2c5c1b5818908f20d0c3ba86f90f0a0dec1d3869f16922d4432685d083af0a642cb82f9056e06ec59d87d90bda075c02582e28fb306e414c8039166e0d540ea823d18be2cca031c06309790a6661b8999009e0db401c8b3706aa0adc5a78b4b05321f742bf8115162607543ec83e9072e11dc3f882d3167619a433d87ef0df21dd462547f188ee2c5c0c480310686238c3ba86f90e3e0c2c08c47d9986e266401c8b3706aa0adc5a78b4b05321f742bf8115162607546358b3b05a62c5c0c483430eee1bec3ec87f098d700e459b835505321f740ea8c6b0fb21bec6374c6b856e2d3c5a5857f00721fc459b4c3780722cdc15b8b4f16960a643ee857f022a2c4c5a3836b006a0fcc6358379074e31b437d87d90be218bc31c8c03186e2d22636cb47022a2c4c5a582b7169e00e459b835505321f740ea8c6d162e06ec02581db05a62cec637c7771897312c1a04c6b856e2d3c5a5857f00722cdc3c286f90fae1fc663585f08f0f0dac1be867b0f0e1f8c3f84c6d87e600d41b5857f031211e41a1837d18b21dd214cc115189217b40258298822b00e459b835503aa06ec02385ed04762ccc0db87dd03b6045458b82d31676317e18f83ef1887317c1a04c3590061dc208ac0470bda091c15b8b4f16961f742bf823b1666175c0db811508ee11e45a3836d072e0fa42f787d30de21d5c61f83ee822b00e459b8355008e17b412382b7169e2d2c3ee857f04762ccc2eb81b703aa30d410881f716922cbc62185eb0fa61f5c37886f90eae1c7c110800300160c2c08a4c438b5a18bc2e54c35856e2d3c5a5857f0bae00e459b8c6b136317ac13d8c0d0fa91f760ea8039166e16440e88b490422254a2f6c039166e06ec0ec8591169208444a6433f8bae06dc2f642b7856e1f7411e823b162630d419f822713610cfe0ea8039166e0b7c16d82d5162e2cf459d818906aa0cfa4d8cb13169607544cc8b4706420fcc4d84c358b3606ec18b8c4303b6004c62a8c3498870b5461acc4b1675303640287628fbb166c0ea8039166e06ec0eb81d905be0b6c16a8047162e2cf459d8b1303120d54625833f83720cfc3b886f10ed2310a15bc59b03aa00e459b81bb166606dc15b81d703b20b7c16d82d5008e2c5c59e8b3b16260d5418f8c60856f2ccc0db859b03aa00e40dd82b7049e1f7402383ef03b61d6c16f82d50df22c5c59d876d18851f76599859b007206ec18f824f1676011c16a81da856f2ccc2cd81bb056e0c5c18f8b3b05aa315400981da856f091c5898b33036e075401c8b37056e0b7c16d8b17167a0d5463042b7848e2c4c59981b70b36075401c8b370376076c0258b1718c2088e1a88b4283ab06ec1588c0d04460c5c0ea82b703b6004c3ee8b4f186a315411e8b3b063e2cca3eec2b103760adc0ed804b0fb90ade60682230b2e0adc61f8b328bdb020c1f985ec83ab0ac40dd81d70b2e075261fc31b16851f761648b168bdb17b43e986f10eae088237fc6ff0fb930f6401874a981b06dc59982b103760adc2cb823d03ad0ade61a81d518da2d3a111c2b10376088c2cb81db00962c5c16482b7169e314459d4223856226645a3836b03762d2c61a8b4f0afe31bc0ea8c6d166630340ed8029008e)) (q (ReplayFast.packedGroup 6 0x37e01c8b3d00622c9c0d982bd06522ccc11c82371696037c58941638382058a19fc5990d050ca601c8b3d067e0ca4597433f80722cf40188b27057a06cc12d8b15168602141a7831b1886087208cc5d902310c9e0188b2703660c9a0f1c05903660cfc0f1854d0aaa07243c28118867f06cc3a5874d1006201439f87590392153c08c432980622c9c0f881b316860af42f788030e7e0c9e0e485ed038e160c5a780a11695086e25584ad0a79058e07f82d718a90466042822081d7145c24640df8b0600cc0e6873f10061d2c029c031164e095459781f1023100e619f871f05ce2cbc5a183c505560a7c19f803901be2ccc0188b270366014c39f88030e96096437d405380622c9c58b8037186606cc02940df80622c9c58b8037186606cc2f788030e7e014e0e6870f0b0e2d243c48b4e80730b9c5978b43067e00c459381b300a600e411c824516662c4c2f78803043500e65198a2f067e0f1402980eb168e00e459982e7165e2d0c14f8031164e06cc2f788030e7e037c38781631691037e0188b270066037c58940398b2a0c9c19485e10072181a075c05305ce2cbc5a183c505560a7c19f8031164e06cc1b98589007603ac59984830e7e200c2f7c74b0eae17c2241c031164e06cc0e6870f058e2d245a7864f0b16120a20fc031164e06cc30240eb878a0a7c19f825701be1ddc075405385ce2cbc5a183c505520bac174829f067e07040188b2703662d2c2c187110e7e1d0c40187f30e961d5c3eb841f0be22c4c59987b900a62d1c1f98259169a17542f7405386da1f2c11780528f9700c45938487169e0b1c4c747b980622c9c0d98b4b0e221cfc401875705ce2cbc5a1874b0be22ccc11383c48e0315540f3405380622c9c0d9804d004e014c38081e70b1e168c5a4471180622c9c1e282a9053e1c44019841f16251c460188b270b060f14155829f067e06cc5178a33039a1c3c1638b49169e16340b1871109071a1c2e585d1090616ac1e7437d86d60fcc1be441f808a107c09447898b1a1a0a3c2c7db0e7d1816378860504391e0e3dd87888ee330f439f470f80622c9c2be81b3039a072c1f8870e8ed3164c341470f83ea2cba302c085169a097c58a43c585ce2cbc1e281c100622c9c3028b4f0cda315407f8b17186600dc38786828c0b2d0c17582e9078a0cfc0188b27058e1da43028b4911d600c459382c70ee226bc4c6831b166608dc5898189022a2c5a3bbc15f06291dc60188b27058e19cc5178a3306722d4458e86570ba20c5456c84dd02be2d1c2478b1708f226ca302c031164e0b9c59785a303ea17b439f88030c091da638f833e8e5b0114094471f86b62d42302c031164e06cc30247118cae2d42387c031164e06cc2bc858d039a2d2439f85a303ea1c42380c031164e06cc5178a33072a2b645a485a303ea078237dc257169a2c542d286ef80b2079a2f8c31b043e08742aa800903cd0f160188b2703660b445a7858705620b3c58b8037039a1d1c3dd87890e861fcc3eb873f10061d5c19f86fb165e0f140fa8b490dde00c459382d1169e161c1678b17006e28bc51982e905d617441d38ad90be11bee19f825d04aa2d345a186f116650f161678b1700622c9c0d982d1169e161c1588037039a1cfc401874b067e0f1437d85a504b22d3237dc031164e06cc12b8c66878b00c459381b30789100631884008df318c437d46f5873e009a377c031164e161c31786490c9e2d342008b4a867f00c45938b37067e07bc1738b2e8be32d1c1b5847906f50cfe19f85f1166e0cfc1318b4d16861bbc3178c030c6a2d24333c58b03ad0efe04283be8be32ccc2f8873f10061d5c3338085162a099c5a68b430de3176460046ef8be20d443a08c0d04f5199e0188b27187e0efa19fc33f10061cfc2f8c031164e06cc2f68b4f05a217c45a585830392072c6198029007603fc3788b468be30ba40188b27036628bc51985930142071c0e58c330b1215f45a38b4905d60db4026848715b20e52050c59300622c9c014803b006e00cc5a38b1716260db424380a08bdb06cc2c382c703910cfe597833f166d0f165998c3f078910062ea85ea867f1d5c3a58031164e06cc19f81df0aaa16940048059169a2c54110826516650f163ab874b043e08742aa800903c50efe0d9821c867f00c459381b305ce2cbc0f781e08437020c0188b27168606cc10d831b0439086e39f8031164e00cc5a181b3145e28cc3ad86f90eda0cfc597821b039a071c2a885790b0615f42c481ef03e22d2c5a48b47166e2cf432785d10b960efc1e285a9063612f417482971675086e3ad86f90eda0cfc59787590dea1d3439f821b00622c9c019809d080209420b1c58f062a0ba4175816315b212f42d585ce880300c459381b308022d3c2f68bff0a9a07822f6c593056200c45938a2f146607bc0f881f5166e2cf45a4864f0b96174415a85690b5616a459d868705d2154e26a84bc880300c41638b26867f1cfc0188b2700662d0c2008b490b5a154c59d85ed056217c43338b47067e2d2c377858b18a11bce2c585ca867f0dac0188b2700661f4c3c185d7067e0fcc4a5862f06f22d3c1d38c088de3121c097466780622c9c33386ef858e2d3a333c58f056231422f8c2b100622c9c2bc858718a22d3a2f6c5ad037a00c459381b3039a15e42c185870b122d2c5a78b470cda) (q (ReplayFast.packedGroup 6 0xbc2517c28906c126ce34c89af8a56037c35d87770db109fe2648c050cf209fa4c8c141061e0bb417884ad0f9e07a40b68121004d26363998809032213a4363494b82ae00e435249498a4e1b7c06f489386560bbe12a82ed85da12ec17748918a26043409a8326865b0cb40c847f18282135c0b547ef86220d8a3f6c4f109e60cba20fc52d083d08e60c8823906ad16d627984ed0b691f6603e8c228f03149c37087808fa71ea43fb47cf80ee01c401347cb8cf21a92312c6250f711f2604580268f5f202c3d784a68f731a4c34b85768ab315641ab47a790221e8e3f587a28f1f04340ab47898992143c29a478188ca15223bbc61f0dd91dbe26685bb0d5114c6263843f0a611dae22884268ebf12841dd475d8a3211642a14759894605520bec52d02fa016c0cd417d8a5a17c40be817b004d1d5e28783f08caf1dec3bf880b0f8e1ccc3e28657032103ae23780ea8e7b0fc409a87c903221e0439e47538a32116c2a247518a1e132c1f881570e9f1f043a6c7fb0e4d0aee40582ba8e971dec3bf880b0f8e1ccc3e2819109c214d23a1c7f30fdd1cee2968c068e5f14b40f3471f8a56065c28286d28c0b1814399471d8996147c0bc866703211c4635c86b70aed1c3e23986b70ce11c0e29586bb0db11236237848c8e030dfc24446fb972e0d545c646ef88de1222343c7c70f8919a614a87248ccf30440ab46658a56187c36b4657892e14d2327c6250c5215da324c2630655185e14f832a8c2702bc60a841902e6128c0c746078c26185c2bb45b38a4616ca302c80b0f790aee29182ba8be314b42dac149032d16ce29a87bd10160aee399880905750c9e2628469064d15663e287c70efd155e3de853d90162022241c29f05e1107e0a48c0687e3132c29a43c587360f521aec525068a05e40c84353877a0d0e3d388070f1d0ca623484bf08fe3084602432788fe055c192c7a7100e1c9215dc191094a1b1a159c14102d50a763e3873a852b201c397427f8d4a09663e287c70ffd08e6399880b0ef508960a0869905e1079e09e8c0683c3149c61d417d82fa065a0e5c03b0395071628d837f0915045618484d102b103e62da85b30979037e35d80a18d321b4a029c22b0aed00e63ff87c70e5500060008b3716860d440508001166e00e459d8031164e06cc0298b1501be2cbc1338261169a2ccc2ec821f0eb220143b1827904fe081c31781c481bf07bc13c87650fe6045406f405380022cdc0188b270366014c59781ef00b209e463181de80a703e459e8b5103c21fcc1f8805283c302840008b3700622c9c3ad8765077e09e413f8b33040e18bc13181c59692199c60140538142000459b8039167600c459381b30e861db41938207169216b40298039167600c4593858d0b9619345a58583052903e60008b3700722cec0188b270566080c13c853d064d014e5a785870cd2014a050cb4300720c6459d40078b1e2b642e74001968600e459d831900722cec0008b4f0cd200c45938587057606cc0508b3301f22cbc12d8007162a0214112875b0fe61d0c3b6805380a60a6a07cc0a1166600e459d8001169e19a40188b27057606cc14b876f0fc61d443ae80f9162a097c5a685d90b4a0d4a07cc08500b21c0411240a180722cec0008b4f0cd200c459382bb0366095c12a8259162a2cbc5a680590b4a0a5c38181e6800300c459380a1000215e42c1857d16962d2432780f904721c7207cc0a100022d0c01c8b3b00622c9c599832501f22c5412d8b2f038a1d6c3f98114838b2d0c01c8b3b064a107a08ac5510a9a06cc3a7876d03c2071414b40f981f200c459380a1000215f45a48583169602bc194827281f30284000854d168600e459d8031164e06cc12c825d04be2ccc5978b15064a016404281e718b60892050cb4300722cec0188b27036615540038b2f01422d3412c825f16662c54192805903ce1d344028759083d028601c8b3b16860c640188b270366001c597855500722cec2ec8b3304ae2c5402c81e70e9a20143b58559056a0a5a003c25504ba0d0c59940018002167c0038b4d04ba2cbc2d18b490b1a19242e540078aae2d0c01c8b3b00622c9c0d985a5165e095412d8b33162a0c9404282250eb61fcc3b6829d052e0d7407c82b105662c5c08a8b3c80032d0c01c8b3b00622c9c0d980a1169600043e787790ea61d7c0038b3304ae095458a86ef165d00065a180391676000440287410ed60c6401c8b3b00622c9c15a829583660a54029c0050399001e0d9832518c900065a8874d000e2d2432b858d00622c9c0d985cb0b5a2cbc0f380010789001e3a680a1169600c459381b300a62cf41e28007007600dc2ad8b47162e19942cc82dd090e1a1a029cb4300722cec0188b2703660acc029820b16660c9463287850391028605083c580722cec0188b27056a2d0c18c81b3039a1cfc401874b0eae087c1e28b33165e095c3778b1486a7079c004822481bf06cc3a1874f039600040ef4039968600e459e80df166e0d4c01c8b3d00622c9c06f8b370406120c2f7c2790a7b30343a0448380722cf40188b2701be2cdc10182bd064d0f1612a841f1665037e1ae83c51686037c01c8b3d053e120c1a7898c890700e459e8031057a2c9a1e2c3c506bb2c741ae8b50878b2d0c01c8b3d01be0d3c0188b27129226440f8831b18ae2cba194c64f0ccd) (ReplayFast.packedGroup 6 0xeda64bc6990db1324e3478c92992b0c0c0ab84a50d49324e30686c499232d1c33c8b16991f1a541518472991b13a43634c8b870e0f3a644c3030cf2043c4a547df89a61f7a643c68f0d89321600f812898bf051462f475d8eba11ea641c4a30d3e0562640c6b118ff1a3c3634c358ce630d263ec39b084531ee1f1840698f3010c1c84c778b26180a3eac14b0fa931d6063842498e7031c0784c71826a05d40c74c6f8c421092636cc2108f531ae287853502ea1ef461c818e98cf155c29a4c658f521efc29a479b86ea11f41fb879b0f55318623e87a90f7e14ca1a1c51106ea0d0c23e4c5f8542040262dc5990725315e3e9847a8d130e6420c46858d1215843424c5587b610523fdc14302011bf628a810d0f1e0dd43fd455b8dfa156a628c6990da5313e2c78392989b18c42094bff8e9a1ecc2688bff0f1d30c651883ce982b30c43504c0f8f66303c60a83730ce612420eec59d03b930c625083b4982b16ec3554c0f8f221ecc2dd83b5181712843544b2987b6104a405c50f0f01201e14f82ec900b01341c947eb8fd6027a401c3df08451fee192847c8ff3183420947f38b1e0e3a3f5c00d0e1907560ea87068fc700fc021848a8fbf145c2a147d5828a009a0bec14902f91d4628f87508e97147c3a546578a3e195a3c3c5850f0d06de0db8c608fa314b4605473188d21cc23e6c17918290ca628583288f770d2c607476b8a521daa0e5c58903951e2628f8788880315ec200437d8b020df23dbc1f9165114e61008c30848706dc12141df836e31920c9c525032506d60da81de852f147c29c41b983720a5a14dc1b9053508860db8220843b06dc10e421f836e087a1bcc36b06f10dee1b5837a890311a424041c9836607220e6c1b303991056290841488ff11a423f447b88d211ea29bc51f0a6d1b1e29186c6831f14940c746c98a461b22362c5230d89106e290841a8833148420c44138a42104a20bc521082d071e0d981c6801b1fcc00641d5900a07523b9c8050ee51d0640287408f6b20143ea479b8fd61e6a3aac7eb0ea9129e3fd84a681f71fec07d47b38ff61fe238cc8070e311bde40386f68f33201c3cc471b90161c6a38bc80b0e2d1de63bc87d08f171de43c547098f761c22390c7e30e410ade40182b68f63200c3ef471590061c522adc7cd0ab513ae3db84ea8e371ecc27547198f6a13aa253c7b1094d03ee38d80fa8e2f1c5c07d46f78e3203ea006c6f70019305e3478b1d8d6205e458e4b278b4607960da81e48a63147c29841918a4a06423c0c4cb0a67147c299470189aa146c38046cb8a461b2a3a9c5270ea519c60d78780823306dc08c44758a56305a0eec1bb03b9076e0dd81da871f0db41c7439586da0e52239c4730ce1040623a81008a93149c2a445478a4e151a2a2c5270a89150e2938542892311bc248448b88de122a247c46f091d0f9e1b883e687230db41c8439386da0e4a211c5290845152e293854a874b0dbc1d24233837e08ca212c529084910862948420884f14a421344298a5210a236cc52b0db11b4629586d08dab14ac36a403180622c9a157c1c1055d066e296819a832b14b40ca41978a5a065a0ccc52d03311b4e29586d28daf14ac36b445389b2114a387c6930e1d31160df8c44833b14b40ce474f873a12f2048c4cb0a3e05643a780908e3b04d438e4c0383d616da3e3c58d0d0215a42e547c5821e300a244c5c109111e4e294839b09791d761b983ce88a7149c28c84530a891d5e293875c8e4f14ac35d86d286870d0c1da43f18a3e0fc43e287c10f8e1fec3ff872718651cae28f87568d4f1f4c355448988de01b4268830b189a129425081590e521cac3f587c70f261ffc1dc86ab06e619cc24440bd8fa61a9a05bc0b7017a009a3f6c29f0fd930ce268830b00da170461945358a3e14d2626c46f09a20c2c2e08c4b0d52128c3fe87ff0fd61f1c3c9872b0772054c1b981030915312e268830b00da1704624c159007300e435447f1861e04943f84c3f8a4a04d40c84c3b88662cca61bc43f0c7d30d6081848c8e67125c39947918ff61e42619cbff02b1309635487f51013202c29188090d8d308e295861f0da91db63f9876c9833096435445b38a1e1ac40bb834b0b66125c24a832c982704f46094c1589921ac41a585b2814314b40504c138a5a13cc0cb4c0d8152009a23ec46908f9301e0858513180719e41934c018a4e11942a1477d8a26043419342398a4a08e2399c52506ae1dec3be880b0ff61ccc3fc819117ff12943544b6b860e0d5a5a4cb4916d52cce1cc83ba931b0d2434783070a4a04d42688b3313191bf600687bb0df92dbe28781750e7b149439e4b55826a055a5a8c68b05e1037e29580de969f137403e80f301e2022c0568049008a0f3c25c8168969b2dbc0af8bd29697031c60c4b4983122d525a1cb430ff91e76405879c82b7169c316415382b6125c0a941e78a4e06840f34b4788d2130c08986790a2611fa380c46f0e01071623781c4968718fc3f4c7eb0fd12cf614f82248ab3147c2ac4b3b829205fc59bc52d018606723c7c4c50f1d08565e3821518252cce405877b0fea1c8c1ab86a9042605622acc5590f1108961878224965f1ac458ec34b065b148c196494b89a2252a58bc7d30d492c5658982e30cfa19fc2bb4b13824e047c0134ad98b760eea518c4b9096e)))) (q (q (ReplayFast.packedGroup 6 0x12d425480e3069a0a3406a8a49147a021413c87610fb6087418d8a4e82cb14ac29386e314bd038e29485270a5a06c40b2807d01ca038c5268a5514920d544b389650866258a199c241148e13e427b87bb0666349c52547bb943a12d425482d3059a28fc0b68979149909062bf84f909ee149c1208a870f762b7406d8a9306662b3c18f895a95bb09043dd8a870afe2b7406d8a9295bb14a427c84f706662b3c18f895901c202ac56e8957885e255a549ca27096a12a416982cd15a605b453a897982a222aa3ddc57f0a522a4c6968d3112f21a3c3dd8d2901c202ac068895714d210bc4ac49798a5214ac4bf80e10156034469789789a6314a4296890d01c202ac068890b1a5f10bc5344d2d8a4e2612695c4c9052d335625f8cd49a5313e427b829f06652a4e5438085048e2a4c1a6840f04f2175c3b087db043a0c6c57d4a938a56149c373896b06a22c02543c57f0a52149c07080ab158e26144be842f12ed2a0e11a8ac10482291a11ac23504762922520c4b1096612d42548a4e881f103c13c457f83a2290411d824704822a0c5498a851a522a241aa857f152a2a1c317863918d22a42543ca8515120d542eb8d2a8aff175c319827b0ec21d8c3ed87b5043e0c7c54382d5153215fc2f54d2b84f61d843ed821f06362a2a694ca8309f213dc1668a870666349e18f895e806700cc0e34adf95be2bc456982071549349626d854695bf349456f820b1545349610182111555348e103820d1669103e20782209a4301642d18c6384fa318c0f24d1f82160bfc3a84bb589b606ac3a94b2b89b606b40b54b23834617c2590c28703520d7a4f7c43d13dd27c6218843513e127be21b843f13dd18662ed8600872b18641d0842080870f1c2c78043072923de26382968df315ec37c46058926128c299860503212386021858f078e0e4a46ec0db01ca101a443c8f70b7a237243dc8e10b7623720fac1f5040e07ec1098b2083eb21ec10681f5165521ee5da8b22807f00fc03f400f801e006c09540ad8042005c0564877830a141a437c59718b921b6437887710e210f44364877887e10e443b486f910e21bc21a887a995732ac0c74bb584022ed260cc4c90b7a306429a4d1d8b7a02f268dc51709a6151a68cc4c90a69345e28685329a2b143421e85329a27012c027848a9a2313440ab4d0f89ca104a686c66d0ed134263778d090919342e24686ef01fe342602681289a0f13c4279833087af089c12541c587ca009a0a3c4d50389011602280490915050e0a180b70286066c0cc814707ad1ee63dc86d69a0b02e405f80268c4b1b4c31286d49a07132c29a4c838b861de43a441978346320a0bdc135145d03061d180c10845050e0bd8143032d31962858c649a03118c07947fb82f61fea67fc42f07b6105a67ec673129532462618c90989b089c19547f988760f6c1cc87f88f3710ec1ed8c4d0f3533d628c8cf499f7113c2a448c389861334461471f8dbe1c7a641c0c303351c7e6418547095a12bc38f4c8389e613c464186d299f31364230854a817b130c05e847e99ef05d461f4cf588b61522679c4d908be152a58bcb1708f533c61f38506972b1ae436c43c989920f225c1c1350cce30fa465c04d0fb916ae26f85348793130c26888ca87830f241e084bc8b5316ac2d484bc8573142c23f42b5856a0ae45c142b5856a2e52677c6790a223272676c37508f92e2626887b30e9a1aa42528156856b0ad45c44b83858e2e0a675c44d0a9133a6113824899cf1d340ab4ce58cf2233a671c5d50c6626c2207c40f0ec530860858750965f1a3c09a8175165d04c66108b46825b04c4009812c945f04343a84893861a28ba41fc2f906c100be4ca81af005d1dce18688928e0f13043cd40fb82160c0c3a8402f805e03ea313c0cd085103ee4ca81a3123500be31388e7134a22c44d48135021a144c23481750a4a2dbc39587510f7a1efc3e08c39052a1ea43a6818f031611fc23e815501020b041b5802f00aa20fc185869d0f5e0ea403787050e0e0adc3b980fb06320d02670c33b1325337e22686210cc1337634c866499b713bc2a1427f860609fa221c443084933662cd868099af1b7433244758dba187c23a4cd58a1614ca669c6051809334631586d6999f07a40134483895e12b42414ccd8d1e1a92449c29f11260d8265fc29f0d760cba64dc30b0b7a1aaa4d0c231066122be38886d2915b05e464d46278c4e22b426589a08c4f131425f88ae8c47189c3118576902316ec266868f0a460f6c1cc860d08261e843d18cbf1022138c3624ccb82ea06421d2c3a509791f4e23d87d30d4132fe3d98791094e1aa41dd813305f232fa664c415031d331e23c83bc998b16346048cc38ad21a0a60fcc1f0a6933063ff86870a6919ae3358682997f019c0b74cbd8736108265dc5bd06021aaa65cc3db0e350e460248390996f12ec0b54cb58a06102a659c3991651318628584bf08720dd46304c6598ca11fa658c3950b2a102a657c44307be31ba656c6210ed5200e0578802995718142994ca9855611ca653c59d0fb932963d187c2882b128c20a4ca3885e2ca2353c6a708fd328630486d8993f0dcc33986ee86a70dd4288835308f9327658b847e99370d2c61f4c9980920e4a3d3c4130f4e1b12641c4bb032d1d661de83bb08f21d621dbc4cf0ce612441b983bd1906) (q (ReplayFast.packedGroup 6 0x16618d8afc800b10040028ac9146a01640678a6a80b310040f18abb00922be43b0831b0fb60efa002c57d03921cfc3a087db0ec601645128005143e0efc18d8a2a800b001431d80d300010016002827a80b315f40e487410ec6012406e80cf0afa07243a0876304fa18ec5638a6903c62ae2024c5db0a5214ac2d880870c59002e001815b0562002c11f8a5b0802295c2be81c90e7e30f401dc03b04c6291201dc5a303ca01641328a3c8017000c042827502b6038c158825300161d043b182b104fa002c39f8c3d005200de51c80db152900a631785290a56178c131862d04ca167c2d380090c7229b411d8abc80132aec11d8a6a800b0d4451540038562056c0428165046a000c11f8005001209f43198a36801706cc0e581c7039217b401b857d0b0606d2004c0dd0011001611f82b1046a0014004c27d0c6e18cc5844005856200b40e387470e1208fc11a8005074e034c13e806f0c660154536400581560222001c2b102b602140b2823504ea038c12580050e7e1d1c3ed87830e12000c01485890076002c0248009075e03dc1ff808881ef2b1c3788af680130de41f4808904fa01bc31b8009158e176411040898a52149c23380878c5e09f2024c067096212a41d383cf01c2034c037805514c1002e014803b0b1217a411a8049074e097c005404984fa02ac29485270c5e18dc2338ac7146604640678a68801700a41d3837b06f211a4288851d0016176410f82210112021c13e863707f61e5c191871a8017289456483cb0439000e00282b10092100c2ca8393074e045c12f8002800b0ac40e380050391000e2ca804908060e4c12b85d901ee0ac4293852d0e7e1d143ed87210442000c0058237024a09e413e834d0c6e06c454888e1078628ca08bc2b1074e097c12b85d9005a045c3c281c684bf15f431a85a11906072208bc3a7056200b40e387470e921c243bc81170afa18d42d085c2822f045c12bcac907860876563863704f9045e1d38221001201ba014cac50de22bd2005c049080603dc1c98477001628941e38ac88017087c110800b022e0ce413c40058b0e15f42c485510a9e15e41588029000600140168037043a08843ad876d04ae29e458282d715d20c7c14d425788060e4c11b83fd161a238451d423794420f1c53d423583661d943b08c470fb6072c0e381c9000600b401b85790a9e15f42c38583036a08fc110821d958a29cc5658403090e232a0dac57f16150596042815b05620594317821d0eca311c0e381b503910876295852704f6297c1a686e6836b161c52e857d14ae1624529802d006e28742bd8a3e810b12c425984b5095206d410e8085046e293a042c2b102b6087411a873f0fb606d41998ac3010a078c533825f15f9021612b80850442175c520824515f50cce11a873f0fb630f42a685d902320884004833304af299c12d8ab6843b2b540dac4f909ee306c0ad82b1043a169411b82350e7e30f412a8257148a28f402c81b48b4b08740ad82b1149208fc570858303921cfc61e8611156623940da85a500b22b8c1328a648c230ac411f8ae10b0607243a486ff04c62b8c57085d50a5214ac2f5898b0c1a25f210ec15b01c60ac43088a4904962b0418d86470e7e30f43ed86f115c6087c10e8555001202140f28a6504ce2aca323c1b3096212cc25a84a90396071c2f68ad7006e2b9420183fd14e908d60d981cb038e072401680370afa161c2c182350afe09145298a1d147e15ec52e46118a5614b4140854d063616be4aa8907069225822bfca3714fa2c3c581857b890e010a2a6c285050214ac29386e9159908ee02c81e4846b2c2c1228a5682b7038c52182350476056c557854d05062a8a2a6c40104ea092a200c5a70a5214ac2ed86430c59056e550852909f213dc2958aa702b62a8c1428331063625844ac860d12b9056e304827502b609ba1d9c30f02dd0cce2d281e48477038c11d8a4284c317dc2bb423b955614a42588527095229fc05580e101b62aa41ea8a23076625cc4b8842f12dd08d60718a43047e08dc5568aa3045608d411d8351154d08ee11f8aad155608dc551863904f61d943b185af0f6a08ec2008aae847709941318a63153e01645934235846a2a7c1318261155e2a9c53185d50c660d4413d8ab10ec21ec411d861108222aa432a852b0a4e1b8a11dc54d136108d6294852b0476298c11a8aaf0b4e18b43238ab0846b18cc2d28234847709945538aaf06a218cc2d2827b0eca16bc0f28057019e288a11ac05918c5056e0688a7e81c712cc29584b50afe038c11e823b046a0ccc0ad857b14b6098c528835112da183e18682f48af714ac294897f14b21754319857b148a09845288a3d063210445258a5501ca1eea2bdc5a50c1e1f842d788e482b7038c11d8235047a296419989110a5a08ac4ab8a5f1216056c52b857b0c72192c489415b8a5214ac2968655122618cc0ad8a5a921714a4296890d09ea13b4485457b94b6295c2bd8a51068e338a4abc4b1096612d42548956922312c4259852b0a4e12d429684a9130e24444abc34b149d0cce07185270666089c4ad433381c608ec11e857f044e0cca485ca55081610bc4854333866603943dd852b12c214b448384b3096a29441a48955061a0bc2199c52912b213d42768a550816255a120c1750a1e062a071c2410666291c2bf84b10966) (ReplayFast.packedGroup 6 0x109a153c44f0a8a12ac25784230a06065214dc51119d909fe0fd8d2084fb134464d427b89820d4a132c4c10685097e1058d2284af11b437b424388da1c5a11dc4d1118508de1868482846b00d41be405789a6015a110c1a70e3d087e358834718fd0876153870e83eb0c440a08b2a838b109c21283a3038907ce298843f0f861fa432041f18dba0d820f7c6970d261c4430386d483db11bc2a941e588660e6420941e38df60d3c1a88b8a83bf214433c88808397134c28b86ee83930dc41b7844f018e108a0e3c36d06e2146422d8404836f0db41b7856b0ac6136423085cb0799045e22b8116836b0db42b8856309ae122c37781250d0506ce360850681ef07d407b87b7176e0814598416585020d820afc6c702b712940c841198a5611c41b780e38d32038a08bc36d06de01f426e83ce81ef07d459c8bbb03e62f1a071c1410979034e1848d1081371a3c13f408981760f942114085873214542678375021a11f41a187a50f3a1e6a02cc6090b72196a02bc5170915012626f84e90e79011e172859305c219b434040438c3618542bb4033808e21ba016c179187d000e1418002801716b401940098452009a001c00b061a002c001800915be034c2d6802d06c20d7c01980db04a500ce32686f2805b00b40198aa30412289a019c20f0406288a016cad3154a0814514400983a2073c0dd84f709f2002c60d84b3096a0164178836103d60a8c15080850066002427b84f90016306c0e781d100b212cc25a82f105460a84169836100660ac41a6802d03d60d7c0dd80030a56149c02185770bea1b8a021c5290a5615bc02485cb0c5a010a024c64d0c8a010e02480d504dd002629585270dc6010c2bb852b0a4e14b44308881105e2264004888c808713dc27a86150bcd00ce0dd852b0a4e14b4115822903da21844178899111a16cc413402d83762b5453a802d15822a0c11582290312209c0f6402d863606dc524824715c2310c0ef400b8016149c29580888017002c18780328053057c0d8400b8066000c005830700522baa005c4b1096a14b4254802d105620b4005816d0236026c0f480bf00c9002e296882d105613e40ae8c5f001500b60018029005a015c0718003096612d407b81c105422bac17a8203041e07a45538a2b010a0b54169809b0086218c57f8a7708f22bd207bc4b30a56149c25a84a905e606f40f480f702da046c04d882310b221ac2d9886481ef12d425982f303d206f427c852b0a4e13b4254815d18be026c42c886b10ca1f341b6850b0916218a071c02915a9015e56a8aeb04222be2016c2271a5100a627c84f71836149c296802900ae0c3c0d8802c81bb08a466740298a5a24cc07b852b0a4e14b4014834b10ae037400184b3096a12a417a82f103d20a8404d8a851512080c53f808505a605ac071409b89f213d429384b50a5a12a40d8800b02da048401382290172028c04d400b89f213d400540f78a5627b2005c0db0015038e1a588ef139e22f40868a7081bb14ac296885910d60d2c41640d381a62b4c55181f11565034e0698a9f04062ad2069c1f703de2a92044c6e71539021e09a8c488107046c62f4059896612d4307404980b2012451a40598426083c57840498422084c51440338a4e14b40d8400585be317a001c005069a000c04e82b1096612d414080330492012456a8ac1061a0c6c0db82f105a629d2024c003013a001414084f709f2306c0198249049e01640e881cf03760d3425984b5061a020c05c80bf009215bc01382a105e1020e13c87610fb62b0c5758083081e090c2ec831f15fa2b9c20082d515f21a7c57f40598a5214ac134826f0bb616c43168645006f0c341b0403380b20014140834d00060ac40438ad500660b6401b408780b200141408003010e2b541a682b100672a9c2f78032810f0164001808705a600de01b8a76810f12cc25a82f0810b13b425482d305aa123202cc229045613dc27c800518360a04001809d010a01641294085800a0a041868361045606fc259852b0a4e12d4296808710520212043c087000a0a041868361045606fc259852b0a4e12d41a5883d0109021e002828109ee13e460d830d06c208ac0df84b30a56149c25a8831010b0bc417a82a303d615dc2fd86e280b306fc00281cf03a20c34024c4b3096a14b402c808510520122042c4b30a5612d41a5883d0091016625984b51062012617882a1054607b2002c4f909ee012460d800480930124580405786a20d3c56940498a56149c373403b84c60bda01bc18911c500a61878028805b2a141a88a8a80531b9c0d88a9c801703543e782290135002628587cc800b14ac29685af0a5614b40028909069625b2002c52b0a5a0d141a389168007056c07182b1010a09d40018005005a071c39f8741187a1f6c3b180090016094c52d84010076295a005c0e302b602140018005056200b40e3873f187a1f6c3a08763001208fc295852704f209f41a6862f00521bac588400984ea06cc1258249001600dc02480570bb61004294852b04fa18bc316859f001214e431d8ab901c22a0202bc40100ce14a42588527095209f405580d101a60f5454789ef13e225ea024cabf00ae07942aa8059043d00de01b826704f20d4457e40378092021c537400b95860d4413c40058006021413a815b01c60ac4005824b0492001401b4087877e))) (q (ReplayFast.packedGroup 6 0xd343fe89c70e8a05ac3fe89c70a2e174c68d86db139226f434c87030c1220242dd81e10856145c26983e90d5615743f380eb0dde1ccc02683510d262e7a3fec82d067a1ff2355c5bb099a1ecc35584a10edd1ff60b5834d0e8a1d7434c87030c12240c0b5851709a6078417e83e90ba623e42dd855d01d61bbc620804d0d262ebc1638b868abb16ec339855d079630243fe8b9f0fd20d44399482d867a2402415c43111f905ae0b58829866e117e4758393867226da19bc337067a23c20b5c45f02d614bc1a68393067a1f8637e87e090470d343f0c6e7139a1f4e1a48ba28dfb14bc1df4393872623aa1dfc34d13650e4e0b586850cf21f4a0b5c45f077e1a140b584c307261f844de88b9061204d437e478d88ca1b6c2a543af88761e320b5c3bf0d0a0e4c19e89c7137a136c1d789c90b7610ec1ba84c307d205040b58765020605a42e88c79174d20261838952875f0cf426d898f08ca0f042a2439391f223ac48082fd0cf20e4c1d78bb30d1e240c36d8904877f117c1df812d10110c5618a8b9a90130d343f088eb11720434184831516bd1f861a787b5867a22721dfc3bf08bf270c19e88fe877f130c34283bf0f6a19e44a9830708be272413b85bd0a5a273434c87030c1218ac4e084310c7e1f943f3879d0f66302c594445f89ba117c2a2898f0783089c68343bf952e2a645d984dd02820efc4e389530fc2273436d869913921e4c2de89c1175e10c41e08baa877f2a5c5d9833d1202238c3f089050db61a6448187030f26182447e8431077d1f861a48ba08fa70d3429787d317651f762178c548fb70c1c17e89528fa726cc37347cf86021e123e5c3db13c91e0e1ba8782892f0d2424b478d8a220dd42dd878c8f07130c288847a892f1a3c1ab84970f051ed63da89c68e9f1a6c3a747c58d321c0a3ddc2770b7a0c1c28e438f8b2a0e3a3c6c4cd0f191ede61583b48def0a4437b47b58cf2283a3d8c4c30fa51e6e08182e48f2f1a643a4478d88f61eac3d48c2b0fee30523c2c5bd07951e0e61686a48bcb17941f34779893a1c623b6c37300ce1db23bbc4d301d51c2638489c88edb13641cd8447079d1bd61b786f487570eac25347658a2216ec67682650f5212843fb876e8ec7134c02286548ec31824594475d8db6037a355c7b30f221aac64f83b48eb70dd44ec46d58612134434783490da91d2636d86648cbb188432e421b8db618742268ceb0436150a3a3c4990e31030622780c08e8b346c0f084650dc91d0613b85bd0a391cfe23180ec8e7b1b4c3bb86d88e6716ec21d863e8e4f0f6c3ce871b09322ca22d3c61d0b4d1c862b285730d051c7e03681588abb157466142c5858a2efa38bc5630ae21a0a384c6791421159e2ae8566836715c42b78371036517262b1856b0b910fce5f68b5907e62f9237fc5d117511bee2618c9c8c9710a432584228def01f4680404f809e329a378c2d90dd3012c0ed46d58d4a1fd461c853d191a30fa157c55f0ac21b0207fc0ff055d1a8e2e88b988d3f31040e546938c8233140e5465589a603ac62d80568c8f06ec0df82488aff1b7c2bf85468c830f0c627463b83d20bda31cc59703b517862f086008acf159c3004637895a12bc1784635826a252a308c1350c2118562af856d0d0517b62f687688c231a3c4a5460f8dbe31422d7c5af116e0c04454460785da0bd40a282ae8b4b17b42d242338d321b5a047c52b188a023c28386b9046517be33685788bdb15842b686008bcf0a041af45e385e61f3a2ecc42f1a2d175e06380ee8b970a4c36e8366845b08b419845c38b36076a2d7c3030616253a2d3c451084916962c986808b47089c13745a18d1e13da294c4510c4231d20f6c529073607b22cfc22704d5032e065802683df07bc33245898bea15da06ec27101ba09ba2c3c6dd19b9160e26485350f821ecc3a68c94873b1a6c1ce8c028aff12b4393457d873602222bdc43906ea31b429945798b361a0a2aac32b05ce09aa2a9c619172a18021a7c303069d15462e083bc8a9f06ec170454d8a1a340a0b5c2f905fa05bc0b589c3078f019c08183c689ef04d458e43af8cf20eba1a7c34f094a13da1e2c4d9088e0f1229ccb970a822f7a296c34906ae125c617451d82f20d14399823889f309dc4a644f5826a1a3c27a84ed987214f4276423982f20d1411c44f78a221f1227ac30909a21fd439186a50592034a1abc68f06920d5c11c877b09d22022276c34918fe13a461f44b5868a04d40168c11022912ce61c853d032613a463f44b189a20c24354408789a2021a254c3db07320d4a243c61f04e1120e4dd867913cd11b644385c110f5028e05180a7004d0e7e05f81e9073d04ee152813a88232f345ae841117a1103e2af85670b9d04ee09d8100827f12b465b4065827e0192179c1c1037a0bca1cfc39f00c90f561ea83cf0b1e1f72200c4c30f950ffe23485110e310ff6261867919de1a9408187f702d21ea425c875c876705041d943cb8d46125435543c7887616ec13d43af8a22130c1d743bf8cf2130c13b85bd168632ea1d7c5bb06ea315c3554393899a14441ba8679162d0df6063837b889631f21a9c68f0d6218343d3434f89a2043c677434387320f6c234851106ea0ed43c6879d0e36104c3568ca08667066c0cc84af09e61512191c14903350c7e227831b0956151218dc0c70c56) (q (ReplayFast.packedGroup 6 0x23c46088f30a1e132429a87c10f661efc14a84d70fe205044dd896b060212d44f085c10d521a3c4f687fd0bc70cec4e844b580fa05a40818241013a178a148c5fd0522094a05dc0bb18dd0c7e2ca85930ddd023e075808f13d212d43998cf50db6114c22d851913c227ac2dd831f0dfe10d44f2473381d627b434780eb011e27a425a845313c204d4625896a896b03ac39e80eb011e27a44f188f30eb6279c086873313d614540ba84d1026a1e3c25a87230e4a278461c829508c2063c0c580af013a03bc14189948eb703ac04789e903c2134c28b846113c212244b5473381d6023c4f489e311e604d423281e113ce0434399873d0f1d1cce28a81750e461c9461c8295031e062c057809d01de0a444ca46f787b21c6a047c52f011e1bb407589eb0e66278c3ad87d313a216cc4f686990dae18ac4f28437175a115c37b89e0811f03ac39989e30eb605d409a872b0f7a30e40c780af0eca27442d9808f13d91cce075875b0e6627443e587d38a5e1bb407580df13da1a3c39e89eb0a1e30644b547cb81d61ccc4e887658eb604d429780eb0ffa1b9c4f6868f05162e4c39e872b0f821d343d984d102b21aa4109896a811f0eb427884fd0a0a023a3adc0eb11e51cf6185896a8e6715343e0874d0f661ef461c87bf0a1a14bc09a80eb0a4a05e43e6818f13da1a64057873d0d5a140439986ed15361b5c38d862b0f951cce28685a713ca25ac21783db18661c644f084631519023e30f845d051609bc07780ab011d1c7637686f78ba22ec42dd85c112d1178e37b8994827f0c3c0a08167027e178a33ec45706fe101a32cc67d191d1476186835e896b10ec3b2437b91fe23e41ba88fa866b274c3ad89d483c716ac63f413b830204ea075c1e306921b0c075834d0e3a147417c8307061220e441d88ab096a136c15983b30242046c1bd895f053e2e8c1768b8d0dca017432c8397004e151411784f106691c761aa851d83c603ac28e830f06922e5a28ec1e30a3a305c19c81351139147625a81e301d6147409a84d10daa263427686730e462d5408188e30f1e1ddc4c0451d917e0a7c62688b0896b078c1a486c3069a1b9c5d143bf9962101a0f1c1e3060e0efc1bdc33911c5078e1df84b5077e0d14075837b077e078c38e851d047204d434c87490fa51c7634c83bf03c61d2419c88e304ee240a1dfc3bf06120c1c4c580eb10de22aa1dfc1e301d61c7439980eb167a0c3c5ce86db077d1f4e46a85bd11551c7607587d3053e078c38e86990e0618243ae80eb053e313431589ab09f222c44a6899f0b7a1f944cd845308b620b44cb47e5886218fc3f287e70f3a1ecc59484a1096113e627c89aa8fa7277c34c81e30e920efe4ee83bf13ba22a44ea845308b61f4c4e9883113ad22a64548283132522a64ee895f0b7a2e442e885d308c213bc5c78b4b0862275a1dfc27712bd078e0f18a19077e276c19c81e312010dee1878b9683c703ac1a6837b061e078c3738b9d110f0c1c4c544b5867224120f1c4b5067203ac59e830f069a257c1838b9d0dda078c1428992896b12d443dc30711c521be59e895e896b03ac187886f167a23c21bdc0eb096a0dec19c873393be0a7c38ecc4d13590dee1a6869906f60c2438e437b8d320d341bd871d867226bc45f437b8d321e243e0874d0f661ef461c87bf0a1e05d4264834d026a28bc3a8835d031e040c05789af026a045434c852513b21ccc27886ad0a02257c03689d3028e13541bd89d5091a275c33983db0d4a126c38c44b5896a0efc48244b5896a23c41a2889d11fe334c01644b5896a040c44e88f106120d1438e486f868a2e5a25ac8f1068a2274471802d096a30e403687bd11f21534435c14711f52196282885890c7158c01348598d321cf2411c67d08e51ff635d83ac8fef040c5c442b3861e0aca3e9c519063d1b461c387e3008a344c028421b8436187422684ef09e2108425b86d08f6b10b465944018c9e325a0b5c29f197e0cac0df839681d710040b580eb1045012626483490d1e04d427680490f7a1ff419640eb81d610044df816b069a14643e987b511711f4e20080eb137e0d340b5885913862734184813509da1c8c3c788ea880305ac1a684010dce1f4c0b587f68f6b136c69287b50a8921660f08d1b0f6b1164372440182d610045da87b509ea1fde19e890488030d340b5874505fa03ac4fe8a030d1e10043fb87a9168e23ea42bc37f09aa1bd403983ce907b0cac113898e82d705ac41e83bf08bd20f60b5845f02d603ac4df84530d321d74381845b107a18ac4e0483d937a2724418c5bb105b10d437f438988c2078218ac389039505ae19b8699062a05aa3fec4e10a691206342850109e219ac1c4859308090eb630f8c96862b0cdc18a8bb509010c561d6848108a62024342845b0ffa16ec28c862f05fa0d3437f8435062a19e418f8a049013116c0f047fd867a23e2240c0eb067a23ea1d6c0eb075a2ed43fe43ad85fa03ac3fe84530a32116c0f085490d0a08ec36d8a1111aa27e40878b550e4a07643d488010e122eac24083ad07951ff63ae8a008c771a6431d47e18c56325a37ec30916a903ae37e80eb08bd1cce1a6873c867f122c19f848c8dfb03ac19b469388c6198a2aec227049905ae1a689ae81d70d34075852f0fc20cf4075852f069a05ac37387d3120905ae37e80eb82d6) (ReplayFast.packedGroup 6 0x19cc685497b834a25e23e8c0b70fa11e9617d8c2082b70d240ad444789b2111c66d8cbc85371e9414d45f18be2141464b497981860c8a4b9c31112e31a6417a496f844e1fd4068826e92db043423e49698362001a09bc34916dd015602a813702a91e963d2879d0f692596146896383460d7a353c5130d4d1b4609386d0922309d41af418b8a2604340c54857835a136c18981251222059a41fc1d10aed05fe113817e87070a1c1b240fd8152140c2798457028e19f408e80fd054e029442b8b128153140c2798457070602a420346e9907e2d522cdc59b0dd125860e081bd05d905fe0bf86bb0661257628d837f0809256e06686d90a02141421484b903391bee33c83030df5253e14f8807129e0caa4acc1030eed255e4ab892487ef0fdc31883b492af19e449e40e38a56038a163c1bd037e09b2162c2c705920b12116c027072e08b24aac19f0e5d0bbe1ad82ee929f09541af494b8dc233ca32bc30d0bcd096e12d84ad05e90ebe18383ae843f1324633821e893f1dec24f86570a7a125464645f98bf215da489c7e3078d244628b87e30ca924360a48b36921710bc68b88110f79242619c89948a97136c2a543218bfa0c82472c339132523860a48c970fb314140ce46f588c213642a143cf88ca1b842a54195835a3492091c44f0329047603e84dd0a360dfc0a3845702460f3c08e86f5014a31ea04ac01101291bce07e81848c7305043ec45678ace1bca04ac0950c711f660d487d8919714544ff48c38a1e090414a87bf0a6d22f60ba84c90a1e32aa45bc4c918d50e960d285d28417082c1d24259899216ec29882590d41218e0dd886303b522be12d835e915302a407946e985be1ba2037c055005601ba453cb130eed21be26784a3029f053c1dd46d189aa1b42159c103056520c636f8d1a905b020404f405d80ba01fa1d2cb81170a08445c3420b8416081c1018b9884172e441058b8a81f303e41d248118a42143465c42c396fe2fcc1618bc2854f03f40944195818a0a9c0d284ef09e6108c25c81949007162c2e747ff8dc233d23ecc3110fb10b1e5b882c716cd1fe60868b828fef04d407d42e185c20b8a3bfc50f0a690ede0818151076d0d160bc834503251d663888400854f069415342b9897e0ae223dc4bf08f51d2e34a8ca88537130414d46138a42184a365c43110211a1e26787588b571a6445740858862021215dc349057513a62fc866282b730e429e86c90d9613a40ad449f86921dec3bf874b0a7a1a1c2d5849e8c73093c31c82488feb089c141824e888b18ac22247e58dba308a0f1c4c903c5023e225808e87632f9c1d88bee8fa7165c200457d889615f23b2c4c90ec908e609a830904711f3e183878485c33364170454f8382153a222c0c7088a0f7c21240d3826a034a23dc50b08f5110e1ef84428f971e7461c84e909ca33221c5c38b09151ec60a381630e011e9e0a38701020633f2065c4c90b7611e421f87c10fee303a064c0c901951e361858c188ecb0c0c5aa475b873601c23a2c20f0d5107ce2dd81f28e7b143c60f824080cb07a403243d785060f5a098c13118091cce2e0871d86021aa21eac4b907aa01341e746d386022e72353c10d08fd18ee09a8303180d16a6268830b0b7a00e43c744e388761fe430683db07321e843d384e3094d1546246849109aa3102296cb890f8113b6285810f0cf2160a23cc43f052d078e3fa81e30ffd0ff62dd8c36878f122c62d848c87570e6447b87bd0f3a328a196c68f065a1aa426f8cc0865b1a3c6124115861204d426685250d1e13b41a4832d0fea1c8c61f84e30d5204541d5873685fb0bf41838309114d04ee08d813a812f025c07443bd8506089c134412389ba048c36843b3850633a20f1c53d0d0e078a1d7c2770b7a14b21cfc29f18990ace339877682d305d40858b82822304442ad413f829618ea05dcc8f0c9d023e1cd831a80e701cc0a5839e81132e8c1a88b9280ef07040df832a80e3031c656400781d6001c4f3808f118202245da84db13c6144403889eb02d227841d7848307660f1c159407189b625ac4f38bb513c61444433886908ca1e342a289ed09de1a3c09f89e106ea17043d8848307660acc033807700e2040c08d802704f602ec21689e4827f14440a0807d0fb20ecc17c83fd1375022604780eb1182050400389e713d223cc60287bf0f522d1c4dd830f0fb2278438e80eb011e230400389e713d223cc60287c10f221efc3d48b4713760c3c0a087d913c215444f187b3052a1ef461c850b098621a422e83bd08fe040c159816712d612ac03385c10d4212845a883bb054210cc09f808913c90ef622e8141168e26ec18787d913c205d42618479077a17044b5447988ba142c23e824106e6027419085fd13290ef6187810308f20acc0b384ab00ce0ef41dc843309462794401818e8aa3130c630843906ea040c0b3896b00ce15420b4c14113ce130c03e84dd0fb20ecc0b4896b05f2120c08185bd0d4d12d661587c2800f03ac04788c1000e2ed44f188f303c2113c4f2846513d611844f0842b0a2e1d1426b87f10d3226ec4b583010d561e843da86090e06178a003c08f01d623044f484b513d61bb454e88f30a1e132429a87c10f66135c23787f1028226ec4b585bd06021f3c60c8bb10ce61a2c34785a9000e27b437784f10da512d607589e901d6))))) (q (q (q (ReplayFast.packedGroup 6 0x16fc59941b586da0dc422d8519080d058e1898b20823311a425f890a822f06bc68d401d904e007408c8163022e2084440810d0369045e43e811902c60074410850f099210dc29987c10f660db408b84d5036a040c247867304fa20ea0dac83b03670c2c12d411790e60fc441d401d90fa04640b1850f099210dc29987bd0a7a061444c887d0c7e007408c850f0992058c21b85330f821e440d985710ac606d434081a9022e17241fb8baf1086077c439883b051a0c4c1ae8b91041e2e620d9c16310fa18fc08c863d10f2220431c83ab10e506163588c9282c7007444a4119911a007444a8119110211ac31f81190786149c18b836d002e11c4012802100ae072c28b812905ba058c0d98185034e05240cd88af05d911ae31f811911020fee0d7883087870f0c4404119802e11dc01281190256007443e8827104204340db85c910e616ec21a808516f2116c43c41198232144c413411988d221f4290882702ee046444c84f91926203438c83db176a21e208cc4db02310da60558602803b007444685cb0c7e21f441388210e560fec43c842f06d10fee1b6832110850da628787bf052a0cec3e087b30f321ef40bb84c90c5e14841b483db102a127460e83fb0b021cbc4858727093611ac2ea86f90bd61a843eb8743031619ea24ec7bd02ee1274408872f8d5a1f9427c449d893a0624374c751061620ea2e5c6410c7d152e0d483110b95007631f86e1003a06b4232854a803b18fc0d7863f05260072056c10d16c10076056863f1296005c00e846500fe03ca056c63f0dc21ffc056863f051e0d92324c4ad0e910fde1fb85bb0c910fde1fb887083e30c340f840e389ba038a324c5c1106d0fde2de8832875710dc66a87c10f221efc3cc850b098e0e641ed837507ee0eaa31fc8690672209a190c45d01560c820dac51b036918f6238836f09ae038a31ac19f12f1162629781b08b0f02840a487d88af712fc2bd4557851a1ba227cc6b111310f56358860d0d910f3e0d880ea83eb135c245412f835a005c01281f5129e04ba1e1c51703690e360d1897886bb131c61d42f78a32150a15ac5fb0b11096e2878c19094a1d42118c50f0d6231fc2ab8d1883bb0a1c0df81bd018609a20b5c399086a18346878c86822b1aac3d040d982ea045205dc231132a0ad44c7830d079e22c40b589ad017626a434781dd132613dc48d8149034e066c1af825b0462265405d89a9079e22c40b589ad0d1e07744c984f71236069c15a898f061a0d7c2da8149033603642a242b583ba264c19d88e683bb0bdc05d89a902d626b434783cf116208c44ca8a1d123604d44c78c89134a145c269830306ba18d433986ef091a01340ee8d0b035e0ad21aec3cf11620bdc4c7810b11cd0bde1188995079e1d1a118c16b135a0f3c45882310e5e246a118c0bb135227bc4c98197834a107a0b5c8e7017626a40b5898f032e26544a48ce0832f0f540b5c0bb1352239c0b587c50466264c36f890882d702ec4d483cf116205ac09a823082d702ec4d4819702d608c64bd891a832f0f3c458894d061618a434c884310821c4432782a3191e208c339877d134905ae05d89a90d321d244d5894d0b7a0f3c458830b0c5205ac1a686df061a2e745f7802f0b1a0f0a0b5c0bb13521a643a489ab129a16f41e788b1061618ac4cf8609108626543a084f91326037c14f80070a7e150429d864905ee052c0cb87e70c7e18f4218816b197e266c2f4838d0a0610120cbc5bd079e22c418587b317fe2e2413e8c35134902ee4a6884110860f3c47388b1032e246c1ae82311326143c3e689ad0e560cec4c78587135604d43e0874d0f66132c18583f104fa2d5451789970ce6040c4d284d5091a123c27883850176325a118c3cf032e14bc118435d91ce0f3c4588197123604d439587bd187214bc4ca813706ba26b44d98992832f065c59d89929443068c20f419791ce143c0a48a21135a087c0cb899494430524297819710cb05244328b3684371b6c10d49f188ca07821e7c3cf132a19061888b20879f190447342ef89b60f3a118c91b135208c44d682ef131e27c447281b093e3001c472c7c5053e0c343248806846322c442188410092265411882ef131d1d1e421884104611cbe4c6894c846308c43b942ef916204d407d88e684630d3414f830d05de0cac176802f046208bc0f481eb16291906472834d0c8226a40d58987083e246a320c52f069a19040cf891b13e21cbc1a489b313591cbe297834d067a263c59e830f0dce25341838be08c830d340038a2112350f5619e898e82df19044cb816f0c82288c473899512361cbc472416f8712114c26d846119f22d3c03e835b02de0f540b3435386a61d1c40646418c82265a511c0eb132919062e98641000e16d448d4a218672107c4c94641932e288432083a49443239c4588a21135a1b7c67c4a21923604d467c8c170712264c4d282ef0c76263a4a7c30d129d0bbe186829f06560bbc1af464189e62c8a17dc2fb021e2d522e6c44f139d03e618487f880c7018c07c43c38fbe1ddc0e5858f009a19041e184590b9919a6334878e89d3171c27447f982ea13143fc45cf85120d92224c449197909ee036810d04f515a62b485ce943f06bc67d4a1d834e107a4f8c99313df0ce447349cf8356152a4d8c4650fbd162e2c586430c05261e0d5800692ff) (q (ReplayFast.packedGroup 6 0xb0c096868511fe043c33c80bd08f2240205ec8e30572142c1938b650f5a12941ac81d9017a2db410981528587007419b88f311c6059c0ca889d06061adc27884d5067e040c1fd8901058623ec380845709010b0e34c82c30597335c48142c389a216f42968d148267059c00e8195113a0c0c2688699066e23cc35b86bb0a0213c416186dd0dbe240c48084ed11fe032c47c84d505960cfc47d810301fe345417887c10266339a165c14706fe1c0407f86830b1a164c16542c38d321adc35d860702ce00740ca889d06062094413850109e208cc2d885ab05861a142cc858d0b260b2c07f833f0b96135448088f90196187c48142cb85e228c42578145067e04a402287e3081a0f4c47d88f907e6170447142c3803a1a640ca889d02ce13c416182f1095e0514684812d06ce23fa161c01d104a209c34c86b70d76181c11985b10b56059c0ca889d060613c407f836711fe12442ce8bc105860b2c5b943678606043c33c8b7084430c7c0ce865a832b007419b864111e5061e0d480c58622179a00ec0c5030e0cdc0b382210d76065436f801c832b1aec2788195003906762c7858d0ddd061e06281670d6e1aec27883d10d32050418882f101fe1724264877f0f7e1ea419d8b4713b103160628367033a059c18186bb02161d4409a8186818b059c35d83d1003a031436f823286cf0cdc0b386bb0a0a0cec59189d0833b059c35d819c818b059c35d80c5033a0f4436781a9062212a412e836687a3059c19b82218d76178a0cec33b117d03163678167066e1aec062819d13a2276c110892f0c76045c4ec419d8676059a0c7c20112ba1c040558c7682af0c0c68840c5866e059c062861f0c56132c08586bb031e0cec4eb89dd086e202c3e0874d02ad063e35d8505026604d40ce8187867624ba062c0af0c121aec28280c5030e202c19d87bd13a2275c61c879d0832105c25184e7031e2c8c4974187830e187c35d833b13b9061e35d84370676275a062c6bb067602bc26580c5125e04d463541578606055a0b3c337137614140b38b231249059e19b89bb11d60f444de8167117217ac35684f1046618242f289c7022e06bc50f8cf50a92270c4e089bf0856061a0b3c3d1137a0cdc4dd88eb0d761adc27881a90c021b3436e86df1392271c21f84c90b76143c29887c10f22050418882f101fe17240b389c30d0a17440338baf198e2d8a300c337137606a43f745eb8dbe271c2f2c50f07e2254a2eac69919a10f4619b89bb09e20f4423cc6df0de90f4619b89bb11d6271c1e886dd13921adc2788639117204d44a9830b04b628bc2ea43d191d6271c28786bb136e05dc42688510d6e140435684f10d3208cc66e8cd10c12193c4e489c1099210dc29a87bd07f226fc22b8381175a101c20288dd015611e41e845d58206270c26a833e866f1aec19b845e8b97134c19f45c989ae0cfa2cdc24901750cde35d833685830b0415f83288b17268c4ce860d134d1626187816c8af7074405d456f84a602ea2b5c10d117d14ce22b80ec8a230a0c05d425184a202ea24fcc410b361bba1bac7b30e9a30ca162c9e106ea279a15ec2c5057e0af41608b68812b0d2424f408b81160252196c4c9065911c625f847089c706342c444a9828225ca24ac4c512d9122e286857a88f3176c2c54343898a1a9a02ec04100b9091e28788ca8393072400b4033848e00ca04cc0990bc90b1e216834281bb0b1c06e43ff8a46138a1fcc5210e4d0e2e21884a886db133439942e18a221c1a148c0ab0521085626384788423132c5aa42018a3619f20ffc5170ec507f60f480a283f707ac17a41f99176043447641f78d7a1d2a0efc51b0715071e0e381df042a08441078b3083bf071c5968bc504262f220e3c1c703be07e40fd8b3e83bf071c59a8201179d071e0fb81ff03fa2ce20dbc62b12b504be0d2845b066502b604080b30fd5007619d89da802f209c00b801d10d20cf41fc40178c82005a02bc1a9004b0d7c1b182930dc5005e1ff801d104e015c0128821002e04d4056888d01f62142056c36d046e1fb424581030dde19cc09a86e9111e06dc3084025815a007423a8894802f005c012812b0ae204ba056c05707fe209c00e80170ae20094056812b025f0b841e481df025e2204238863b109104be40d88190262205a056c0ad025e239400e41b78a66206a097c01d015a1aec1b68017004a1c5c094849109e6306c42140ad80ae15bc317836d002e00942b585630dc618b405687170252125424884d50a361724233886d0c022fe45fd863117f902b602b862f0dc600de143803680af0db42b88563015a06bc1438056815b02b40e381b6815b0db40e58827003a04bc439836d039602b42e5836910f1172e00b8025025622542e485bb0b9621d40dac56f0ac606d22e5c821021a06bc5b140ad86da072c00b802502560db44408375104206bc05640578d021a0c02b858185ba0d7a299c30b1069105620a88bc89f3015c16e81ca82d71e84407816a85bf1bbc16f848a893b0b4c16a8490892b0db400b802502521c5c2474471821a31921ffc82f1676007600e886087f321441cf884285c30a7c18682e086d3146433841c7835e252a0c3c7b50f3e1e6428a83db0a420dd414d83ff030e0fe20dac1c706d206d20c9c175032511ae217850d092a12842998ca516510fde14285a28787) (ReplayFast.packedGroup 6 0x31451088cf029e283c39587c10e9a1ecc265803913fa145411b893d142a04d463580af04760a2449e8135018a132c14f830d0c2e201c3b98a3104b6098c4c0864b07e207fc23189f284b71404281832e846f03140a78a0f127a04d411b823b9386347c4c042378dc61dca0a7c0c5141e053c47289c282fb007462840c593b2031415788fe818b23fc507840d018a055e36e8892818b23fc4678a0f018a0d3439587bd0a7a055c1c6830d007227f4140817d127616cc509417d8a1a05f449f868f0f1a11fa0bec72b0f821ecc28685b3026a22dc44280af13061e3418583f104b609f44fa81030ce601cc17182e50542073c22f80dd0afa18242358a0682af269c01785b30d621a3c36289190b16033419140c5942202ec0ab80c51279055e43f8881061a1cac3e087b3026a22dc057828713020c2c12d827d020619cc17182e505460a840e781d10c9e0372062c28d0346147201cc039093e031450e893c8073127c5da88ff119e127c0be87ff08a6031428c857f0ea608ec4f98237026a284450a89c30b761a3c08583030072055a14ec5010a06306a0bec1af093d03164ec849f176a127c062817d0ffe28420bec49f018a069c0be842b0dc211641a6802f0bfa0a3c32f8609127a1ac41a586c910260a7445688ce885723342d0893a82fb127c0d3817d11a224fc09a844082fb031424f8a110dbe19243ab412f818604ba062c0bb02fa127c0d680c482fb10ac1f4817d09d20c3400e860f141d13a6215849f0dbe0d8a24fc3e902fa283a215c42b0cae127a215ca150856069c46784e78b4224f2215c49f0c5e10aa24fc49f138a22d41c685a11241127e19d88fe8883305c50a4363869a0594017836282fb23fc22083fb02f9120600e885888ff243c2d98982888302ec0c3844088f300743f2445f910a220c013444182fa0fec467872b0f7a30e41c689fd050e1f043a687b3099624f405d813518e202ac0578981061630cc0ac89f300ce14ca215c30d07cd10a6347878c88370c34143838b8a5e0e2a20cc28712c510361c68a150b6624f21fdc33913cd0abe19d89c282fb23fc4ec817d07f610344aa8931055e0e7c48c413b82760a7c4c844178be617e2208c4e5083510361fd817d0a5e279c2068b3d061e1b9c4c0830717c20d2450a440d8596279a1fdc64102f90afe15f82c919990fce21480168523102414843e785020e2e371836082fb23fc4ec817d167614bc0d8800712790b2e19e89c2855f0cf4490425588aa13a20bec17d13b1082e2fb822b049d05f651088cf13fa05f410588e51429082e49e86c3061a0a7c176832b0e561f043a687b30f7a30e4265852f026a31c4057877304aa098c3718caf08ba07fe4c08a050d1e0c2c0ac86a9042610420bec8cf1386053e395893d02161f043a68764814b02ac3fa4097814a303200dc1af0712134c28b82cb0036024e1ea838a80370a1c28b86710596134c00d8045011b02ec03fc25304920c7c2f0401b835e0e2416586550036053c28b81e1089e11bc293807f011a1854105408d835e0e2416586550b02006a03fc1af03c2113c41885170abe006c33f85930ac20e241658655029e01fa00dc517035e20c40e481e1089e0b2c269838908de149c3bb86ef057201342af8565003605f44a782af0286024c28383e7011a025a0bec4d30a2e0b2c0d7838905720c7c2b0855f0dde1ddc026814f03c2113c418807f88de149c08b81ff0d81006e0d781e1089e20c428b82cb07120ae42af84d30aca1bbc3bb804d029e0724293807f0032006c1f3817d1a1211bc4a782af10ed0f5662082de841719ac08b414f862206bc1c484d30a2e0b2c42b838b0ce20f540a783f312a20a1c10543f3835e0e24165814f10ae26fc0d78389059620c40f0844f029e215c4e689c109a61b2c4de43d58a2e134c662819d05710f0e1a583d486a7133c03683c283ff0f5c05d414f835e0e24269851705960ac4338883103c210ac2278353029e0f4c0ff438b9a26127c2e1855083ff06bc1c485170596134c05d87f507ae127c0ff43538596145c33881af062e0784227883107120e2c0d786710ba6134c0f08831059610ac227833b029d05ae0c283db06a5053e4ef89d313ba275c4ea868f099a16ec0b586cb07320ffc3c886ab029e22fa1e9c4d30bda0c7c15c438b920a240c47c88f111f60e2c47e43d190ba209419c8866876f117c4dd40f1887223da01ec0f1007a03ba1b3c5610ad109ae011826a82d30dbc1b88421002d04ae30d85c50cc1010e26881688047188400b8042802b0054011812b0a9d0ab60ba81350cd2062a153c5730d2a009c1568472822f045c1538cf086b3089c05d433f8c521a5c381433786161fe2193c4410a9103fe4c485bb12e9012e02580ff0ac2076a104c3270412083c5dd4327979e08145de40e9822611fa049c4ff0de6023404980e8859706bc40442c39626051a15cc1cb100a1dda0dfc67f0919065635b86b90c9e1ee20b3c43f076e032a0a9c1bd037e09aa099c5fd0156102a08bc011190902f62bc869e803b0cdc0b3801d11e6065444e83030266054c47c811712020ae4096868511fe043c33c80bc85731a6427880cb0595045e00e833711e6054c0ca816709e21b7c08b88e311f2170444e812d0d0a23fc087867916fa19c42e84153803a0cdc479813302ce065444e830309e2))) (q (ReplayFast.packedGroup 6 0x6fc0a4850f02b60c1c0bf821f12bd05fe443815b82fe01841a686e7037e0ce405d83d109d2257c42d885f10c2056c1d783fa82b705243c487c10f661324666867303321ef40ba82bb0d5a323c357815b01f20c3c61c862f05162f4c1a88193065a09fc37c8bcb0b1a2fc20bfc17f064606fe05d839f0331066e1908936833311040cc814900c20d340cd89b30a15066e3c487bd0692056c25987db04ea1562095c4630d2604ac15a419982fe0e5a0cbc3ff00c20d8a0bfc63501f101460e78050829301841ff833d00c20d8c05d411b82360a843fd412f8d7213c431e84d7024a06fa07cc0bb06362cec07c8061069a06c436186e717460d2445140f981f201841a6818d079d03e618d88d702fe228a04cc7a906e60b1a030c061069a02640978349130e06b407c831b067a0264097834d130e0d2403081ad01f20712097c33d12f6249419c8237125d02661a68099130e02640a48635064502660a48099067a0184097819906360c241568135067222440cb832501f2027427489dd0cee1c8c394803518721d546158c710a6202bc05d83510b7a16a414186910336274c230808f01da275c03380b3042e086462987710399066e1d38353066a11144eb419982921e5c274412f82920c8c1c481490132048c0d280c3025e06640cd833302e6141425d846508c21b6430482b3021a0ce420642b391aa232446288c70a4216ec159438989d205261a68389130e0522126c28304990e260a4809909ce1aec11d801707120c241568891013a19cc0fb80bb00ee1fd43e983b287130cf40e2c2371171065e261810d0df9052619e8197046e249208ac417080902660d680618132346c0f08115069a1194372800706461a64269851708de149c0a48061097905a60b481c485fb067c2af42d386de148a025c2d300950bbe16a85ee858f144c24a42b389820b1a0dac28312dd067608786fa822b026408a87f1083e0d340038396822b026420f834d022a0c2400388a2822b026420f8d1b03c20d34404838908ca113c00386e50f8a182449b89351286045449c41178b7a03fa04cc099078606d408b81a506360c240ce8322822f06d408b84e8836b08dc0da424d989a089c152852d04dd06d608b82fd034a0bbc2858397033b13440ba86d5069219cc4ac8b82814b029405d413f850a167a08bc0990db626c206cc01d075902660d5809881a705042c440bd8b7613341dc409981320c6c1a680bd0dca026419c851713be069437a892f01b2274a05ec09907f6026418d80d3034a026419c83090a2e134c4ea892f022e1454292817513a6118405d8283011e275c21883db12be16f413b80bd17b22b6c0ce8c6909d61ab464b40d381320fec0d280990636026408b833913a624bc0a38701020619cc06981d910021f3c4af41178a2e134c2448530817b1ecc5c482b30795026604c834d0dca1f7c28b84d307de1bd422780e701c202f41ea80bb0a2e134c03f40bd8a2e0f4c05d851709a6149c23782270aba093405e83c70ada1af408b409987ae06d403b86bb053e1a64411823b027e15e400b80990cfe060c45341b580ee1aec14f8699104606d418a840087af145c269833d017620f41558d0b0bde1da41eb41158862145c26981150f690e1633987011269072e33f83850395026628b846f0a4e026218ac67f06290f0e0d589f083bf049c0ef417182e20f0a04cc50701320cc20dbc699036d14ce2c9853280c305240d283a50be201840cd41bf837e15da126c0451a260932291c5630ae2148a2ccc36f06e20fca0cac1950c49164e24d86c68b1f313405d413388ba04ca2c6c1eb0569162e13b8bd4826f04dc09a87a51399160664b896108b115fe19d89228af3116438145738676273229bc42f0a6e33fa247c387091d0c7e237831f0bbd14de65285368ad3108c00b4565870a123a2b0c465139d157e26d855e85230c8422982908abf11942a7cc130a89152600b8d048a67148465c4275815e182413a85a3017514c619c895e8a5b02fc68280a3039e0eca052c5fd0149148e01183710c4e005a178c13d05e20bd415081e90fa1142e19e89cc83f3044c0fc44ff86762722274c33913bd139e19e82371399127e36d875684c317fc130447f81c2094a132c399085a0992192c5130f1e0c9424a445f8dda1b5a22cc62b002e193a220c34d067a0eda215c44500c510364eb89d3053627521ffc33913b50d4e21a835287f70ce44ee43ef88b60bda1cbc33d12490d8e1cf89c686470ce4497431b867222fa177c33d11710b2e376823282d71ac4291816a855f069439d84af0ea508ee227862b063612dc38141ad83fe08ec0d6425b81520e5a11dc2cb046f0e7c05d41ff8072279a0d6c9d900720fea0d3c35300da0fbc3ca417d8d2a0bc202bc52f00ad05be0d682ee8073190401c88fe818b17ec2e38662807300e406286e1035e173a01cc03902fa287406240398072233a043c6df06c900e6062817d007206bc4f985d309e213cc60d816e807303140ff86df074e06bc0be803913fa0a1c50a81a7140a113c6398067010e24ec21d85bb0dfd021e508868f0b76253c04383031385069e49e84cf026a069c50841ff818a06bc1c141a78d1e0ffa0bec0c502fa069c4ec80bb0cae0aba0bec8cf02fa139c4ec417d818a285436f817d061a0d8a062c0c511fd053e3288252818b) (q (ReplayFast.packedGroup 6 0x3e0078163007230143e0874d007e235408682110616262201fc14f1285003e0b181390072003c00acc050f821efc3d482950f7a30e40bb84690a1e147c2388b6f18e2062c163831d006a161438d83ed105a1c3462c818506f1003e18680b3007212fc09c8c050f7a30e43e087b30f7e1ea40bb84690a1e147c05d828d06be22ac2de800f0ce61f1c19486a108f60f2c0818189094a064418e83190e36005405580e1118e169421e83eb17ed00565a48b5704060b545a9400f8176208400a88ab0b7a30143e08791097e06e4081800f0e7a027403a88c5007e174421f8c61038e231c0f5844504162324599820903a2012c19c4075865219dc2878c050f7e1ea425f847d0e7a00d440e881f0f7a1e741d3808f119210dc03a83790f161c4c04f882d07ba10520dcc2e505c607440e782a10546341422c80dc827300e40a7836f114603360d98914816700e40598139083606e40668131137106e609889b4819b04c43478845108e033432088b2819b04c4066806f980a1f043a687bf0f520a543de8c3902ea12fc0868471026a31c40c582c7036601ba0c2c5bb08e2033434e8bfe81eb04d4131406f8cea055402a808100de00d438280f5056e06e412b4139816604460a7892e816700e4059864102ee12fc287851f022230142d987bd0f7e1f0419d81f91176272c429885518721ea43a6873d042206cc194847d16de04d463883190d3a00d40aa82630486015404081d500dd04460bb8469029e143c28f826505361ac4088833b180a1ef429e871b030a0f641be891e82231a3c0a7833b113e033448e40b382c6044414c803880eb30143df87a90f7a1e7461c8177097e11a4287890b0d6a1acc3e5831d016202cc665860502722ca430580750ab60ddc23e4299980a1f043a685b3097e14bc37188d7021a155c05d41118072053c08888a5128a04340d98916822300e40a78c050f7a14f411889430222061414c429b829e0cec4934265829e15fa09ec14f02370cec4924111829e30143e0874d0f221ef40bb84690a1e147c2d986b11146250c38d847107b20df449a8323122902de12180ac80f7044c6304059853601641324075820e0442032c07b023604f417880b70fa212dc03a8064829f18d40a740418082218a144c131007103a6287852f00720f2414480e8829f0e3459d814f0092178c1db41dd809227820a7cb3b072e01244e881dd0e561f043d987bd0a7a132c0a783970a1e14bc0248865121a1b9c2828383050a0b4c43389ed0d621a3c4b586c507e20c2c30489e1199a1aa433985b9191e196c1ce82b487070e5c29788650a1e01244f589ed085225aa0eec39702fb0124460414f872e01244ca403d83ba00f20a1c2a302f900f6169828f03460e0c0a180c3014e073c0a7803c872f0c3420c41278cfe049a1c9c6730f350e0e0d1838282bb135c0ae428988ee339210bc289042d024e28b80928333100c0cc42d38aea0b4a178c30f05e1069e26781a681bb166406e418f88ae063a1c4c50d0a6d0a464048290854f15c415343718a2e172a066c72b0f821d343c887b30f7e1ea43de84cb0a3e10fc2dd876f10de098a05bc0cd002e02da0fdc6bf134100f60fd803d0285049e09382e480f7137403d426388d2043416387af0752055204ac349012908c645f8263046222721b7c8db021a228a1b1c56b11e10d4e268830b0e3d07162fe80ab08ba07120afc43306ba12d43c040958ef6025461c853d09c2137c0af435193da0124482433d913a168446d43398e1e15da191c06d087e16fc3434321831a25a20cac2890329096626a848e824310d42688120842f187c0a981958dba187c3f28665032a13c410b416d89aa15920b3c16702a21d7c12c41218616069a03dc30f0282048403d816c86371fcc1c78662860f1ac4478419d8d1e06720aec15d122505e60bc88ee85f723f402489e485e727ac0248902857724cc159c04911b50a6650689d70b4224e2145c4c5021a0552141c4cd15b109fe0ba892884eb2c6c5c8820d170105ae4f6816b1265098e45f834b114501862be80608443116c454417182e222b210fc427084a12ac2778544843304d42658c6a842f12b411041fb86de0dc42b441cd89e20a620e2c4f3196906fe2b8837108b206fa049c4d3012506fe1b783f282c3058401f41998b2a32620cbc4c505f5064e29480c70c421dac27784ab180105fe307830d003905ae1a5834913a1056e024851513c505260038932826f1a6c0fd412b886205aa07cc301192102263478c908093012405d40618faa07b2024c0f9029a01841a680490dda04ac0d88283011104ae02481490a1e03e4030834d10ca2cec1fd84e90d1e1e3429840498672018407c814d069a012443281b11366001c4974049829203e409b839f025613a419c8049125d04ae1428137073e01841a686e702921e243e087b30a1e03e42688309121a14140ad868f06723334258886110ba19cc2dc8c8f12be0fc409589d282b704dc1cf84e8826f052407c8137072e0cf459d83928293056c0a482b100c2065a0a4c061069a1bb40a480df0881056e030815b073e0ffa0adc0d902930ce403080f913b6271c50c84f51676250207cc339017606640a480f9044a0a840a0830f0d320bcc17a81bf00c20d340f581e90d320a0c42c886101461c440e8824904a6098c2fd845e8293) (ReplayFast.packedGroup 6 0x18ac4e0831d07f1002619d89be80070154264830d001a02ec146838b0006235421e88210a5e14740bb802b001e002445585bd004a1744034846700c60c745fa40698c56031c64b84f10a020f5421280e100fd018e46a843d0a5e119c4648b0712150096410878901761f043d987bd0f3a05dc287808f00e623241ed8415015e0094356831d192e18143b0402592c2132448583f909361824350826f0ce608a458981b880071e243de8c3918e202bc5b7830d12c2003405d828d0a3a05dc015800f0a1e012c18e8009000626241f889f9011e282c2178024800725845b7878901761ef461c8c71015e012c18e87c10f6605dc21e8051000500261868961051a12bc31b897102860a840f480dd0146074409380090b35000e4b0804b00c6000c012897d0c56325c27885010a0a0f54212831f08fd018e4b084d5011e00944be40558f121f043d9830d001a143c3e6802b118e21e45018a01050e25dc028c0b3017500961ed880b0f7a30e463880af0a1e147c38d83f900c6182464b827109e21ae435b81eb107e01fa006c025001a26dc0a7892f0f121fdc3e088bf0f6618e404f89d2804b053c497800d136e1fdc45f831113ba18e40d4806b022e1a8a006c081001a053c49788bf001e143c3c487c10f661d34186829303e2277c347813509922174430895f06160fc410886a50d5205644e981030ce616e4033825902da0b8c17281c718ba0a8c15081eb0049003645f850f00aa00ac4ea89dd001e257c0a7892f087a04d445b82b110ba218442f885b0a1e0124185878d036602443458109020a02ec1a0806900a21dd44eb80b1001901460f6857d00c2052c5898079070e029c028403789521a6429581410c7200da059c96104fa06cc03ac673020606e2031c09d01c2036c4618aed02a228b201bc62b00c500ae007851b099200ac26b80370efe1f043d9885d023a274c04089b700d601d44ee809f8a96277c4af868f06d901d621f86aa80d70c044af4037801e00ac03585b3006e015c2a58572806f003c26b85b308de14bc040803703520c4403a898b0dc61b4c4e6408183521fc4007406b801e00ac0a78057023500de3808721023900ae007814f0a1e00ac3c487c10e9a00dc497813501f626dc09a84c900d501be0a38073023e0b0c04b83e3040100ae015800f0a1e00dc395833b0f821d3404085b3013e01bc1f8829303e2262a04fc851042e2732037c13509920c344b0806f10e606540174081806e00ac09e8293029e1cac3e087b30992003c0f88947122a0c2c1ba8385199900de015800f029e08c4410821711ad00ae0158037117e04d407d89b70f121f043a684c9001e143c035c30d00de01564e983f112bd00de0a7802b1142053c496800f006e051c08181b3120d00de0a7850f12560fc4483402b806e13241f4800f02ee03343bf87bd0f7e1f0461c82950f221d340748b6f026a0cec63880551392213c4258445138201ac4de8147020609040aa8319005602da035cc3918e204d40bb851b07d2143c2dd80b302be09040358319016d015606680e9061a04d4264877f0f821d34007805500df13540a3837f0e02115c081806e80ab143c02a89f907e2262202ac4c90efe1ef461c8c71026a1f043a687910f7e0a54007851b07d211dc2878049020e0fc42dd843f016609040aa8055010201ac04f870d0e160fd462c87150ece02d413c839903e608d41da4107861a02ec0558975022e174418581b303122d62074c03701d203d619d88b881d3003c18680e909aa051c1bf870108ae19fc16b8a3105da075c1e640e989921dfc18687c10f22003c05d828d11aa231421f85bb0992146c22288c9115617441cc835d076a08241b982df093a18da06ec1370eb103360a788a3029e250c00780dd028e040c06640dd829e143c49a83f1122902ce21f85bb019613240b340378a1e00dc4ee88bf13be10a44af40378a5e1b8c05985b3067600dc4e640b3829e143c4518943128e10a448a40758a5605042548699085501be0aa82d700ce30c202bc1a90fe1014e129824f03a2014a01fc10704ad00be3e689fa804b0ad40e881cf004615dc06e822b04d6093c0f487c8801f0a2401f803900ae00bc007852f08ea01bc0d48311004901be45c817b0616254a01fc6410072015c60287bf0f5200fc07482c102f500fe01c8057180a1f043df87a9005e003c18b84bf0a1e01bc194847d0e120dac45c884b007d01be0178039021a22e202bc641005e00e40a7895708e2228a017c00f02c601244a7839f005d012e2b181be801f003c02584790096055c007404b80ae00e40258057001e00e40888c050526277c1868b210d1e1f043a687bf0f520a543de8c3902ea12fc0a7851f04620d8c09a8c710316055407a80af013a019c39f89d280af01bc02b800f002b11e400a406f827a015e0b18057001e00e40ab84bf180a16cc3e088d70e9a04345aa830b1315015e0078157001e00e4037831300ad01be0bb8469029e143c28f8c050f7a1efc14a87a9128e228c35880bb03160b1c38d837307da066a00ac5b30ae5003e01c800f002a012e09889b6802b058c00a8039001e0ac44ee8c050f82216c42f88bf007f061403740158222003e01c80b3001e005419d8c050f861fa44e481a9003a1a6431c83110db218244de891107f9005600784ff007204f419d80151171)))) (q (q (ReplayFast.packedGroup 6 0x10600d87d4807f006c311403d8036309a01cc01b185100de00d8576804f006c0134035905623ea007c003001e219a017c647017500b612580ba8057000c4dd8023809223aa00dc01b000621a200dc049104d005e1f085dd0809004628c8326801f012441240098d1e016a001c0bb000600240178011001e00f400d8017128228644ed8b210081004601780230036000c0c38011138e286446989410b5e010c1a5801713b5000e01180170005008e0c38017071a006c0254017801e2584004828d00a20d7c14e8c4d0a520aa415580170056008c32280370fea07f41de402b989a0aac09f858d0369006e00d80088023068c0084009801e25940044021887616fc13d4015818e1522006c02b19ed0026146800f0042002402b400b8d6e1962004c00d11ca0054031806b051a14740078361056201a42688941142e276c4c2852502ea04d42de830b00121cdc0168c71007e00e400585d113ee0d4c0368c4b0e52076459f84a10d1a30ac40080db017a0eec3c28b59006a10ec3c3400b8f42276c4468a1712c2023c0378a09048e27fc1ed800b00eb0c74275400b886212645778ad11652002c3198af2807f04d40ba85251116222423485130f1e0c9415687230e4a00d418e83190e3600fc1f680ad13fe1114504400b8ba2002c2b387b105d901a6006801500c601ac14680690a3901ae472800280d306a446940639202061c006828d001e240c4128827113a238c00487c1180a08542a6803911f201bc47d400992c200243d9830b04fa16f403a8b8880af003c1f3400d801e0594006802f851a003c010c1af06bd003600786e312c20024371802f001a0082017c6e3001a015c48084c9051a003c1af81a9003a325c44e890311c60c0c2de862b11fa10dc14b87c10f662e24164827c801b0074006800f12c2306c62681810556160401b83bd03d200bc01340218042000c47540218042240202dc301183101563c1839318c101460078360802b003c00a402b826a1cdc3a6828a80370a3c0f88478802b1b7c0b240118bce003e015800f0022238c1468015003600e40d7805106ca05dc28986e10dbe262c4bb8989165e04ac48a812312f90146086829108b602ac22985d101de03cc02d80ff02c22d8a00ac8e300c601aa008c069001f0c34007802b051a0c4400a801102fe0cec4e6897b00a1005600d803902fe0be400a4011803604b401c81af113a0044370836908ca252c342831b11d619e4087837b16ed004600d80390d0a00442e8846d11d619e40878b7c802305fc00d8039035e174c28485b511d60674008400f861a00ac00d8039051a003c17c807f010205fc00d8039117e0434342812d035e01544db86e106d211944a58679066a0c6c5bb4081851a003c17c816f00aa06bc04340418b42234a015c30d001e015c186838d062201fc0208901062211e417c889d11c623ac2768039010200ac47c850907e10206188889d11d613b401c88e308f2240c2de84c9003a325c30482f90c5623f421b8d2b0f821ecc5c486a9020611ac435407f801e23c2035c33b12a501a6007895e80c70c4c45540578006008202ac513136e277c4ee867902261a3c68e40518b42046a025c8f100830cf4482402193b60cec4e3401f84ea014458c8213170d006616c8550801f003c03b829d044e0a04683832b035e19c404381c900320a94166852d049a092412583bd0146176c2d880c10c5900660078281035e089c683867103920cac03b855505520b9c134808b017e00dc68280a30fea0ecc30c8041044100460088904802b227446b8089117100464e6863b128d003e51082270502003c480832b05f20c440088015059a00e4124809d12820ab4469401186560be41738269015e234c4a089c709a20062007c04b0022003c18880150a1e089c1958d0705020be42aa82e704d202bc00f8021122a228c49283f1021624d42c184d512fd0086304850f043222ac3478789116e30643de84a311aa1e7429e86210d8a1044464401f928e235c4e684cb003304d4638810b0ccd00464718311044e0cac140804b05f2241446d889d0d1e04d462588f9061a155417382e905d623ac3048269013602bc01c81ed0f4e23f41c488fa801b008400c8011003e0032028c275040e081458f404b80ee1aec06f87c506b6089c3158c1b0656005c0c082e7055609a42008037817e3414017c0a303a60eca00ac281002900ae48180cb11f1009668582231a1100561138c4d07820b4416782cd091a1244125824909aa0662006c0770459002600b80c70095000e0018009027a0032001c00f00ae00240a788a3061a00ac49b8003001a05dc287829303e2251c39586b10f7a245418583f1126a118c3ad8939085e2bb440840098012000c00a800c80130204001800d002a0c34006850f0f9a000c015829303e2280c46b81350a1e1f3444c889709921dfc5b788b70f8202bc3a680bb13160c2c1f88159005e019c231875b00e603b450680a3085e0a8418c8bdc80070034001813d001e015c297814f0006132401589371286345418680bb07ce228c3e087b3051a053c41780511229000e297800f08de003428787cd0006135c00486390352174401286e31436045c5d84025803a00dc64b40098102000e001800d0056002407a87890f7a143c3e68177026a03ec5b789c9139a10f400e8c970c12) (q (ReplayFast.packedGroup 6 0xc01140a780060d4204fc00302f9026600182fa8127000c190409180060b12045c00302910216001815a8103000c22f40718006138a02fc00310c90176001885880a3000c4d7404d800606c201ec00313d100e600189e28067000c4dd402f80061b9a013c0030dc9007e00186ea8027026c009844d000a1972009c75b01de188404d81bb018e04a41364005889a004c2778395000a193432184471005004e22680050c9a150c2558070800b001404d8cde800b191400281eb07421a6c2db40058066113402e8653003e165c053803d07ca140c280802f0c8a0144002844d078a029404980f5038e004c04080b10099004e378801318be076a002c0390162009c0028c8e8073000c08b82ab0071009e013805f02d100f60018653003e00bc322844d072a108425c809100a20214282866f007a045c04c80b102860b640808080810b11341ca8653003e00bc3228051084212dc25c805d078a02940198093009a050c16682db08e5013600180848067194c04c801f8c8a1134045842109de01743298033009a027c29f801f01e9022e045804c813f03442a2408b883a14a2026c033089a01741e286450ca6109c212821f07460e84280850307ca01340de80f7107101360018051097200cc0558091013e066432980cd014a022c02181ab009a02b415c84f901f6045a056c2a70d0a0b7407f8100809b000c07a85c101ba08240268b38810b1a140fb811680bb113402e80850c8a033c06d821e810b021402ec0ad0326194c322844d014e1d6c2eb80c703560172056c1930ca60266077859a810b02b466f4079800623044f3808513c90046227851907be004417b84ab084602bc0688c71080e026439a406188960e6c03c869900c101e626a8079191501de06481a501861184199407380061202034c003013601cc03480770dce0952035c6bb06b20cc42818d070b1e0cfc288808708b602d42cd840700d60bbc10e899880b31b6c4d880588257000c4994059822a03340d68003014a04ac4f180030db6158402c810d11810166216809b00b104ae001821b05f5049e24480f4819325ec09380c88253103c1b385ad0b2200da093c61f01862382064c003019a1bb406482f3087e0b2c2c38609015e08543de879d0d1206dc17d411f84ee03d208ec0031181045600188f28227000c4e840e78f7603d2070c4d30a2e26c408983d509a6145c3ef8d1b01c2039c04640f5800603d2062c003018a23ca07dc0ff0071033600180fa8053000c0148350800f000c04d80490642001c0668bd3092e2d3418782c9004500a601480cd023900a61aa800306920c8408a84c903c6001c0c6804900062f84014830f16ea0afc01141158006012408a82130b8223d403e8b44823b0d24024832d1201046e00186ec805b026c01640e18a8603842a34117876e20a408d40dd81ba045a08dc5e311e50116269851706b2163c1558044822f2cfc12f8b248227116c3ef40f981f205dc13f40f982f22362012c8f313760cec4e88117004a279c08982f301f2278c5da82af118218ec15d411391e626ec19d875d13a103e647989bb0676274408b802513ce03e417d811309061a142188b7b025a079c0d58148822f26ec479833b13a2037c2a0841f029100960f081ab11e626ec19d89d1003a134c28b80250b1e0aac1548d0d06e21cb405a40f9822e11dc07c88f2822f00743f040f9809226ec1a889e70d1e03e44b5403b808200ea08ac9670092237a088c2fb086a03ea087c00305750206040816881e70bfc079405d80ba09b2085c12503e9042617282bd0055008e01188e8820f097411941058006261a03bc077007a0cbc0fd82ab006d03fe0e0866d006d03f6005812e81e710d40d3404f871e013c1c8856e819b012443d401b80a2026c00d40cb869a032c26d8465130e06ac2a782ba81970124066889c814b146433880fd019603cc07f85a1014a274207fc5190ce203f44bd893281e703cc28c867106a103f6079834d06a2012406580cd92f60acc4c688e281972ed41b480cd176a2302026c355009a0c2c065404d86aa25aa023c04d008d03ee0ee88f881e7192424f40ef8246031c310821b089a087c07781ab01f603ca077c44d0c42031c07786e111e6048c310844d018e03bc37082bb043618840638443089a10941ec80ef0dc2056c292817513da0d640b589d11902305c3588779101903ee02482b3113a01244c6890481eb25ac079c04911c503be21384250956336a074cc390f7a1ce43d185d909261f72050c01d0141037610480dd041a2ee206ec21304110336024889c80b30f6c17085e900b1032e0be889a8193240402489e8818b01240a789e8808b0dc41548d0b02521da4177804504a102ee09980ba8183071405d40bf87ee02ea05ec3bd017501ae03580ba816f031405d405180a202ea05ac7f5017502ce1e080ba8087010c05d40b1839e02ea056c245017502ae11f80ba814f08f405d40a3845202ea04fc5f50175026e14280ba812f17f405d40918bf602ea045c0a70175022629e8532810f02ac05d401b803602ea02bc00305e5014e36d80568037006c02940818036032203fc01b01b901be00d875880cb006c032406180360182036c01b022901ae00d826080d3006c12d40638036025a02dc01b0275015e00d81ee80a3006c15a404b803603f2021c01b0145) (ReplayFast.packedGroup 6 0x26c3e087b30a7a1e743e68113001e022c04980f50016182430d86210d8a026427281e5019a118c03e8069007210bc0008bdb04261d12005c09b017e035c05c866100b616e438e8032800b08bc02d4003800600140394003800e0124005830f0d32050417a81e9044a0a840a1800f00fe04dc00184dd000a03140878175007a017427884fd0d5a140407e879303fe026408c80390702003408d8081020e099c03e845700c603b2006c45500d9002e0038049000a0032001c00b0c5e001c024800280171a640028081019a002c00280070092111404c8399007a015c21f850f098e14d43e187e90f821e44062810f0c12046c04985bb07fa0a0c18783b500ce03d42e88373041e0062005c007009200e4002800b000e012401e80cd00ae10fc07a85bf00221fc426b81250236174406980e517f100460038049001b0314049810e80171a640038049000a00f406680570a1e131c29a87bf0f52003c0ff80910756122c63082c7013219cc081811d061e015417182a30af600fc0404005800e012400280cd019201640878057001600e4082811d001a07fc01080f4801b001c02480050192043c0068105023a022c29d853f007500360038049004a02a40038049000a016402b80cd001600e4064810f001a041408e400d809205342ea80788017001406680070092016402b85bb0192043c2668025176a04740058373001a02a40ff8011058e026405587ab07321eda006c00b06e60014064810f000e01245da811d026a116c28c8175019a1334012801303fe10240868325001a1cc417c809d077e011c2054013800a03240038049011614fc5da811d0a3200ea005c0050192043c0038049176a047409a805900ae0334012800b015207fc0088099024203d2005c00700922ed408e80050192116c28c80cd011614fc00581ff001a021c203400d800e01245da811d021a11a400280c9021e04d4066805900ae16ec29284cd07b214041ef809901560e6464b860908261e7c3d087a91712129c34e8342801714640934005800e0124012852b001e1364230801f0c5e001428c800d035a11bc1bf83150096077c0058017006e063c3a783e3008100360038049001e11840028025176a00b408985190026043c08e800d013a013c289846902ea149409a83250ff21e3c18e83730e461bdc203400580ee001c02484d9004a14ac007810f020a0474002808b004614ec00681ad08de1b4400581cb08b201bc0f5874f028a010400a80a304e5003602782ac800b001c024810f023a00a400281ff066e03d2002c007009200e408e801f0052003404c85110862027431784d9004a145c054808d000a03d41858538801b001c0878049023a003c0068061035900360ba8c3f0e6a1ea4006876d058d00a60038049023a043c011808b0a76001c024802500721a6404e8085003e18bc23084d9001e023c2888237013203d408983db086216f41858029035a002c046857b000a11642a98bcd17d618cc5f4402982ea14942348bff00e9008e37a84f118a1007e230800f00ae026c36d80b700a5007611b81128037029c0038049003606ac0d2811d021e04d40b88113003a033411b803301e603d200ec0b30c5e009c37a401b800e01244bc808a800f001c00d8979021d006e08a80eb000f001c0538115003606ac0cf8901005e043c04a802906922dac07a40078036001c08780c9001e007c30f801b000e043c064800f192e019400e401f8342046c03280a0800f045400d800700ae03d434c87bb11e206ac02840078ffa1e5c003401b913a0454007801b003e0134087807b00ae017c05387c5047608dc304809900461c8c61c879d00d6010c01a86128087006c026810f113a007c02f80a7022a01c403d805701be163c2888541023e02f402182e71799008e011889d022a065c02288fe80bf045411b84f5004501360d2801f80362cec026401b913a0454478801b12020134265805f014e0c1c1a3890d0a2203d40418057003e162a041c50302e6030429488fb013214342ec80890f79017e00d805f0099006e47881150036015c0d280e7021d01ee065875d014d01c618280f48087063444e804d0036015c09a8115001e0c241ab8239014e23c411d806b0069006e08a80cb0f2e029a003c0491202024c00380710132026c024882500f602bc1d680d9090e141435b808303d607a4021801a80f70124478834501d2025c47d4071818e01c2003c02f014e00a400340718b4e14041d6404f861603d2018c14d00720d3c02281fe80330ec45a0400585b60062001c0570ffa015c001800501320314228812b016a02b41f4809b00620364095803d011601c402784d7061e049462080d3021212140ae404f80e2135c092810b01a613bc06a85a68063045401e80cd01e21efc3d4843907d207fc048804f00f6122c63082c7174a2f5c01586730206062404f830f05ca2d6c5f180f50386036c1078030800b001404c400380ae026c30f80d9075a1e5c0a986ad007a0314095809300060504058830f023204dc07e81fe816b00e4222809881630eb42788501017600e2056c61d08920e6c27d80e30125025e22e8097010e07341d640a98a2e1bd4070403b824e0332016c6990f8a32fc14f8617030602a401d4013874a0322002c0ef002600140164003800603e2012c003004902ae00181108047))) (q (ReplayFast.packedGroup 2 0x44c0528031006500260d582fd01150016001862f004e001c0248001007a029c347801b0132048c22785cd021e1f7c08e81ff026a16a407a40018006029c0038049001e14bc0a7850f021e1f34089800100ae024c07a80090056001430b4001800e012400180a70a5e00bc0a7810f0a1e34643de868f0992) (q (ReplayFast.packedGroup 1 0x401e897b000e0124000803d0016000c053868f000a015c004811d021e13dc00e400b800e012400180a70d1e000401e800500ae002408e810f09ee) (ReplayFast.packedGroup 0 0x70092))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22357 : (runProg 6 (evenMask 217) (s22357,get4 s22357 0) p22357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1963 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 53] [40] 0 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h72 h78 h84 h87 h91 h95 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22357 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z999,(R (R Z5833 u62 62) u126 126),Z999,Z999⟩,Z1986,(R Z2781 u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R Z4688 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1229 87),(R Z6240 u16 16),(R u87 Z1229 87),(R u87 Z1229 87)⟩,Z2179,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z455,(R (R (R Z5185 u62 62) u78 78) u126 126),Z455,Z455⟩,⟨(R u60 Z1428 60),(R (R Z6628 u64 64) u95 95),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u109 Z2325 109),Z3339⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5406 u62 62) u84 84) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1769,(R Z7295 u16 16),Z1769,Z1769⟩,(R u49 Z2528 49),Z3620⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4116 u62 62) u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5964,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,Z2043,(R u87 Z2823 87)⟩,⟨⟨(R Z272 u22 22),Z4926,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u91 Z1283 91),Z6300,(R u91 Z1283 91),(R u91 Z1283 91)⟩,(R u43 Z2222 43),(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z499,Z5241,Z499,Z499⟩,⟨(R u30 Z1474 30),Z6779,(R u30 Z1474 30),(R u30 Z1474 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3417⟩,⟨⟨Z810,(R Z5494 u22 22),Z810,Z810⟩,⟨(R u107 Z1827 107),(R (R Z7375 u16 16) u95 95),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u49 Z2576 49),Z3683⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4362 u22 22) u62 62) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,(R Z6040 u16 16),Z1133,Z1133⟩,Z2077,(R Z2866 u64 64)⟩,⟨⟨(R u72 Z333 72),(R (R Z5019 u62 62) u126 126),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u30 Z1320 30),Z6404,(R u30 Z1320 30),(R u30 Z1320 30)⟩,(R u43 Z2244 43),(R Z3153 u126 126)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R Z5305 u62 62) u126 126),(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),(R Z6847 u64 64),(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,Z2481,Z3489⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5636 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1869,(R Z7452 u64 64),Z1869,Z1869⟩,(R u60 Z2648 60),Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4548 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1186 87),(R Z6108 u16 16),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u72 Z2093 72),Z2891⟩,⟨⟨(R u72 Z394 72),(R (R Z5084 u78 78) u84 84),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1354 u94 94),Z6480,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u45 Z2301 45),Z3310⟩,⟨⟨Z605,(R Z5372 u84 84),Z605,Z605⟩,⟨(R (R Z1673 u94 94) u95 95),(R Z7181 u16 16),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,(R u113 Z2508 113),Z3545⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5759 u62 62) u126 126),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),(R (R Z7747 u64 64) u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2714 113),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1003,(R (R Z5845 u62 62) u126 126),Z1003,Z1003⟩,Z1992,Z2787⟩,⟨⟨(R u1 Z213 1),(R (R Z4701 u62 62) u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1236 87),(R Z6256 u16 16),(R u87 Z1236 87),(R u87 Z1236 87)⟩,Z2202,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z470,(R Z5198 u84 84),Z470,Z470⟩,⟨(R u60 Z1432 60),Z6660,(R u60 Z1432 60),(R u60 Z1432 60)⟩,Z2329,Z3357⟩,⟨⟨(R u30 Z688 30),(R (R (R Z5413 u62 62) u84 84) u126 126),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1774,(R Z7305 u16 16),Z1774,Z1774⟩,(R u49 Z2532 49),Z3639⟩⟩,⟨⟨⟨Z35,(R Z4192 u84 84),Z35,Z35⟩,⟨(R u87 Z1071 87),Z5992,(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2048,(R u87 Z2831 87)⟩,⟨⟨(R u72 Z286 72),(R Z4947 u84 84),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u91 Z1292 91),Z6328,(R u91 Z1292 91),(R u91 Z1292 91)⟩,(R u107 Z2227 107),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z506 u78 78),Z5258,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1510,Z6788,Z1510,Z1510⟩,(R u109 (R u107 Z2419 107) 109),Z3436⟩,⟨⟨(R u72 Z820 72),(R (R (R Z5501 u22 22) u62 62) u126 126),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1841,(R Z7383 u16 16),Z1841,Z1841⟩,(R u113 Z2603 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4452,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u94 94),Z6056,(R Z1142 u94 94),(R Z1142 u94 94)⟩,Z2081,Z2873⟩,⟨⟨(R u87 Z342 87),(R (R Z5040 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u30 Z1326 30),Z6432,(R u30 Z1326 30),(R u30 Z1326 30)⟩,(R u60 (R u43 Z2248 43) 60),(R Z3235 u64 64)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R (R Z5317 u22 22) u84 84),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1582,Z6869,Z1582,Z1582⟩,Z2485,Z3496⟩,⟨⟨(R Z905 u22 22),(R (R Z5648 u62 62) u126 126),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1880,Z7526,Z1880,Z1880⟩,(R Z2675 u124 124),Z3764⟩⟩,⟨⟨⟨Z149,(R (R Z4584 u62 62) u126 126),Z149,Z149⟩,⟨(R (R u87 Z1195 87) u95 95),Z6148,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,(R u45 (R u43 Z2103 43) 45),(R u49 Z2902 49)⟩,⟨⟨(R u72 Z400 72),(R Z5117 u78 78),(R u72 Z400 72),(R u72 Z400 72)⟩,⟨(R u91 Z1389 91),Z6508,(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u45 Z2311 45),(R Z3314 u126 126)⟩,⟨⟨Z613,(R Z5378 u84 84),Z613,Z613⟩,⟨Z1678,Z7200,Z1678,Z1678⟩,(R u113 Z2512 113),Z3553⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5781 u62 62) u126 126),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1943,Z7755,Z1943,Z1943⟩,Z2734,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3884,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1007,(R (R Z5858 u62 62) u126 126),Z1007,Z1007⟩,Z2006,(R Z2810 u23 23)⟩,⟨⟨(R u65 Z227 65),(R (R Z4713 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u72 Z1243 72),(R Z6276 u16 16),(R u72 Z1243 72),(R u72 Z1243 72)⟩,Z2206,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z477,(R Z5203 u84 84),Z477,Z477⟩,⟨(R u91 Z1445 91),(R Z6708 u64 64),(R u91 Z1445 91),(R u91 Z1445 91)⟩,(R u45 Z2334 45),Z3378⟩,⟨⟨(R Z747 u16 16),(R Z5454 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1779,(R Z7338 u16 16),Z1779,Z1779⟩,(R u113 Z2552 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1083 87),Z6007,(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2052,Z2841⟩,⟨⟨Z315,(R (R (R Z4964 u22 22) u62 62) u126 126),Z315,Z315⟩,⟨Z1307,(R Z6348 u64 64),Z1307,Z1307⟩,(R u107 Z2235 107),(R u45 Z3121 45)⟩,⟨⟨(R Z511 u78 78),Z5271,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1516 u94 94) u95 95),Z6801,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,(R Z2456 u64 64),Z3454⟩,⟨⟨(R Z826 u78 78),Z5600,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1853,(R (R Z7391 u16 16) u64 64),Z1853,Z1853⟩,(R u113 Z2614 113),Z3719⟩⟩,⟨⟨⟨Z87,(R (R Z4464 u62 62) u126 126),Z87,Z87⟩,⟨(R Z1146 u94 94),(R Z6072 u95 95),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u72 Z2085 72),Z2880⟩,⟨⟨(R u72 Z381 72),Z5046,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1337,Z6453,Z1337,Z1337⟩,(R u60 (R u43 Z2252 43) 60),Z3258⟩,⟨⟨Z579,(R Z5348 u84 84),Z579,Z579⟩,⟨(R u30 Z1627 30),(R Z6873 u64 64),(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u49 Z2492 49),Z3503⟩,⟨⟨Z927,(R (R Z5715 u62 62) u126 126),Z927,Z927⟩,⟨Z1886,Z7649,Z1886,Z1886⟩,(R (R Z2679 u84 84) u124 124),Z3800⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4608,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R u87 Z1199 87) u95 95),(R Z6172 u16 16),(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,(R u109 (R u107 Z2139 107) 109),Z2942⟩,⟨⟨(R u72 Z404 72),(R (R (R Z5146 u62 62) u78 78) u126 126),(R u72 Z404 72),(R u72 Z404 72)⟩,⟨(R (R u91 Z1409 91) u95 95),Z6552,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,(R u109 Z2316 109),Z3318⟩,⟨⟨Z617,(R Z5383 u84 84),Z617,Z617⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7255,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2518 113),Z3598⟩,⟨⟨Z991,Z5791,Z991,Z991⟩,⟨Z1961,(R Z7765 u64 64),Z1961,Z1961⟩,(R (R Z2760 u22 22) u62 62),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1015,(R (R Z5868 u62 62) u126 126),Z1015,Z1015⟩,Z2021,Z2819⟩,⟨⟨(R u65 Z239 65),(R (R Z4732 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1278 u27 27),(R Z6288 u16 16),(R Z1278 u27 27),(R Z1278 u27 27)⟩,(R u43 Z2216 43),(R u107 (R u91 Z3044 91) 107)⟩,⟨⟨Z485,(R Z5216 u22 22),Z485,Z485⟩,⟨(R u30 Z1467 30),(R Z6764 u16 16),(R u30 Z1467 30),(R u30 Z1467 30)⟩,(R u109 Z2357 109),Z3403⟩,⟨⟨(R Z774 u95 95),(R Z5484 u22 22),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u43 Z1789 43),(R Z7357 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2556 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1125,Z6020,Z1125,Z1125⟩,Z2060,Z2853⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R Z4989 u62 62) u126 126),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u30 Z1314 30),Z6380,(R u30 Z1314 30),(R u30 Z1314 30)⟩,(R u107 Z2239 107),(R u109 Z3145 109)⟩,⟨⟨(R u43 Z525 43),(R (R Z5296 u62 62) u126 126),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1522 30),Z6824,(R u30 Z1522 30),(R u30 Z1522 30)⟩,(R (R Z2460 u16 16) u64 64),Z3464⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5607,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1861,Z7424,Z1861,Z1861⟩,Z2628,Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4516,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1178 87),Z6088,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2089,Z2886⟩,⟨⟨(R u72 Z389 72),(R Z5063 u78 78),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1347,Z6468,Z1347,Z1347⟩,(R u107 Z2273 107),(R Z3263 u95 95)⟩,⟨⟨(R Z590 u16 16),(R Z5366 u84 84),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1668,Z6996,Z1668,Z1668⟩,(R u49 Z2499 49),Z3519⟩,⟨⟨(R Z932 u84 84),(R (R Z5741 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1890,Z7673,Z1890,Z1890⟩,(R u49 Z2694 49),Z3814⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4644 u62 62) u126 126),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R (R (R Z1222 u8 8) u22 22) u23 23),Z6208,(R (R (R Z1222 u8 8) u22 22) u23 23),(R (R (R Z1222 u8 8) u22 22) u23 23)⟩,Z2175,(R u60 Z2962 60)⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5163 u62 62) u78 78) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z6612 u95 95),Z1413,Z1413⟩,(R u109 Z2321 109),Z3322⟩,⟨⟨(R u45 Z634 45),(R Z5396 u84 84),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1754,Z7278,Z1754,Z1754⟩,Z2522,Z3613⟩,⟨⟨Z995,(R (R Z5812 u62 62) u126 126),Z995,Z995⟩,⟨Z1965,(R Z7836 u64 64),Z1965,Z1965⟩,Z2772,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1000,(R (R Z5837 u62 62) u126 126),Z1000,Z1000⟩,Z1988,(R Z2782 u126 126)⟩,⟨⟨(R u1 Z200 1),Z4690,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 (R u72 Z1230 72) 87),(R Z6244 u16 16),(R u87 (R u72 Z1230 72) 87),(R u87 (R u72 Z1230 72) 87)⟩,Z2197,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z459,(R (R (R Z5188 u62 62) u78 78) u126 126),Z459,Z459⟩,⟨(R u60 Z1429 60),Z6640,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2326 109),Z3341⟩,⟨⟨(R u109 Z664 109),(R Z5407 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1770,(R Z7296 u16 16),Z1770,Z1770⟩,(R u49 Z2529 49),Z3632⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4152 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1067 u22 22),Z5972,(R Z1067 u22 22),(R Z1067 u22 22)⟩,Z2044,Z2827⟩,⟨⟨(R u72 Z276 72),(R (R Z4935 u62 62) u126 126),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u91 Z1284 91),Z6304,(R u91 Z1284 91),(R u91 Z1284 91)⟩,(R u43 Z2223 43),(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z500,Z5243,Z500,Z500⟩,⟨(R u30 Z1475 30),Z6781,(R u30 Z1475 30),(R u30 Z1475 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3432⟩,⟨⟨(R u72 Z811 72),(R Z5495 u22 22),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u107 Z1828 107),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2579 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4364 u22 22) u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,Z6044,Z1134,Z1134⟩,Z2078,Z2867⟩,⟨⟨(R u87 (R u72 Z334 72) 87),Z5023,(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨Z1321,(R Z6420 u95 95),Z1321,Z1321⟩,(R u60 (R u43 Z2245 43) 60),Z3211⟩,⟨⟨(R u107 Z551 107),(R (R Z5308 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u62 62),(R Z6857 u95 95),(R (R u30 (R Z1545 u22 22) 30) u62 62),(R (R u30 (R Z1545 u22 22) 30) u62 62)⟩,Z2482,Z3491⟩,⟨⟨Z883,(R (R Z5641 u62 62) u126 126),Z883,Z883⟩,⟨Z1875,(R Z7488 u64 64),Z1875,Z1875⟩,Z2651,Z3761⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4568,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1187 87),Z6112,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u72 Z2094 72),Z2892⟩,⟨⟨(R u72 Z396 72),(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1356 u94 94),Z6484,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u45 Z2307 45),(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z607,(R Z5373 u84 84),Z607,Z607⟩,⟨(R (R Z1674 u94 94) u95 95),(R Z7183 u16 16),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,(R u113 Z2509 113),Z3546⟩,⟨⟨(R Z959 u23 23),(R (R Z5766 u62 62) u126 126),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u109 Z1925 109),Z7748,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2720 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1004,(R (R Z5848 u62 62) u126 126),Z1004,Z1004⟩,Z1993,Z2793⟩,⟨⟨(R u65 Z221 65),(R (R Z4703 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 (R u72 Z1237 72) 87),(R (R Z6264 u16 16) u95 95),(R u87 (R u72 Z1237 72) 87),(R u87 (R u72 Z1237 72) 87)⟩,Z2203,Z2999⟩,⟨⟨Z471,(R Z5200 u84 84),Z471,Z471⟩,⟨(R u60 Z1433 60),Z6676,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 Z2330 45),Z3372⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5417 u62 62) u84 84) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1775,(R Z7333 u16 16),Z1775,Z1775⟩,(R u113 Z2549 113),Z3641⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4214,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1072 87),(R Z6000 u95 95),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2049,(R u87 Z2833 87)⟩,⟨⟨(R u72 Z289 72),(R (R (R Z4950 u62 62) u84 84) u126 126),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u91 Z1293 91),Z6332,(R u91 Z1293 91),(R u91 Z1293 91)⟩,(R u107 Z2228 107),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z507 u78 78),Z5259,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1513 u94 94) u95 95),Z6794,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,(R u109 (R u107 Z2420 107) 109),Z3437⟩,⟨⟨(R u72 Z821 72),(R (R (R Z5504 u22 22) u62 62) u126 126),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1847,(R Z7386 u16 16),Z1847,Z1847⟩,(R u113 Z2604 113),Z3712⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4461 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u94 94),Z6060,(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u72 Z2082 72),Z2874⟩,⟨⟨(R u87 Z345 87),Z5042,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1327,Z6444,Z1327,Z1327⟩,(R u43 Z2249 43),(R Z3236 u64 64)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R Z5319 u22 22) u84 84),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1588,Z6870,Z1588,Z1588⟩,Z2486,Z3498⟩,⟨⟨(R Z906 u22 22),Z5649,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1882,(R Z7530 u64 64),Z1882,Z1882⟩,(R (R Z2676 u84 84) u124 124),Z3765⟩⟩,⟨⟨⟨Z156,Z4588,Z156,Z156⟩,⟨(R (R u87 Z1196 87) u95 95),Z6152,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,(R u45 (R u43 Z2114 43) 45),(R u113 Z2924 113)⟩,⟨⟨(R u72 Z401 72),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨(R u91 Z1390 91),(R Z6540 u95 95),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u45 Z2312 45),(R Z3315 u124 124)⟩,⟨⟨Z614,(R (R (R Z5380 u62 62) u84 84) u126 126),Z614,Z614⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7233,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2513 113),Z3555⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5784 u62 62) u126 126),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1949,Z7756,Z1949,Z1949⟩,(R (R Z2756 u22 22) u62 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3885,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z5859,Z1008,Z1008⟩,Z2017,Z2815⟩,⟨⟨(R u65 Z231 65),(R (R Z4715 u62 62) u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u72 Z1247 72),(R Z6280 u16 16),(R u72 Z1247 72),(R u72 Z1247 72)⟩,(R u43 Z2212 43),(R u107 Z3037 107)⟩,⟨⟨Z478,(R Z5204 u84 84),Z478,Z478⟩,⟨Z1451,Z6725,Z1451,Z1451⟩,(R u45 Z2336 45),Z3380⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5462 u22 22) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,(R (R Z7342 u16 16) u64 64),Z1780,Z1780⟩,(R u113 Z2553 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4280 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1093,Z6008,Z1093,Z1093⟩,Z2054,Z2844⟩,⟨⟨Z318,Z4980,Z318,Z318⟩,⟨Z1309,Z6356,Z1309,Z1309⟩,(R u107 Z2236 107),(R u45 Z3124 45)⟩,⟨⟨Z512,(R (R Z5275 u62 62) u126 126),Z512,Z512⟩,⟨(R Z1517 u94 94),Z6812,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R Z2457 u16 16),Z3460⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5602,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1856,(R (R Z7397 u16 16) u64 64),Z1856,Z1856⟩,(R u113 Z2616 113),Z3733⟩⟩,⟨⟨⟨Z88,Z4465,Z88,Z88⟩,⟨(R Z1147 u94 94),Z6076,(R Z1147 u94 94),(R Z1147 u94 94)⟩,Z2086,Z2881⟩,⟨⟨(R u72 Z383 72),(R (R Z5049 u62 62) u126 126),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1341,Z6456,Z1341,Z1341⟩,(R u107 Z2269 107),(R Z3260 u95 95)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z5350 u62 62) u84 84) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z6941,Z1630,Z1630⟩,(R u49 Z2494 49),Z3506⟩,⟨⟨Z928,(R (R Z5723 u62 62) u126 126),Z928,Z928⟩,⟨Z1887,(R Z7651 u64 64),Z1887,Z1887⟩,(R (R Z2680 u84 84) u124 124),Z3810⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4616 u62 62) u126 126),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R u87 Z1200 87) u95 95),Z6184,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,(R u109 (R u107 Z2140 107) 109),Z2946⟩,⟨⟨(R u72 Z405 72),(R (R (R Z5155 u62 62) u78 78) u126 126),(R u72 Z405 72),(R u72 Z405 72)⟩,⟨(R u91 Z1410 91),Z6553,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u109 Z2317 109),Z3319⟩,⟨⟨Z618,(R Z5385 u84 84),Z618,Z618⟩,⟨Z1731,(R Z7256 u64 64),Z1731,Z1731⟩,(R u113 Z2519 113),Z3599⟩,⟨⟨Z992,(R (R Z5805 u62 62) u126 126),Z992,Z992⟩,⟨Z1962,(R Z7768 u64 64),Z1962,Z1962⟩,Z2763,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z5871 u62 62) u126 126),Z1042,Z1042⟩,Z2022,(R u87 Z2820 87)⟩,⟨⟨Z244,(R Z4911 u78 78),Z244,Z244⟩,⟨Z1279,(R (R Z6289 u16 16) u64 64),Z1279,Z1279⟩,(R u43 Z2217 43),(R u107 (R u91 Z3045 91) 107)⟩,⟨⟨Z488,(R (R (R Z5220 u22 22) u62 62) u126 126),Z488,Z488⟩,⟨(R u30 Z1468 30),(R Z6767 u16 16),(R u30 Z1468 30),(R u30 Z1468 30)⟩,(R u109 Z2360 109),Z3405⟩,⟨⟨(R Z775 u95 95),(R (R (R Z5486 u22 22) u62 62) u126 126),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1815 107),(R Z7360 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2557 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4308 u62 62) u84 84) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,Z6024,Z1127,Z1127⟩,Z2061,Z2859⟩,⟨⟨(R u72 Z330 72),Z4990,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1316,Z6384,Z1316,Z1316⟩,(R u107 Z2240 107),(R u109 Z3147 109)⟩,⟨⟨(R u107 Z542 107),Z5299,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u30 Z1525 30),Z6833,(R u30 Z1525 30),(R u30 Z1525 30)⟩,Z2477,Z3465⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5615 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1862,Z7429,Z1862,Z1862⟩,(R u60 Z2645 60),Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4545 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1180 87),Z6092,(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R u72 Z2090 72),Z2888⟩,⟨⟨(R u72 Z390 72),(R (R (R Z5071 u62 62) u78 78) u126 126),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1348,Z6469,Z1348,Z1348⟩,(R u107 Z2275 107),Z3298⟩,⟨⟨(R Z591 u16 16),(R Z5368 u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1669,Z7016,Z1669,Z1669⟩,(R u49 Z2505 49),Z3521⟩,⟨⟨(R Z933 u84 84),(R (R Z5745 u62 62) u126 126),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u45 Z1892 45),(R Z7677 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2708 113),Z3816⟩⟩,⟨⟨⟨Z182,Z4656,Z182,Z182⟩,⟨(R (R Z1223 u22 22) u23 23),Z6216,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,Z2176,(R Z2971 u62 62)⟩,⟨⟨Z429,(R (R (R Z5170 u62 62) u78 78) u126 126),Z429,Z429⟩,⟨Z1425,(R Z6616 u95 95),Z1425,Z1425⟩,(R u109 Z2322 109),Z3324⟩,⟨⟨(R u109 Z657 109),(R Z5398 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1755,Z7281,Z1755,Z1755⟩,(R u49 Z2523 49),Z3614⟩,⟨⟨Z996,(R (R Z5816 u62 62) u126 126),Z996,Z996⟩,⟨Z1967,(R Z7839 u64 64),Z1967,Z1967⟩,Z2773,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1001,(R (R Z5841 u62 62) u126 126),Z1001,Z1001⟩,Z1990,Z2783⟩,⟨⟨(R u1 Z206 1),Z4692,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1231 87),(R Z6248 u16 16),(R u87 Z1231 87),(R u87 Z1231 87)⟩,Z2198,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z460,(R (R (R Z5192 u62 62) u78 78) u126 126),Z460,Z460⟩,⟨Z1430,Z6648,Z1430,Z1430⟩,(R u109 Z2327 109),Z3351⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5410 u62 62) u84 84) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1771,(R Z7297 u16 16),Z1771,Z1771⟩,(R u49 Z2530 49),Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1068 u23 23),Z5980,(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2046,(R u87 Z2828 87)⟩,⟨⟨(R u72 Z277 72),Z4936,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1286,Z6312,Z1286,Z1286⟩,(R u43 Z2224 43),(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z501,(R (R Z5245 u62 62) u126 126),Z501,Z501⟩,⟨Z1477,Z6783,Z1477,Z1477⟩,(R u45 (R u43 Z2395 43) 45),Z3433⟩,⟨⟨(R u72 Z812 72),(R (R (R Z5497 u22 22) u62 62) u126 126),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1833,(R Z7377 u16 16),Z1833,Z1833⟩,(R u49 Z2588 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4425,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,Z6048,Z1137,Z1137⟩,(R u72 Z2079 72),Z2868⟩,⟨⟨(R u72 Z335 72),(R (R Z5027 u62 62) u126 126),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u30 Z1324 30),Z6424,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u43 Z2246 43),(R Z3232 u64 64)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z5309,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1575,(R (R Z6862 u64 64) u95 95),Z1575,Z1575⟩,Z2483,Z3493⟩,⟨⟨Z898,Z5642,Z898,Z898⟩,⟨Z1877,Z7502,Z1877,Z1877⟩,Z2660,Z3762⟩⟩,⟨⟨⟨Z139,Z4572,Z139,Z139⟩,⟨(R u87 Z1190 87),Z6124,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u72 Z2095 72),Z2893⟩,⟨⟨(R u72 Z397 72),(R (R Z5094 u22 22) u78 78),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1359 u94 94),Z6488,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u45 Z2309 45),(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z608,(R Z5375 u84 84),Z608,Z608⟩,⟨(R (R Z1675 u94 94) u95 95),(R Z7186 u16 16),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,(R u113 Z2510 113),Z3547⟩,⟨⟨(R Z960 u27 27),(R (R Z5772 u62 62) u126 126),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u109 Z1931 109),Z7749,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2726 113),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1005,(R (R Z5852 u62 62) u126 126),Z1005,Z1005⟩,Z1994,Z2795⟩,⟨⟨(R u65 Z225 65),(R (R Z4704 u62 62) u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u72 Z1241 72),(R Z6269 u16 16),(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2204,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨Z472,(R Z5201 u84 84),Z472,Z472⟩,⟨(R u91 Z1440 91),Z6684,(R u91 Z1440 91),(R u91 Z1440 91)⟩,(R u45 Z2331 45),Z3375⟩,⟨⟨Z724,(R Z5433 u22 22),Z724,Z724⟩,⟨Z1776,(R (R Z7335 u16 16) u95 95),Z1776,Z1776⟩,(R u113 Z2550 113),Z3652⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4216,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z6005,Z1076,Z1076⟩,Z2050,Z2834⟩,⟨⟨(R Z298 u78 78),(R Z4960 u22 22),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1296 91),Z6336,(R u91 Z1296 91),(R u91 Z1296 91)⟩,(R u107 Z2229 107),Z3105⟩,⟨⟨(R Z508 u78 78),Z5264,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R Z1514 u94 94) u95 95),Z6796,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,(R u109 (R u107 Z2421 107) 109),Z3439⟩,⟨⟨Z822,(R (R (R Z5508 u22 22) u62 62) u126 126),Z822,Z822⟩,⟨Z1849,(R (R Z7387 u16 16) u64 64),Z1849,Z1849⟩,(R u113 Z2605 113),Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4462 u62 62) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1144,Z6064,Z1144,Z1144⟩,Z2083,Z2877⟩,⟨⟨(R u87 Z346 87),Z5043,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1335,(R Z6448 u64 64),Z1335,Z1335⟩,(R u60 (R u43 Z2250 43) 60),Z3238⟩,⟨⟨Z565,(R (R (R (R Z5325 u22 22) u62 62) u84 84) u126 126),Z565,Z565⟩,⟨Z1625,Z6871,Z1625,Z1625⟩,(R u49 Z2490 49),Z3500⟩,⟨⟨(R Z908 u22 22),(R (R Z5652 u62 62) u126 126),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1884,Z7646,Z1884,Z1884⟩,(R Z2677 u84 84),Z3773⟩⟩,⟨⟨⟨Z161,Z4592,Z161,Z161⟩,⟨(R u87 Z1197 87),Z6156,(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u45 (R u43 Z2115 43) 45),(R u113 Z2928 113)⟩,⟨⟨(R u72 Z402 72),(R Z5126 u78 78),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R (R u91 Z1407 91) u95 95),Z6545,(R (R u91 Z1407 91) u95 95),(R (R u91 Z1407 91) u95 95)⟩,(R u109 Z2313 109),(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z615,(R Z5381 u84 84),Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7236,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2515 113),Z3557⟩,⟨⟨(R u91 Z982 91),(R (R Z5788 u62 62) u126 126),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1950,Z7759,Z1950,Z1950⟩,(R Z2757 u22 22),Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3966 u62 62) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1009,(R (R Z5862 u62 62) u126 126),Z1009,Z1009⟩,Z2018,(R u87 Z2817 87)⟩,⟨⟨(R u65 Z232 65),(R (R Z4716 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1275 u27 27),(R Z6284 u16 16),(R Z1275 u27 27),(R Z1275 u27 27)⟩,(R u43 Z2213 43),(R u107 (R u91 Z3041 91) 107)⟩,⟨⟨Z483,(R (R (R Z5206 u62 62) u84 84) u126 126),Z483,Z483⟩,⟨(R (R Z1465 u84 84) u124 124),Z6742,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,(R u45 Z2338 45),Z3382⟩,⟨⟨Z772,(R (R (R Z5471 u22 22) u62 62) u126 126),Z772,Z772⟩,⟨Z1781,(R Z7351 u16 16),Z1781,Z1781⟩,(R u113 Z2554 113),Z3660⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4296 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1122,Z6012,Z1122,Z1122⟩,Z2055,Z2847⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4985,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u30 Z1312 30),Z6364,(R u30 Z1312 30),(R u30 Z1312 30)⟩,(R u107 Z2237 107),(R u45 Z3125 45)⟩,⟨⟨(R u43 Z519 43),(R (R Z5283 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1518 u95 95),Z6819,(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R (R Z2458 u16 16) u64 64),Z3462⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5604,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1858,Z7399,Z1858,Z1858⟩,(R u113 Z2617 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4467,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1175 87),Z6080,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2087,Z2883⟩,⟨⟨(R u72 Z384 72),(R (R Z5052 u62 62) u126 126),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1342,(R Z6464 u95 95),Z1342,Z1342⟩,(R u107 Z2270 107),(R Z3261 u95 95)⟩,⟨⟨(R Z587 u16 16),(R Z5363 u84 84),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1636 30),Z6977,(R u30 Z1636 30),(R u30 Z1636 30)⟩,(R u49 Z2495 49),Z3512⟩,⟨⟨(R Z930 u84 84),(R (R Z5730 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1888,(R (R Z7666 u64 64) u95 95),Z1888,Z1888⟩,(R u49 Z2682 49),Z3811⟩⟩,⟨⟨⟨Z176,Z4628,Z176,Z176⟩,⟨Z1201,Z6188,Z1201,Z1201⟩,(R u109 (R u107 Z2141 107) 109),(R u60 Z2949 60)⟩,⟨⟨(R u1 Z408 1),(R Z5160 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u91 Z1411 91) u95 95),(R Z6604 u95 95),(R (R u91 Z1411 91) u95 95),(R (R u91 Z1411 91) u95 95)⟩,(R u109 Z2319 109),Z3320⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1742,(R (R Z7271 u64 64) u95 95),Z1742,Z1742⟩,(R u113 Z2520 113),Z3601⟩,⟨⟨Z993,Z5806,Z993,Z993⟩,⟨Z1963,(R Z7803 u95 95),Z1963,Z1963⟩,Z2764,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4113 u62 62) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5956,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,Z2035,Z2821⟩,⟨⟨Z247,(R (R (R Z4919 u62 62) u78 78) u126 126),Z247,Z247⟩,⟨(R Z1280 u27 27),(R (R Z6292 u16 16) u64 64),(R Z1280 u27 27),(R Z1280 u27 27)⟩,(R u43 Z2218 43),(R u60 Z3056 60)⟩,⟨⟨Z489,Z5238,Z489,Z489⟩,⟨(R u30 Z1470 30),(R Z6773 u16 16),(R u30 Z1470 30),(R u30 Z1470 30)⟩,Z2382,Z3412⟩,⟨⟨(R Z776 u95 95),(R Z5488 u22 22),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1818 107),(R (R Z7361 u16 16) u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2558 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4312 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,Z6032,Z1128,Z1128⟩,Z2063,(R Z2862 u64 64)⟩,⟨⟨(R u72 Z331 72),Z5002,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u30 Z1318 30),Z6388,(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u107 Z2241 107),(R u109 Z3150 109)⟩,⟨⟨(R u107 Z545 107),(R (R Z5301 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u30 Z1531 30),Z6842,(R u30 Z1531 30),(R u30 Z1531 30)⟩,Z2479,Z3467⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5623 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1863,Z7448,Z1863,Z1863⟩,(R u60 Z2646 60),Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4546 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1181 87),Z6096,(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R u72 Z2091 72),Z2889⟩,⟨⟨(R u72 Z392 72),(R (R Z5079 u78 78) u84 84),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1349,Z6472,Z1349,Z1349⟩,(R u107 Z2277 107),Z3299⟩,⟨⟨Z602,(R Z5369 u84 84),Z602,Z602⟩,⟨Z1671,Z7108,Z1671,Z1671⟩,(R u113 Z2506 113),Z3522⟩,⟨⟨Z934,(R (R Z5748 u62 62) u126 126),Z934,Z934⟩,⟨(R u45 Z1905 45),Z7691,(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u113 Z2712 113),Z3817⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R Z4668 u62 62) u126 126),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z6220,(R (R (R Z1224 u8 8) u22 22) u23 23),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,Z2177,Z2982⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5176 u62 62) u78 78) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 Z1426 60),(R Z6620 u95 95),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u109 Z2323 109),Z3325⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5401 u62 62) u84 84) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1756,Z7285,Z1756,Z1756⟩,(R u49 Z2526 49),Z3616⟩,⟨⟨Z997,(R (R Z5826 u62 62) u126 126),Z997,Z997⟩,⟨Z1975,(R Z7841 u64 64),Z1975,Z1975⟩,Z2776,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1002,Z5842,Z1002,Z1002⟩,Z1991,(R Z2785 u126 126)⟩,⟨⟨(R u1 Z211 1),Z4696,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 (R u72 Z1235 72) 87),(R Z6252 u16 16),(R u87 (R u72 Z1235 72) 87),(R u87 (R u72 Z1235 72) 87)⟩,Z2201,(R Z2996 u124 124)⟩,⟨⟨Z466,(R Z5197 u84 84),Z466,Z466⟩,⟨(R u60 Z1431 60),Z6653,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2328 109),Z3352⟩,⟨⟨Z676,(R Z5411 u84 84),Z676,Z676⟩,⟨Z1772,(R Z7302 u16 16),Z1772,Z1772⟩,(R u49 Z2531 49),Z3637⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z1070 87),Z5984,(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2047,Z2830⟩,⟨⟨(R u72 Z285 72),(R Z4939 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1287,(R Z6320 u95 95),Z1287,Z1287⟩,(R u43 Z2225 43),(R u60 Z3076 60)⟩,⟨⟨Z505,Z5246,Z505,Z505⟩,⟨Z1509,Z6787,Z1509,Z1509⟩,(R u109 (R u107 Z2409 107) 109),Z3434⟩,⟨⟨Z813,(R Z5498 u22 22),Z813,Z813⟩,⟨Z1837,(R Z7378 u16 16),Z1837,Z1837⟩,(R u113 Z2602 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1140,Z6052,Z1140,Z1140⟩,Z2080,Z2871⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z5034 u62 62) u126 126),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨(R u30 Z1325 30),Z6428,(R u30 Z1325 30),(R u30 Z1325 30)⟩,(R u43 Z2247 43),(R Z3234 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5312 u62 62) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,Z6863,Z1576,Z1576⟩,Z2484,Z3495⟩,⟨⟨(R Z904 u22 22),(R (R Z5645 u62 62) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1879,Z7507,Z1879,Z1879⟩,Z2666,Z3763⟩⟩,⟨⟨⟨Z141,(R (R Z4582 u62 62) u126 126),Z141,Z141⟩,⟨(R u87 Z1193 87),(R Z6140 u95 95),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2096,(R u49 Z2898 49)⟩,⟨⟨(R u72 Z399 72),(R (R (R (R Z5100 u22 22) u62 62) u78 78) u126 126),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R u91 Z1388 91),(R Z6504 u95 95),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u45 Z2310 45),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z612,(R Z5377 u84 84),Z612,Z612⟩,⟨(R Z1676 u95 95),Z7192,(R Z1676 u95 95),(R Z1676 u95 95)⟩,(R u113 Z2511 113),Z3550⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z5777 u62 62) u126 126),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1939,(R Z7753 u64 64),Z1939,Z1939⟩,Z2731,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1006,(R (R Z5855 u62 62) u126 126),Z1006,Z1006⟩,Z1995,(R Z2809 u23 23)⟩,⟨⟨(R u65 Z226 65),Z4708,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1242,(R Z6272 u16 16),Z1242,Z1242⟩,Z2205,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z475,(R Z5202 u84 84),Z475,Z475⟩,⟨(R u91 Z1442 91),Z6696,(R u91 Z1442 91),(R u91 Z1442 91)⟩,(R u45 Z2333 45),Z3376⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5441 u22 22) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1778,(R Z7337 u16 16),Z1778,Z1778⟩,(R u113 Z2551 113),Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4248 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z1082 87),Z6006,(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2051,Z2840⟩,⟨⟨Z300,(R Z4961 u22 22),Z300,Z300⟩,⟨Z1305,Z6340,Z1305,Z1305⟩,(R u107 Z2230 107),(R u45 Z3117 45)⟩,⟨⟨(R Z510 u78 78),(R (R Z5266 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1515 u94 94) u95 95),Z6800,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,Z2435,Z3452⟩,⟨⟨(R u72 Z823 72),Z5598,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1850,(R Z7390 u16 16),Z1850,Z1850⟩,(R u113 Z2613 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4463 u62 62) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u94 94),(R Z6070 u95 95),(R Z1145 u94 94),(R Z1145 u94 94)⟩,(R u72 Z2084 72),Z2879⟩,⟨⟨(R u72 Z380 72),(R (R Z5045 u62 62) u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1336,Z6452,Z1336,Z1336⟩,(R u43 Z2251 43),Z3239⟩,⟨⟨Z573,(R Z5347 u84 84),Z573,Z573⟩,⟨(R u30 Z1626 30),Z6872,(R u30 Z1626 30),(R u30 Z1626 30)⟩,(R u49 Z2491 49),Z3501⟩,⟨⟨Z926,Z5711,Z926,Z926⟩,⟨Z1885,Z7647,Z1885,Z1885⟩,(R (R Z2678 u84 84) u124 124),Z3774⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4604,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R u87 Z1198 87) u95 95),Z6160,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,(R u109 (R u107 Z2129 107) 109),(R u113 Z2937 113)⟩,⟨⟨(R u72 Z403 72),(R Z5138 u78 78),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R (R u91 Z1408 91) u95 95),Z6549,(R (R u91 Z1408 91) u95 95),(R (R u91 Z1408 91) u95 95)⟩,(R u109 Z2315 109),Z3317⟩,⟨⟨Z616,(R Z5382 u84 84),Z616,Z616⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7237 u64 64),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2516 113),Z3559⟩,⟨⟨Z990,Z5789,Z990,Z990⟩,⟨Z1953,(R Z7762 u64 64),Z1953,Z1953⟩,(R (R Z2759 u22 22) u62 62),Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4072,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1014,(R (R Z5864 u62 62) u126 126),Z1014,Z1014⟩,Z2020,Z2818⟩,⟨⟨(R u65 Z233 65),(R (R Z4730 u62 62) u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1276 u27 27),(R Z6286 u16 16),(R Z1276 u27 27),(R Z1276 u27 27)⟩,(R u43 Z2214 43),(R u107 Z3042 107)⟩,⟨⟨Z484,(R Z5207 u84 84),Z484,Z484⟩,⟨Z1466,Z6758,Z1466,Z1466⟩,(R u109 Z2356 109),Z3401⟩,⟨⟨(R Z773 u95 95),(R (R (R Z5479 u22 22) u62 62) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1782,(R (R Z7354 u16 16) u95 95),Z1782,Z1782⟩,(R u113 Z2555 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4300 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1124,Z6016,Z1124,Z1124⟩,Z2057,Z2850⟩,⟨⟨(R u72 Z328 72),Z4986,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u30 Z1313 30),(R Z6372 u95 95),(R u30 Z1313 30),(R u30 Z1313 30)⟩,(R u107 Z2238 107),(R u109 Z3143 109)⟩,⟨⟨(R u43 Z521 43),(R (R Z5290 u62 62) u126 126),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u30 Z1520 30),Z6823,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R (R Z2459 u16 16) u64 64),Z3463⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5606 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1859,Z7406,Z1859,Z1859⟩,Z2626,Z3737⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4514,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1177 87),Z6084,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R u72 Z2088 72),Z2884⟩,⟨⟨(R u72 Z388 72),(R (R Z5056 u62 62) u126 126),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1343,Z6466,Z1343,Z1343⟩,(R u107 Z2272 107),(R Z3262 u95 95)⟩,⟨⟨(R Z588 u16 16),(R Z5365 u84 84),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6987,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2496 49),Z3517⟩,⟨⟨(R Z931 u84 84),(R (R Z5736 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1889,Z7667,Z1889,Z1889⟩,(R u49 Z2688 49),Z3813⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4636,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1219,(R Z6204 u95 95),Z1219,Z1219⟩,Z2155,(R u60 Z2960 60)⟩,⟨⟨(R u1 Z411 1),(R Z5161 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u91 Z1412 91) u95 95),(R Z6608 u95 95),(R (R u91 Z1412 91) u95 95),(R (R u91 Z1412 91) u95 95)⟩,(R u109 Z2320 109),Z3321⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5395 u62 62) u84 84) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1749,Z7276,Z1749,Z1749⟩,(R u113 Z2521 113),Z3602⟩,⟨⟨Z994,(R (R Z5809 u62 62) u126 126),Z994,Z994⟩,⟨Z1964,Z7833,Z1964,Z1964⟩,Z2770,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4115 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5960,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,Z2041,(R u87 Z2822 87)⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z4924,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨(R u91 Z1281 91),Z6296,(R u91 Z1281 91),(R u91 Z1281 91)⟩,(R u43 Z2221 43),(R u60 Z3067 60)⟩,⟨⟨Z495,Z5240,Z495,Z495⟩,⟨(R u30 Z1471 30),(R Z6774 u16 16),(R u30 Z1471 30),(R u30 Z1471 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3415⟩,⟨⟨(R u72 Z808 72),(R (R (R Z5492 u22 22) u62 62) u126 126),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u107 Z1819 107),(R (R Z7372 u16 16) u95 95),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2575,Z3682⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4361 u22 22) u62 62) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,Z6036,Z1131,Z1131⟩,Z2066,(R Z2865 u64 64)⟩,⟨⟨(R u87 (R u72 Z332 72) 87),(R (R Z5010 u62 62) u126 126),(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u30 Z1319 30),Z6392,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u43 Z2243 43),(R u109 Z3151 109)⟩,⟨⟨(R u107 Z547 107),Z5302,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u30 (R Z1540 u22 22) 30),Z6843,(R u30 (R Z1540 u22 22) 30),(R u30 (R Z1540 u22 22) 30)⟩,Z2480,Z3488⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5630 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1866,Z7451,Z1866,Z1866⟩,Z2647,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4547 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1184 87),(R Z6100 u64 64),(R u87 Z1184 87),(R u87 Z1184 87)⟩,Z2092,Z2890⟩,⟨⟨(R u72 Z393 72),(R (R Z5083 u78 78) u84 84),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1353,Z6476,Z1353,Z1353⟩,(R u45 Z2300 45),Z3300⟩,⟨⟨Z603,(R (R (R Z5371 u62 62) u84 84) u126 126),Z603,Z603⟩,⟨(R (R Z1672 u94 94) u95 95),(R Z7178 u16 16),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,(R u113 Z2507 113),Z3525⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z5752 u62 62) u126 126),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u109 Z1918 109),(R Z7742 u95 95),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2713 113),Z3818⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z4686 u62 62) u126 126),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1225 u8 8) u22 22) u23 23),(R Z6236 u16 16),(R (R (R Z1225 u8 8) u22 22) u23 23),(R (R (R Z1225 u8 8) u22 22) u23 23)⟩,Z2178,Z2992⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5181 u62 62) u78 78) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R Z6624 u95 95),Z1427,Z1427⟩,(R u109 Z2324 109),Z3328⟩,⟨⟨(R u109 Z660 109),(R Z5402 u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1768,(R Z7292 u64 64),Z1768,Z1768⟩,(R u49 Z2527 49),Z3618⟩,⟨⟨Z998,(R (R Z5830 u62 62) u126 126),Z998,Z998⟩,Z1985,Z2779,Z3863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22357 ok22357)
