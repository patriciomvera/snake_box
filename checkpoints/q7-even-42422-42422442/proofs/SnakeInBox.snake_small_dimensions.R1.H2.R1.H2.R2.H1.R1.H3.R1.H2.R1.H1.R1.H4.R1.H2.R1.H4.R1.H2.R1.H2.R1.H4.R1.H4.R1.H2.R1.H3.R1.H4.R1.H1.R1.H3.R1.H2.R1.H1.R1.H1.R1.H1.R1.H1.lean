import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34441 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 127551939608612) (lf 57349)) (node (lf 31338833158153) (lf 774702703086764056) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747289221) (lf 131948912312384) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 747675606019325964) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261177481) (lf 3440993) (lf 7010564482205951082538) (lf 110512261177481)) (node (lf 26941189316623) (lf 4295442462) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1004417075643023374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1071954575231434764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398537) (lf 13087244318) (lf 1098986069003108400) (lf 44533509398537)) (node (lf 7852154917) (lf 1080956277062369320) (lf 7852154917) (lf 7852154917)) (node (lf 1080978823360118984) (lf 1004417078058942514) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 132507192107217) (lf 936826796409225230) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14832607381) (lf 756683908678221840) (lf 9003074058645175894072) (lf 14832607381)) (node (lf 8389107771) (lf 1080959576402952238) (lf 8389107771) (lf 8389107771)) (node (lf 1007709) (lf 882780298319003656) (lf 1007709) (lf 1007709)) (node (lf 114852675792886373586534460) (lf 1044926379994693668) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1089541) (lf 3359031) (lf 882796790993518630) (lf 1089541)) (node (lf 1400875) (lf 83569326637080) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 927853679867445324) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 93461307228172) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624500363) (lf 3342701) (lf 9002866885365735079978) (lf 13624500363)) (node (lf 131403384971431) (lf 139646432968734) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556239) (lf 122608297689124) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 936853181466918924) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5704425491) (lf 112163272884288) (lf 6936804531906789441586) (lf 5704425491)) (node (lf 1499191) (lf 783720897457799212) (lf 1499191) (lf 1499191)) (node (lf 102762974726246480931749908) (lf 103362683625532) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16846315699) (lf 6272640663966070390804) (lf 16846315699) (lf 16846315699))) (node (node (lf 6509764625) (lf 819734305340571664) (lf 1071960073998024764) (lf 6509764625)) (node (lf 69823350956079) (lf 1080963973644025910) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056403) (lf 8781415865796572561416) (lf 2056403) (lf 2056403)) (node (lf 70927023841377) (lf 104457765781540) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 8560118003799113007142) (lf 2617368583)) (node (lf 33538393350187) (lf 954846692208443416) (lf 33538393350187) (lf 33538393350187)) (node (lf 128107132035269) (lf 116556554829908) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 846767993437601804) (lf 15638241481) (lf 15638241481))) (node (node (lf 81605370723245044590043146) (lf 3441021) (lf 936846584397054000) (lf 81605370723245044590043146)) (node (lf 62125695688745) (lf 113258019799070) (lf 62125695688745) (lf 62125695688745)) (node (lf 8781650092016033906830) (lf 1044951123167608870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452463) (lf 7010429358823966933006) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3691175943) (lf 131954482479200) (lf 9002866889763781591090) (lf 3691175943)) (node (lf 135802505322675) (lf 1144008871808335916) (lf 135802505322675) (lf 135802505322675)) (node (lf 581655) (lf 1099005867393450088) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 6936777493816350752788) (lf 17114783987) (lf 17114783987))) (node (node (lf 88858040197222780681601030) (lf 900799096754339856) (lf 9002947964452679057476) (lf 88858040197222780681601030)) (node (lf 17047216310) (lf 1144026463994478650) (lf 17047216310) (lf 17047216310)) (node (lf 794719) (lf 801715509052981256) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443)))) (node (node (node (lf 79790579942186610048679940) (lf 3539279) (lf 936839990548758566) (lf 79790579942186610048679940)) (node (lf 59927477723173) (lf 94562295316510) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181279307) (lf 1004407179635572744) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 93467078639628) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973581) (lf 918841536568459288) (lf 1044938474622779440) (lf 1140973581)) (node (lf 3691405331) (lf 7600842277067709333544) (lf 3691405331) (lf 3691405331)) (node (lf 53331750395921) (lf 116010422517808) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856913457) (lf 78073915899918) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 119307280490633) (lf 819734300642754576) (lf 8560136028093227171896) (lf 119307280490633)) (node (lf 3825541145) (lf 819750793585803310) (lf 3825541145) (lf 3825541145)) (node (lf 2023575) (lf 74775380721672) (lf 2023575) (lf 2023575)) (node (lf 135255501242552) (lf 7231979442191768993812) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1035927981128999046) (lf 819738698689265688) (lf 1062977063999078504) (lf 1035927981128999046)) (node (lf 96718788228421268288241712) (lf 1144024264971190336) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1876163) (lf 855758704581525512) (lf 1876163) (lf 1876163)) (node (lf 3227925) (lf 1098981670956531748) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 130850474541092) (lf 77978150488493595035746308)) (node (lf 57728186064937) (lf 783709901938868248) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670170696942895236) (lf 1144046255204073536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 846754799297871884) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454313395251101828) (lf 3195235) (lf 9002812842170206535722) (lf 7379454313395251101828)) (node (lf 61026184060943) (lf 116553870163998) (lf 61026184060943) (lf 61026184060943)) (node (lf 130305886871749) (lf 122605479657492) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307497500845) (lf 936849882931986444) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 114358941237384) (lf 918841537910636588) (lf 1071971067906097200) (lf 114358941237384)) (node (lf 7852236857) (lf 900812290893873192) (lf 7852236857) (lf 7852236857)) (node (lf 1080978823225868432) (lf 116010423156786) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507124990184) (lf 765693303332306964) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 14765490330) (lf 7527046280379342618640) (lf 7674701321951836094524) (lf 14765490330)) (node (lf 68723839311917) (lf 1144014369366425654) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007643) (lf 1098953083654012936) (lf 1007643) (lf 1007643)) (node (lf 115457138711704186634616894) (lf 828755793682972708) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1098969576328527910) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 927825091357048856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 954875277631717452) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 103358119837708) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887797105876965343236) (lf 3408241) (lf 8560226092389193351210) (lf 9887797105876965343236)) (node (lf 105015105872015) (lf 109957605818398) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929432590) (lf 127558314950692) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735787) (lf 1071964470836232204) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268876947) (lf 6442999872) (lf 8707691962986127622194) (lf 10268876947)) (node (lf 93696104730989123407855638) (lf 819749696624312364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1004410481794383934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7852564565) (lf 6567806583544469602324) (lf 7852564565) (lf 7852564565))) (node (node (lf 319523) (lf 1080943082922786832) (lf 8781532989073698357310) (lf 319523)) (node (lf 69823216705591) (lf 109955995140154) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 846751500763267080) (lf 2056347) (lf 2056347)) (node (lf 70927023611969) (lf 129749620228132) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 13355786375) (lf 3375433) (lf 7674692302657953431590) (lf 13355786375)) (node (lf 24741897609229) (lf 1143997876692549656) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595131529) (lf 131949717749856) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1071947978161569804) (lf 15638012073) (lf 15638012073))) (node (node (lf 113809185431687) (lf 3383707) (lf 97865125216304) (lf 113809185431687)) (node (lf 35737416605737) (lf 116556554731550) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434573) (lf 950357389318963242) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762366017710) (lf 846754799298052110) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12282159251) (lf 139651063988320) (lf 8560226096787239862322) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 900814491796176940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827033) (lf 134154579607668) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 9002812830075578630164) (lf 16577781943) (lf 16577781943))) (node (node (lf 100617059377319) (lf 8855355968876922372112) (lf 1062957272789778500) (lf 100617059377319)) (node (lf 4362592317) (lf 116554675683386) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 8560117987306438590472) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 882806686598234148) (lf 3178761) (lf 3178761)))) (node (node (node (lf 84122371432583) (lf 3473749) (lf 9003083055948826001446) (lf 84122371432583)) (node (lf 12617883818) (lf 819750793317302302) (lf 12617883818) (lf 12617883818)) (node (lf 15772278987) (lf 1044957718224109576) (lf 15772278987) (lf 15772278987)) (node (lf 68727060930667) (lf 104457765781516) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 26939175854089) (lf 1144021517937393688) (lf 103362683437104) (lf 26939175854089)) (node (lf 16241836211) (lf 9371729708147047514152) (lf 16241836211) (lf 16241836211)) (node (lf 62127843385361) (lf 122608297689136) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 9002839848374808018958) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 972861642219094152) (lf 918813493921300496) (lf 8781505964177399201848) (lf 972861642219094152)) (node (lf 12416524441) (lf 95663954542638) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 7674485120582419595272) (lf 5973385289) (lf 5973385289)) (node (lf 8389615675) (lf 7674728321559367811092) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338833174565) (lf 918817891967811608) (lf 1071986462277091436) (lf 31338833174565)) (node (lf 1663171) (lf 1080976068271767616) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 882780302345797640) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 1044939574134423588) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 6936741474914936373286) (lf 1597573)) (node (lf 128105521160359) (lf 783709906368053272) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302181895) (lf 8855355999663247949896) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 78073915621388) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3211625) (lf 7674674290458467172394) (lf 1138699)) (node (lf 61027123585067) (lf 139646432919582) (lf 61027123585067) (lf 61027123585067)) (node (lf 130306960629957) (lf 14160363556) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 855787287454646284) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10134659219) (lf 107214061174830) (lf 1071984262045827120) (lf 10134659219)) (node (lf 4093943829) (lf 9371873823335123632168) (lf 4093943829) (lf 4093943829)) (node (lf 1728707) (lf 1004417078461595704) (lf 1728707) (lf 1728707)) (node (lf 132506990739664) (lf 846758097832935444) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 86441664369572064459407374) (lf 783705506442493968) (lf 7674728343549600366652) (lf 86441664369572064459407374)) (node (lf 35738356244535) (lf 100062001102902) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810635) (lf 6936723444023752441864) (lf 1810635) (lf 1810635)) (node (lf 140204578824383) (lf 936842186350477348) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 7231925408891845099558) (lf 4630683653)) (node (lf 129204227498123) (lf 83571205734424) (lf 129204227498123) (lf 129204227498123)) (node (lf 99135754527527676485877768) (lf 1080976069077368908) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960349040680) (lf 127550328438796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887797121270329483268) (lf 3424627) (lf 1044928580629102634) (lf 9887797121270329483268)) (node (lf 855780147877691534) (lf 954875276826345502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912858267791) (lf 14161018916) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192058063) (lf 1098992666072973324) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295441557) (lf 139651063988288) (lf 7674692309255023198258) (lf 14295441557)) (node (lf 101717107957911) (lf 94566321963052) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 1071979319612260414) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023543) (lf 9002776801278559600660) (lf 2023543) (lf 2023543))) (node (node (lf 2751766533) (lf 927820693310537744) (lf 8707908142365311565886) (lf 2751766533)) (node (lf 34638307647519) (lf 6442975290) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321741) (lf 1044909887320358920) (lf 6510321741) (lf 6510321741)) (node (lf 70926084087873) (lf 828760191729549348) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11208417415) (lf 3375437) (lf 7231979452087373643814) (lf 11208417415)) (node (lf 59926403964941) (lf 92362869375006) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 1004380791356112904) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 801734195516096524) (lf 7315742763) (lf 7315742763))) (node (node (lf 783705509597364358) (lf 3506559) (lf 936849882931986480) (lf 783705509597364358)) (node (lf 62126769446929) (lf 131949717749790) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535523123217) (lf 950367284923760682) (lf 44535523123217) (lf 44535523123217)) (node (lf 9372022478413690945710) (lf 6936741461720796839950) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1677893641) (lf 6715299469142098378768) (lf 8781695112063214223410) (lf 1677893641)) (node (lf 9076653868811560468630) (lf 927836087681400876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728711) (lf 74770012012552) (lf 1728711) (lf 1728711)) (node (lf 16443580633) (lf 7674674278363839266836) (lf 16443580633) (lf 16443580633))) (node (node (lf 127004935774343) (lf 1080943082923098128) (lf 8781695128555888640080) (lf 127004935774343)) (node (lf 8657575999) (lf 131949717749818) (lf 8657575999) (lf 8657575999)) (node (lf 843877) (lf 7674692286165279014920) (lf 843877) (lf 843877)) (node (lf 3178765) (lf 1071957873766367268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110511187370119) (lf 3490135) (lf 846770192460939306) (lf 110511187370119)) (node (lf 129754989961386) (lf 95665833492510) (lf 129754989961386) (lf 129754989961386)) (node (lf 1679437) (lf 116011227922444) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 129749620228108) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1140957193) (lf 13086703646) (lf 1062953972912341040) (lf 1140957193)) (node (lf 4094107699) (lf 92363272175656) (lf 4094107699) (lf 4094107699)) (node (lf 114912858316945) (lf 127557509644336) (lf 114912858316945) (lf 114912858316945)) (node (lf 70926084153425) (lf 8560136005003482988558) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 972878684850651272) (lf 1080943082922557456) (lf 8560172056890246201400) (lf 972878684850651272)) (node (lf 94902964506261946789871642) (lf 95663954591790) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 5973286937) (lf 7674512142180183867400) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 9003074038853966594068) (lf 17114816747) (lf 17114816747))) (node (node (lf 26940786663433) (lf 1080947480969068568) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 113256140750912) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 9002947931467330224136) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 936856480001851428) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 801731996492890150) (lf 1204363)) (node (lf 127555698237606) (lf 819738701508034584) (lf 127555698237606) (lf 127555698237606)) (node (lf 15503843527) (lf 1080973869248675912) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 882786895388639244) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403045515) (lf 3178861) (lf 8707709972986590625834) (lf 10403045515)) (node (lf 61026049777679) (lf 116553870213150) (lf 61026049777679) (lf 61026049777679)) (node (lf 1062970472097464516) (lf 122607894986788) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 69826572574767) (lf 1062952873400696844) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013723795) (lf 13086752826) (lf 129750962896944) (lf 12013723795)) (node (lf 11363464596172407341076) (lf 1144006672785342504) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 64327135043605) (lf 116010825809976) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846332147) (lf 1044916484390027284) (lf 16846332147) (lf 16846332147))) (node (node (lf 4362330129) (lf 819734300911386640) (lf 9002947960054632546364) (lf 4362330129)) (node (lf 35738356211759) (lf 900819987475267638) (lf 35738356211759) (lf 35738356211759)) (node (lf 1827019) (lf 747672313524437000) (lf 1827019) (lf 1827019)) (node (lf 1148555359906676926) (lf 93467078639652) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 801732001727397926) (lf 13221666949)) (node (lf 128654404575370) (lf 918817893310365720) (lf 128654404575370) (lf 128654404575370)) (node (lf 110514274869385) (lf 1144027563506270286) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 8590229516) (lf 16175145191) (lf 16175145191))) (node (node (lf 43433863553039) (lf 3219847) (lf 828760191729549360) (lf 43433863553039)) (node (lf 1071961176664227982) (lf 1144026463994478622) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781650092566125297862) (lf 1004403883113906214) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 129750962896908) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1237015) (lf 1080976073842098252) (lf 7674701316454277955634) (lf 1237015)) (node (lf 101717107859607) (lf 954857684640202796) (lf 101717107859607) (lf 101717107859607)) (node (lf 680007) (lf 1044957723055947856) (lf 680007) (lf 680007)) (node (lf 2023667) (lf 1044916484390125588) (lf 2023667) (lf 2023667))) (node (node (lf 30239724216359) (lf 79173159223312) (lf 1062953974254895166) (lf 30239724216359)) (node (lf 96114251527134608856825886) (lf 109957605818426) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 8389369933) (lf 6936777487219280986120) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 936846584397053988) (lf 3195139) (lf 3195139)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 8560172046994641551398) (lf 22541666230281)) (node (lf 33538393350157) (lf 1080956277062172702) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 950352988990685192) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 936842186350477324) (lf 15906726091) (lf 15906726091))) (node (node (lf 927837190414786694) (lf 107212048171024) (lf 101163660148784) (lf 927837190414786694)) (node (lf 91882494649641645491191824) (lf 774711501327269928) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 1071972721200316458) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 882783596853985294) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 84122774184073) (lf 684626316519211024) (lf 1071954576439885874) (lf 84122774184073)) (node (lf 3825655833) (lf 94566322274348) (lf 3825655833) (lf 3825655833)) (node (lf 2023647) (lf 855758700151930888) (lf 2023647) (lf 2023647)) (node (lf 135256306680024) (lf 7010609506107596963860) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 127005875298439) (lf 9372026932528314974224) (lf 1062963869859545168) (lf 127005875298439)) (node (lf 4362543153) (lf 954873077803057216) (lf 4362543153) (lf 4362543153)) (node (lf 106994141370981130044981282) (lf 7231979435594699227144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326221) (lf 882808885621522468) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110510650499205) (lf 3490139) (lf 1062942977795948586) (lf 110510650499205)) (node (lf 34637904994347) (lf 100062001020958) (lf 34637904994347) (lf 34637904994347)) (node (lf 44535388872717) (lf 950352989393338382) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630434348) (lf 828760191729549324) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 5435957261) (lf 113262784528414) (lf 936856480001851440) (lf 5435957261)) (node (lf 4094058533) (lf 918826688061112360) (lf 4094058533) (lf 4094058533)) (node (lf 132505178579145) (lf 950360688390766642) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225898279995991998988336) (lf 8560145012202737745934) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 3959676955) (lf 756683906530738192) (lf 9002947957855609290808) (lf 3959676955)) (node (lf 1548349) (lf 954858784957300782) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 801715503818375176) (lf 1777865) (lf 1777865)) (node (lf 114852675792889672658419772) (lf 828753594659684388) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57727112241161) (lf 6715371531134182948888) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713432342661) (lf 116554675683392) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 1062924287440945160) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 1071971067906097188) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 1099008059235991588) (lf 90117)) (node (lf 57728185999397) (lf 774702705234247704) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172896167502018) (lf 8322285632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 78068546912268) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 3473761) (lf 7231925411090868355114) (lf 110512261243017)) (node (lf 61026184060967) (lf 109955995090974) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 1071979316391034894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507057823949) (lf 1098976173398310924) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5436219409) (lf 139651063988254) (lf 107760730013744) (lf 5436219409)) (node (lf 7852154901) (lf 92367298756648) (lf 7852154901) (lf 7852154901)) (node (lf 941365585509941392) (lf 1044951123972915250) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507192074449) (lf 1062927585975828494) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12617728148) (lf 756683910557270032) (lf 1062950675720011832) (lf 12617728148)) (node (lf 68723570860077) (lf 1144009971320455214) (lf 68723570860077) (lf 68723570860077)) (node (lf 761883) (lf 936823494652755976) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 91268055351332) (lf 2089087) (lf 2089087)))) (node (node (node (lf 872488965) (lf 3408183) (lf 936839987327270950) (lf 872488965)) (node (lf 32438747504683) (lf 83571205685272) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453641) (lf 8855365009061525962828) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911047) (lf 3221520396) (lf 16040911047) (lf 16040911047))) (node (node (lf 909820593553129611) (lf 3162479) (lf 855777396279197738) (lf 909820593553129611)) (node (lf 105015105904783) (lf 918844280247222302) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929465414) (lf 116012436029476) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110621361578709332567834670) (lf 1044939574134423564) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 5704458261) (lf 113262784528448) (lf 7010591508201761865778) (lf 5704458261)) (node (lf 34638307680295) (lf 783720899605282860) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771093) (lf 116011094245436) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 6567788569145960087572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6510092313) (lf 9371765723749927010320) (lf 1098981671762296892) (lf 6510092313)) (node (lf 69823350956063) (lf 100063880413238) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728667) (lf 765686712033951752) (lf 1728667) (lf 1728667)) (node (lf 70927023841345) (lf 107756703318052) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9002839861568947552294) (lf 9597689991)) (node (lf 26941055131661) (lf 1080947480969609240) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455598217) (lf 1144030862041153620) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 882796790993436684) (lf 15638241449) (lf 15638241449))) (node (node (lf 96216999387275) (lf 3506557) (lf 1044932977064558640) (lf 96216999387275)) (node (lf 35737416622097) (lf 1144027563506122782) (lf 35737416622097) (lf 35737416622097)) (node (lf 1712209) (lf 1044957720237375526) (lf 1712209) (lf 1712209)) (node (lf 131407143362735) (lf 9002677718788222386190) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 10268893331) (lf 8322285603) (lf 855781794325708850) (lf 10268893331)) (node (lf 105015642742935) (lf 7527172396562072010796) (lf 105015642742935) (lf 105015642742935)) (node (lf 974871) (lf 127558315147368) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 7010564470111323176980) (lf 16577880247) (lf 16577880247))) (node (node (lf 88859811120685952419553314) (lf 8855337954478412857360) (lf 936856483223175236) (lf 88859811120685952419553314)) (node (lf 17047216302) (lf 113256140750906) (lf 17047216302) (lf 17047216302)) (node (lf 778319) (lf 6936804508817045258248) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 97865125216292) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79791760605864921497911300) (lf 3375445) (lf 8781695105466144456742) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 954857684640038942) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 950373879711924232) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 97859890708492) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854093) (lf 107212585041944) (lf 1062952873400696880) (lf 26939175854093)) (node (lf 7717969971) (lf 783718700582027304) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418129) (lf 122607894986800) (lf 62127843418129) (lf 62127843418129)) (node (lf 70926084202545) (lf 6789203537927871021070) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 119309428007061) (lf 79168729759760) (lf 9002857885863061717048) (lf 119309428007061)) (node (lf 101717107875993) (lf 819750793988456494) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002143725928598) (lf 639585916293333000) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 134155989614776) (lf 7674701299961603538964) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 1035927981531652230) (lf 83566776270872) (lf 9003083092232709718120) (lf 1035927981531652230)) (node (lf 565315) (lf 927853678659469376) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 7674728314962298044424) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 103362683437092) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 134149009473572) (lf 1106053)) (node (lf 57727649128457) (lf 783709902341521432) (lf 57727649128457) (lf 57727649128457)) (node (lf 8412670172895966150788) (lf 139646433460288) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 855761998686830604) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793297612932) (lf 3309923) (lf 801734200750653482) (lf 7379454317793297612932)) (node (lf 34637770743847) (lf 6442926110) (lf 34637770743847) (lf 34637770743847)) (node (lf 121510062301381) (lf 122606686879780) (lf 121510062301381) (lf 121510062301381)) (node (lf 1080994218402152652) (lf 1044936275599491084) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13959831694) (lf 107213927219244) (lf 1098992666072973360) (lf 13959831694)) (node (lf 3825508373) (lf 8855337967672552390696) (lf 3825508373) (lf 3825508373)) (node (lf 696403) (lf 122607492923442) (lf 696403) (lf 696403)) (node (lf 1085498367919587536) (lf 81367081975828) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120958896783508) (lf 774698307187736592) (lf 8560145037491505184828) (lf 120958896783508)) (node (lf 8389107757) (lf 900819985864589366) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608356753915930) (lf 74775380918280) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 115457138711704186097745982) (lf 846770192460890148) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 91268055433254) (lf 2483134469)) (node (lf 90068884532266470469812234) (lf 954846689523925016) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729796874249) (lf 1080976068271931468) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 104457765683212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 3457393) (lf 936842189572014122) (lf 81000834017446539126980612)) (node (lf 131404458746023) (lf 1080973869248479262) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644899552838074382) (lf 130856044576804) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192090831) (lf 1098986069003108364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235091) (lf 13087014976) (lf 9002839868166017318962) (lf 117108257235091)) (node (lf 93696104730989123407757334) (lf 819749698503360556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1044951124778221630) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 7010528441314304147476) (lf 16443662549) (lf 16443662549))) (node (node (lf 352291) (lf 79173159174160) (lf 882809989159747646) (lf 352291)) (node (lf 34638576082975) (lf 112155286831162) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956932425629850) (lf 855758700152225800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 70926889525345) (lf 130849266073636) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 10134610055) (lf 3408201) (lf 8560136018197622521894) (lf 10134610055)) (node (lf 59926403964965) (lf 774711497837576222) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668971721) (lf 1144046255204073568) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 1098969576328445964) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113811198713999) (lf 3408255) (lf 846777889042399280) (lf 113811198713999)) (node (lf 35737416572945) (lf 131948912312350) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 950360687853895722) (lf 44535523155985) (lf 44535523155985)) (node (lf 8855513644349823500462) (lf 1071934784022020110) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12282159239) (lf 131954482577520) (lf 8781587025672157134898) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 7600977387255553949740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777863) (lf 134155384914036) (lf 1777863) (lf 1777863)) (node (lf 16577896681) (lf 801722106122747924) (lf 16577896681) (lf 16577896681))) (node (node (lf 96218610196615) (lf 927820694518611984) (lf 1071964472044535876) (lf 96218610196615)) (node (lf 4362592313) (lf 131948912312378) (lf 4362592313) (lf 4362592313)) (node (lf 2089183) (lf 828737106817253384) (lf 2089183) (lf 2089183)) (node (lf 3211529) (lf 936849882931986468) (lf 3211529) (lf 3211529)))) (node (node (node (lf 92918464454791) (lf 3490133) (lf 1098969577134391334) (lf 92918464454791)) (node (lf 129754989961386) (lf 95661404307486) (lf 129754989961386) (lf 129754989961386)) (node (lf 13893197963) (lf 122604674351112) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930661) (lf 107756703318028) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361898505) (lf 107213926793246) (lf 882809985133166640) (lf 44531361898505)) (node (lf 133053122240658) (lf 819747495453573160) (lf 133053122240658) (lf 133053122240658)) (node (lf 62128917192721) (lf 116011630624816) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722695729) (lf 828740405352136718) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 972878684850667668) (lf 927820693310259216) (lf 9002866893062316474424) (lf 972878684850667668)) (node (lf 101717040758936) (lf 1144009971319914542) (lf 101717040758936) (lf 101717040758936)) (node (lf 5973385241) (lf 639585922467348488) (lf 5973385241) (lf 5973385241)) (node (lf 8523833403) (lf 8560226080294565445652) (lf 8523833403) (lf 8523833403))) (node (node (lf 22542605918217) (lf 927825091356770328) (lf 1099008060041363564) (lf 22542605918217)) (node (lf 1613893) (lf 112158508154944) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315)) (node (lf 3473695) (lf 1071961172301299748) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3309873) (lf 8560054953404329705510) (lf 1138823)) (node (lf 128104447402121) (lf 9371729699350954491928) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893181639) (lf 927851480844189768) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 81366276538380) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3228009) (lf 8560118005998136262698) (lf 1006739467)) (node (lf 61026049810447) (lf 109955995140126) (lf 61026049810447) (lf 61026049810447)) (node (lf 990906280989769924) (lf 14965669924) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994217999302828) (lf 882808885621522444) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10403094675) (lf 107214061436974) (lf 1099005860212703280) (lf 10403094675)) (node (lf 7852236837) (lf 954855486422417448) (lf 7852236837) (lf 7852236837)) (node (lf 1990867) (lf 1044957721445335096) (lf 1990867) (lf 1990867)) (node (lf 1990771) (lf 855765297221894164) (lf 1990771) (lf 1990771))) (node (node (lf 2080579601) (lf 8855220860888101011472) (lf 8560172059089269456956) (lf 2080579601)) (node (lf 35738356244527) (lf 1080963973643763766) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056413) (lf 7010510420318724866056) (lf 2056413) (lf 2056413)) (node (lf 140204310388927) (lf 1044928579017981988) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 7674647266661679644710) (lf 4630814725)) (node (lf 95669055742090) (lf 1143997876692058136) (lf 95669055742090) (lf 95669055742090)) (node (lf 99135754527527676485861384) (lf 1144026463994871884) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 108807456308923179341512744) (lf 129749620129804) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171471) (lf 3252619) (lf 9003083058147849257002) (lf 1171471)) (node (lf 1071961176664260774) (lf 112156629106718) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 131405666967695) (lf 14966325284) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058031) (lf 114357799878668) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108257235077) (lf 918844288233209928) (lf 8560136024794692288562) (lf 117108257235077)) (node (lf 135802102669491) (lf 900814488306450476) (lf 135802102669491) (lf 135802102669491)) (node (lf 729159) (lf 116011228463166) (lf 729159) (lf 729159)) (node (lf 7986896951) (lf 801722100888240148) (lf 7986896951) (lf 7986896951))) (node (node (lf 6778331173) (lf 954842291477413904) (lf 8781695118660283990078) (lf 6778331173)) (node (lf 69823216672815) (lf 131948912050234) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402717) (lf 1071931485487235080) (lf 8389402717) (lf 8389402717)) (node (lf 14167680481138104336448) (lf 846774590507466788) (lf 14167680481138104336448) (lf 14167680481138104336448)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 8560145025396877279270) (lf 13356032135)) (node (lf 33538393350181) (lf 92363272028190) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 116007603830792) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 828755793682972684) (lf 7449960491) (lf 7449960491))) (node (node (lf 927820697673220230) (lf 3277185) (lf 1044936275599491120) (lf 927820697673220230)) (node (lf 91880723694654925561987088) (lf 1144046255204073502) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 62128917192783) (lf 950373881993625642) (lf 62128917192783) (lf 62128917192783)) (node (lf 1974385) (lf 8560054940210190172174) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 684626312090026000) (lf 9003056040948131495986) (lf 3825410069)) (node (lf 1515577) (lf 927836089560449068) (lf 1515577) (lf 1515577)) (node (lf 2023635) (lf 801715503818178568) (lf 2023635) (lf 2023635)) (node (lf 16443580601) (lf 8707691946493453205524) (lf 16443580601) (lf 16443580601))) (node (node (lf 100617059360903) (lf 79173159485456) (lf 9003056057440805912656) (lf 100617059360903)) (node (lf 4362575929) (lf 1144046255204073530) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 8560136001704948105224) (lf 876645) (lf 876645)) (node (lf 3195149) (lf 1098979471933243428) (lf 3195149) (lf 3195149)))) (node (node (node (lf 110512261111943) (lf 3359067) (lf 855777391849898026) (lf 110512261111943)) (node (lf 15839232173) (lf 1144009971319816222) (lf 15839232173) (lf 15839232173)) (node (lf 59928551710789) (lf 122608297689100) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792429645) (lf 130849266073612) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175837705) (lf 13086752798) (lf 1071961172301299760) (lf 26939175837705)) (node (lf 3825623077) (lf 92365419659304) (lf 3825623077) (lf 3825623077)) (node (lf 132505178595529) (lf 127558314950704) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084153393) (lf 8781496933888400261134) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1269787) (lf 79173158944784) (lf 882806690624864312) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 1080959575597252654) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368585) (lf 747672307484622856) (lf 14564368585) (lf 14564368585)) (node (lf 139654823035114) (lf 1098959681529741332) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 57727649128487) (lf 83571205455896) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 1080977167783411776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315726437) (lf 936823497874341896) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 1071964470836232228) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597579) (lf 3424565) (lf 828753594659766310) (lf 1597579)) (node (lf 127554691580040) (lf 819738703387082776) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893165191) (lf 109959485063240) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 936830091722391564) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3244397) (lf 8781496949281563050026) (lf 11476787339)) (node (lf 61027123585039) (lf 6442975262) (lf 61027123585039) (lf 61027123585039)) (node (lf 1062970472298815684) (lf 116011093688356) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 62129856700463) (lf 1098981670956531724) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013756563) (lf 6442926115) (lf 1099009158747635760) (lf 12013756563)) (node (lf 11363716799950966112292) (lf 1080956277868068904) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 102762974726248130400632900) (lf 122607895576632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443662515) (lf 1062930883167944724) (lf 16443662515) (lf 16443662515))) (node (node (lf 6509813777) (lf 819734301314039824) (lf 936852085176664124) (lf 6509813777)) (node (lf 35738356211743) (lf 918834385984782390) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056415) (lf 765686706665242632) (lf 2056415) (lf 2056415)) (node (lf 1148553160883421374) (lf 97859890708516) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 107762072748165) (lf 3408193) (lf 7010591501604692099110) (lf 107762072748165)) (node (lf 128654538793098) (lf 927825092565123096) (lf 128654538793098) (lf 128654538793098)) (node (lf 128107132035271) (lf 1080977168588996686) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257865) (lf 91262686642188) (lf 15638257865) (lf 15638257865))) (node (node (lf 43433863667727) (lf 3375485) (lf 846774590507466800) (lf 43433863667727)) (node (lf 26941189365777) (lf 954876376337989662) (lf 26941189365777) (lf 26941189365777)) (node (lf 8191291231262545068174) (lf 1004406082137194534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 130850474541068) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2080579607) (lf 112163273277516) (lf 8560145031993947045938) (lf 2080579607)) (node (lf 135802102669479) (lf 94564442964012) (lf 135802102669479) (lf 135802102669479)) (node (lf 974931) (lf 1098994321514725456) (lf 974931) (lf 974931)) (node (lf 2089207) (lf 1098959680723877908) (lf 2089207) (lf 2089207))) (node (node (lf 30239321546759) (lf 1143993478645547024) (lf 9003083069142965534782) (lf 30239321546759)) (node (lf 140200551833775) (lf 109959484866618) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832804045) (lf 7674647250169005228040) (lf 14832804045) (lf 14832804045)) (node (lf 3219847) (lf 1044932977064558628) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 9002893904764476096550) (lf 40133852274697)) (node (lf 59927477755949) (lf 92367298560030) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 122604673695752) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1044928579017981964) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837190347636870) (lf 107212584501272) (lf 855787287454646320) (lf 927837190347636870)) (node (lf 91882494649641645356941328) (lf 6715398561528040243240) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 62127843418185) (lf 1098994318964588586) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 936826793187737614) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 101715094462613) (lf 756683904920043536) (lf 1098976174204158002) (lf 101715094462613)) (node (lf 35737953558569) (lf 1144008871808598060) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826967) (lf 882780298318807048) (lf 1826967) (lf 1826967)) (node (lf 135256306679992) (lf 7674692292762348781588) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 819750800968704134) (lf 1143993478646038544) (lf 1071971069114302544) (lf 819750800968704134)) (node (lf 70922862534705) (lf 109957605818432) (lf 70922862534705) (lf 70922862534705)) (node (lf 1892581) (lf 7674701293364533772296) (lf 1892581) (lf 1892581)) (node (lf 3162383) (lf 936852081955274788) (lf 3162383) (lf 3162383)))) (node (node (node (lf 92919001325701) (lf 3318163) (lf 1098971775351783466) (lf 92919001325701)) (node (lf 26941189349391) (lf 1080963973643681822) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928820162573) (lf 122605076348942) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623227781164) (lf 855781789896425484) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44533509398541) (lf 116561319460894) (lf 1044942872669356080) (lf 44533509398541)) (node (lf 4094058517) (lf 927833887450071080) (lf 4094058517) (lf 4094058517)) (node (lf 114912724066449) (lf 950363986925699122) (lf 114912724066449) (lf 114912724066449)) (node (lf 111225898279995991730552880) (lf 855762003116408846) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 1269907) (lf 7379454313390888255504) (lf 936849886153408568) (lf 1269907)) (node (lf 4362575931) (lf 1080959575597514798) (lf 4362575931) (lf 4362575931)) (node (lf 14564270233) (lf 828737101985251336) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658288700) (lf 846767993437601828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 31339370061861) (lf 756688304577249304) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377215173) (lf 1080980466318344256) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852630117) (lf 1071931486695702536) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 1098992666072973348) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 90119) (lf 3195179) (lf 129750962896932) (lf 90119)) (node (lf 57727112224777) (lf 774702707113295896) (lf 57727112224777) (lf 57727112224777)) (node (lf 7822338331541218279556) (lf 139646433230912) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 801718802353078284) (lf 15906709733) (lf 15906709733))) (node (node (lf 6198790635083801870468) (lf 3490145) (lf 7674647268860702900266) (lf 6198790635083801870468)) (node (lf 34637904994319) (lf 112155286781982) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114897932) (lf 950352989795991572) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 97865125216268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114908697059465) (lf 107213658783784) (lf 1044949469739221040) (lf 114908697059465)) (node (lf 4094107685) (lf 1144006672785080360) (lf 4094107685) (lf 4094107685)) (node (lf 1080978823360118928) (lf 1044957721042681906) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856721) (lf 9003083042754686468110) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14765211796) (lf 9371702673355143708688) (lf 1098979472739041336) (lf 14765211796)) (node (lf 4362575917) (lf 100059853570102) (lf 4362575917) (lf 4362575917)) (node (lf 1007691) (lf 1044909887320260616) (lf 1007691) (lf 1007691)) (node (lf 70927023726655) (lf 93461709930532) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 1044926379994775590) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 900803493190172696) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 57729796874309) (lf 927853681746493516) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 97859890610188) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217707533) (lf 3285391) (lf 8560172049193664806954) (lf 42334217707533)) (node (lf 131404458746027) (lf 927851479636181022) (lf 131404458746027) (lf 131404458746027)) (node (lf 100948774286038799349235726) (lf 122609505796132) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110621361578709332567638062) (lf 1098982770468175884) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 5704425477) (lf 116561319460928) (lf 7674674294856513683506) (lf 5704425477)) (node (lf 93694038668630720082395158) (lf 783720901484331052) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206549) (lf 122608164012092) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 6789149498030877360148) (lf 2007157) (lf 2007157))) (node (node (lf 6510092305) (lf 79169132642320) (lf 7674728344649111994430) (lf 6510092305)) (node (lf 34638576148527) (lf 1144014369366736950) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 801715503818473480) (lf 2056395) (lf 2056395)) (node (lf 70927023743073) (lf 114354578391076) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 10134560903) (lf 3293509) (lf 828753599491670054) (lf 10134560903)) (node (lf 59926672416811) (lf 83571205996568) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107668906181) (lf 1080980467123880020) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 936839987327189004) (lf 16175145161) (lf 16175145161))) (node (node (lf 113809185431691) (lf 3539325) (lf 1071954575231434800) (lf 113809185431691)) (node (lf 62126769446959) (lf 116554675683358) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535523156041) (lf 122606687617062) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773255855) (lf 801718802353258510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10268893319) (lf 8322285635) (lf 8560172053591711318066) (lf 10268893319)) (node (lf 135802505322663) (lf 7600959372857044434988) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038938879508502) (lf 129757338402924) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 7674647256766074994708) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811084653856798556166) (lf 7600977371862391160848) (lf 9003056050843736145988) (lf 88859811084653856798556166)) (node (lf 139650796011694) (lf 1080977167783411770) (lf 139650796011694) (lf 139650796011694)) (node (lf 1040479) (lf 7010591485112017682440) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 846777889042399268) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 9003056034351061729318) (lf 79791760605869320014209030)) (node (lf 59927477723149) (lf 94564442800158) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772262603) (lf 1004417075240370184) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 101158828245004) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898509) (lf 1080971123154092056) (lf 1071960072789655600) (lf 44531361898509)) (node (lf 3959840787) (lf 8855220874082240544808) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192777) (lf 116011093688368) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 9002812826777043746830) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 119309428007049) (lf 79169132412944) (lf 846777893605834808) (lf 119309428007049)) (node (lf 12416639145) (lf 819750796135940142) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 639585917098639368) (lf 1777753) (lf 1777753)) (node (lf 2056315) (lf 9002866873271107174420) (lf 2056315) (lf 2056315))) (node (node (lf 1384489) (lf 83567178924056) (lf 1071984263253835880) (lf 1384489)) (node (lf 1614019) (lf 954875276826345536) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 8560172030501967134728) (lf 1990887) (lf 1990887)) (node (lf 3522841) (lf 882809985133166628) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 765703199339659302) (lf 1138821)) (node (lf 57728185999369) (lf 7822203197156533583896) (lf 57728185999369) (lf 57728185999369)) (node (lf 1630279) (lf 7600977402648716738632) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 936826793187459084) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454317793767399558) (lf 3342691) (lf 7010591503803715354666) (lf 7379454317793767399558)) (node (lf 25841409253391) (lf 131948912001054) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323589) (lf 116009885581348) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152620) (lf 1098979471933243404) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 13959831688) (lf 1080971124496269356) (lf 114357799878704) (lf 13959831688)) (node (lf 7852204069) (lf 918826689403387944) (lf 7852204069) (lf 7852204069)) (node (lf 942163) (lf 950363987328352312) (lf 942163) (lf 942163)) (node (lf 132507124990160) (lf 801722100888141844) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14765490324) (lf 6715398548333900709904) (lf 9002866895261339729980) (lf 14765490324)) (node (lf 1548460) (lf 918834384642506806) (lf 1548460) (lf 1548460)) (node (lf 1827037) (lf 747672308155727880) (lf 1827037) (lf 1827037)) (node (lf 115457138711701987074490430) (lf 855777391849848868) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 6789203551122010554406) (lf 4630618117)) (node (lf 96218878664843) (lf 83569326686232) (lf 96218878664843) (lf 96218878664843)) (node (lf 99135754527527676485877828) (lf 112158508318796) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 107756703219724) (lf 1908841) (lf 1908841))) (node (node (lf 9887797121270329483274) (lf 3482023) (lf 8781695107665167712298) (lf 9887797121270329483274)) (node (lf 131403384938639) (lf 109959484866590) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405666967755) (lf 130856849883172) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090799) (lf 107760730013708) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 14295408787) (lf 131954482479168) (lf 828760196561436722) (lf 14295408787)) (node (lf 105015777091763) (lf 94562295431212) (lf 105015777091763) (lf 105015777091763)) (node (lf 9003002018649834406036) (lf 1044957721847988286) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 7231889370199221420052) (lf 16443547861) (lf 16443547861))) (node (node (lf 417827) (lf 900799095143661584) (lf 9002947961154144174142) (lf 417827)) (node (lf 69823216705583) (lf 113254932676666) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 882780298319101960) (lf 1810525) (lf 1810525)) (node (lf 70926889525313) (lf 134148203610148) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 8781496947082539794470) (lf 11208351879)) (node (lf 33538124898317) (lf 783718697226534942) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311039013001) (lf 139646433460320) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449976939) (lf 91268055351308) (lf 7449976939) (lf 7449976939))) (node (node (lf 113811198697611) (lf 3441023) (lf 855785088431358000) (lf 113811198697611)) (node (lf 62126769446953) (lf 8322285598) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750412361) (lf 950363986388828202) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372026984762365821102) (lf 78073915801614) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 819738705199775878) (lf 139651063988348) (lf 9002947954557074407474) (lf 819738705199775878)) (node (lf 9076626847213796245654) (lf 918828888426643500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2023641) (lf 639585914816921608) (lf 2023641) (lf 2023641)) (node (lf 16577896633) (lf 6936804515414115024916) (lf 16577896633) (lf 16577896633))) (node (node (lf 127005338443943) (lf 8855364976076177129488) (lf 1098986069808808004) (lf 127005338443943)) (node (lf 4362592305) (lf 8322285626) (lf 4362592305) (lf 4362592305)) (node (lf 8657838161) (lf 7010609499510527197192) (lf 8657838161) (lf 8657838161)) (node (lf 3227913) (lf 1044936275599491108) (lf 3227913) (lf 3227913)))) (node (node (node (lf 110510650499207) (lf 3539285) (lf 801734195516145706) (lf 110510650499207)) (node (lf 15839109290) (lf 95661806960670) (lf 15839109290) (lf 15839109290)) (node (lf 15772246155) (lf 14160265228) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 114354578391052) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3288473615) (lf 107214061027358) (lf 936853181466918960) (lf 3288473615)) (node (lf 16241811602) (lf 819747497601056808) (lf 16241811602) (lf 16241811602)) (node (lf 114912858317001) (lf 122608700391472) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084186161) (lf 7231970431693979353102) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7969822186296669536392) (lf 954842291477135376) (lf 855785092860592184) (lf 7969822186296669536392)) (node (lf 34638710399027) (lf 900815587818078254) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510288969) (lf 6272559592575707807752) (lf 6510288969) (lf 6510288969)) (node (lf 8255266875) (lf 9002947938064399990804) (lf 8255266875) (lf 8255266875))) (node (node (lf 57727112241189) (lf 954846689523646488) (lf 1099009159552991342) (lf 57727112241189)) (node (lf 46734412161093) (lf 1144026463994478656) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 8707800026287440527368) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 1098982770468175908) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 9002776811174164250662) (lf 1204359)) (node (lf 128105521160329) (lf 819738698957897752) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503794375) (lf 8855365006862502707272) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 765693303332175884) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885787659) (lf 3309929) (lf 9002839863767970807850) (lf 2885787659)) (node (lf 34637770711055) (lf 112155286831134) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697860) (lf 116010422517796) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1957999) (lf 936852081955274764) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 107214598045750) (lf 127551939608624) (lf 12013707411)) (node (lf 7852236821) (lf 1080956277062631464) (lf 7852236821) (lf 7852236821)) (node (lf 1728659) (lf 1071979319209607224) (lf 1728659) (lf 1728659)) (node (lf 111830139851395719213236274) (lf 882786895388770324) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 4362330137) (lf 783705508321542160) (lf 882808889648119868) (lf 4362330137)) (node (lf 35738356244511) (lf 100063880151094) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 7674593206973476683784) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678942) (lf 1062942977795899428) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3162431) (lf 8560090982201348735014) (lf 10000343173)) (node (lf 128654538801323) (lf 7822320290746845429784) (lf 128654538801323) (lf 128654538801323)) (node (lf 114912455614661) (lf 1080977167783559246) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960348811304) (lf 130849265975308) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 25840603766799) (lf 3449251) (lf 1071950178393374762) (lf 25840603766799)) (node (lf 1071952929991475342) (lf 1080976068271767582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 131405532717199) (lf 950352991003951142) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 1099005860212703244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14295408773) (lf 109964249792584) (lf 9002857882564526833714) (lf 14295408773)) (node (lf 105015777091751) (lf 918828887084367916) (lf 105015777091751) (lf 105015777091751)) (node (lf 974937) (lf 122608298229822) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 828743699055116308) (lf 8523800631) (lf 8523800631))) (node (node (lf 88255274378863047984037892) (lf 79171280175120) (lf 1044939575745380414) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 8322023482) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 1098953083654111240) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 855781789896425508) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 9002866883166711824422) (lf 7305658333200028598407)) (node (lf 26941055082509) (lf 954855485616750622) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 122604673597448) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 846770192460890124) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842263877932630150) (lf 107212047630352) (lf 1071957873766367280) (lf 7600842263877932630150)) (node (lf 91882494649641645491191848) (lf 139646433460254) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 53331750412305) (lf 1044951123436044330) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129856946281) (lf 846754799298150414) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3825410057) (lf 684626312492679184) (lf 9003074055346641010738) (lf 3825410057)) (node (lf 4362543159) (lf 954857685445673004) (lf 4362543159) (lf 4362543159)) (node (lf 1728663) (lf 828737101985054728) (lf 1728663) (lf 1728663)) (node (lf 16443449529) (lf 9002839851673342902292) (lf 16443449529) (lf 16443449529))) (node (node (lf 127005875364007) (lf 1143993478645809168) (lf 1044949471350030416) (lf 127005875364007)) (node (lf 4362575921) (lf 918844280247222336) (lf 4362575921) (lf 4362575921)) (node (lf 827459) (lf 9002857859474782650376) (lf 827459) (lf 827459)) (node (lf 3244301) (lf 101163660148772) (lf 3244301) (lf 3244301)))) (node (node (node (lf 84122371432581) (lf 3391835) (lf 882798990016774186) (lf 84122371432581)) (node (lf 1433647) (lf 100059450884126) (lf 1433647) (lf 1433647)) (node (lf 42336231399437) (lf 122608700391436) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 134148203610124) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361882121) (lf 109964249595934) (lf 1098982770468175920) (lf 44531361882121)) (node (lf 3825623061) (lf 1144006672785031208) (lf 3825623061) (lf 3825623061)) (node (lf 114912858284177) (lf 130856849883184) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129454063665) (lf 846754803861651470) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080595987) (lf 1143993478645268496) (lf 8560226100085774745656) (lf 2080595987)) (node (lf 94905178124558541550665754) (lf 95665833639982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777877) (lf 765686706262540296) (lf 1777877) (lf 1777877)) (node (lf 70926889558125) (lf 91262686642212) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 31338833174537) (lf 1143997876691779608) (lf 31338833174537) (lf 31338833174537)) (node (lf 117111747322053) (lf 113258019799104) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852597349) (lf 9003056017858387312648) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 107760730013732) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597587) (lf 3506485) (lf 846767993437683750) (lf 1597587)) (node (lf 1044936279962468488) (lf 83567179153432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15503777927) (lf 1144024264971386952) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 1098959680723648524) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3260781) (lf 846770197024440362) (lf 13624270987)) (node (lf 105015105904807) (lf 131948912050206) (lf 105015105904807) (lf 105015105904807)) (node (lf 1695823) (lf 122608163455012) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 103362683437068) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 13087014970) (lf 130850474541104) (lf 7748434236364146507923)) (node (lf 11363716799950966112276) (lf 9372026945722454507560) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 102762089264516544363790356) (lf 1044951124644003900) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846348531) (lf 1098959680723779604) (lf 16846348531) (lf 16846348531))) (node (node (lf 6510092319) (lf 7600878292670588829712) (lf 1044938476233752636) (lf 6510092319)) (node (lf 69823350956087) (lf 927841585239539766) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826971) (lf 7010528434717234380808) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 101158828245028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 7231952430489609371686) (lf 1006706695)) (node (lf 1417261) (lf 954846690329395224) (lf 1417261) (lf 1417261)) (node (lf 114912455614601) (lf 9372026966613175435342) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257833) (lf 801731996492808204) (lf 15638257833) (lf 15638257833))) (node (node (lf 81605370651179753903570950) (lf 3391869) (lf 855781789896425520) (lf 81605370651179753903570950)) (node (lf 35737416622121) (lf 113256140750878) (lf 35737416622121) (lf 35737416622121)) (node (lf 8781650092566125297806) (lf 1004407181648838694) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 134149009473548) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691192343) (lf 113262784675918) (lf 8707718984583891894322) (lf 3691192343)) (node (lf 105015642841255) (lf 1080958476085624876) (lf 105015642841255) (lf 105015642841255)) (node (lf 679959) (lf 122609506189392) (lf 679959) (lf 679959)) (node (lf 2023655) (lf 81372450783252) (lf 2023655) (lf 2023655))) (node (node (lf 56628540153895) (lf 7527172381168909221904) (lf 1071961173509652542) (lf 56628540153895)) (node (lf 12819284142) (lf 927853678659469370) (lf 12819284142) (lf 12819284142)) (node (lf 1810645) (lf 8560090965708674318344) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 1062947375842476068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40134926016521) (lf 3457359) (lf 8560226090190170095654) (lf 40134926016521)) (node (lf 59926672416781) (lf 1144006672784883742) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 1004403881100640264) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062942977795899404) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 107212584730648) (lf 882808885621522480) (lf 1187857)) (node (lf 1466419) (lf 783718698031890472) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 116009886285866) (lf 44535388905489) (lf 44535388905489)) (node (lf 70926084202601) (lf 1062927584633159694) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 101715094462601) (lf 774698303697960976) (lf 7010609525898806263864) (lf 101715094462601)) (node (lf 4362543145) (lf 1080958476891324460) (lf 4362543145) (lf 4362543145)) (node (lf 2023623) (lf 936823494652559368) (lf 2023623) (lf 2023623)) (node (lf 135256306548920) (lf 9002857866071852417044) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1035927981531660455) (lf 756688302966554648) (lf 1098992666878574672) (lf 1035927981531660455)) (node (lf 8657575993) (lf 1080973869248479296) (lf 8657575993) (lf 8657575993)) (node (lf 1925349) (lf 8560145008904202862600) (lf 1925349) (lf 1925349)) (node (lf 3211535) (lf 1044938474622779428) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92919001391241) (lf 3375457) (lf 93467078688810) (lf 92919001391241)) (node (lf 61026184060971) (lf 100063880069150) (lf 61026184060971) (lf 61026184060971)) (node (lf 59928551661581) (lf 1004407180038225934) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 936846584397053964) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3288473609) (lf 13087014942) (lf 1062957271447273520) (lf 3288473609)) (node (lf 7852236851) (lf 954855485616947240) (lf 7852236851) (lf 7852236851)) (node (lf 132505178579089) (lf 1004407182454145074) (lf 132505178579089) (lf 132505178579089)) (node (lf 111225898279994892218925104) (lf 882783600880680974) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269899) (lf 7527028265980833103888) (lf 8781695115361749106744) (lf 1269899)) (node (lf 68723839311931) (lf 95665833902126) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777817) (lf 846751500763168776) (lf 1777817) (lf 1777817)) (node (lf 114852675792889672121417788) (lf 855775192826560548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 26940786647049) (lf 7822176175558769311768) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 116556554731584) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693637) (lf 1098953084459974664) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 114357799878692) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 155659) (lf 3244331) (lf 1099009158747635748) (lf 155659)) (node (lf 31339370061833) (lf 6715398552731947221016) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412634141899923931268) (lf 131949717749824) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 828740400519954444) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379382255801213173892) (lf 3514795) (lf 8560090984400371990570) (lf 7379382255801213173892)) (node (lf 61027123601455) (lf 113254932627486) (lf 61027123601455) (lf 61027123601455)) (node (lf 130306155323595) (lf 1004407180440879124) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057627309) (lf 855785088431357964) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9731948680) (lf 107213926957100) (lf 1062963868517138480) (lf 9731948680)) (node (lf 4094107669) (lf 7527172394363048755240) (lf 4094107669) (lf 4094107669)) (node (lf 1080978823360086160) (lf 1098994319501459506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1085498367919587536) (lf 747678904554389524) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 120958896783508) (lf 774698305040252944) (lf 7231979464182001549372) (lf 120958896783508)) (node (lf 8389140541) (lf 100062001053750) (lf 8389140541) (lf 8389140541)) (node (lf 614427) (lf 1071931485487136776) (lf 614427) (lf 614427)) (node (lf 115457138711704186634747998) (lf 801734195516096548) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 1071947978161651750) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 918817891968090136) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535120437257) (lf 9371873843126332932172) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 101158828146700) (lf 16577781927) (lf 16577781927))) (node (node (lf 9887652990688889487364) (lf 3342703) (lf 882798994043469866) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 954873077803057182) (lf 131403384971407) (lf 131403384971407)) (node (lf 100949364644900102929465358) (lf 127557509644324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332299202606) (lf 104462195081228) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182981044251920580612) (lf 6442975267) (lf 8560118010396182773810) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 819749694476828716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 950367286265937982) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566549) (lf 7010510426915794632724) (lf 8389566549) (lf 8389566549))) (node (node (lf 303139) (lf 79171280125968) (lf 8560172060188781084734) (lf 303139)) (node (lf 34638576148511) (lf 1144014369366966326) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 828737101985349640) (lf 1663131) (lf 1663131)) (node (lf 70927023743041) (lf 127550328537124) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 11208302727) (lf 3342661) (lf 7231970444888118886438) (lf 11208302727)) (node (lf 33538124898341) (lf 1143997876692320280) (lf 33538124898341) (lf 33538124898341)) (node (lf 119310502109321) (lf 1144030862041382996) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145129) (lf 1044926379994693644) (lf 16175145129) (lf 16175145129))) (node (node (lf 96216999387271) (lf 3359103) (lf 1098976173398310960) (lf 96216999387271)) (node (lf 62125695688721) (lf 1080980466318344222) (lf 62125695688721) (lf 62125695688721)) (node (lf 53331750412365) (lf 116009885630506) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 828740400520134670) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282175639) (lf 13087244384) (lf 882803392089980978) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 900814489917128748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777875) (lf 130856850030702) (lf 1777875) (lf 1777875)) (node (lf 17114783927) (lf 8707664924895688933396) (lf 17114783927) (lf 17114783927))) (node (node (lf 88859811120682653817520134) (lf 918813495263854608) (lf 1044942874280263748) (lf 88859811120682653817520134)) (node (lf 35738356260913) (lf 1144027563506122810) (lf 35738356260913) (lf 35738356260913)) (node (lf 778271) (lf 7674674271766769500168) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 855785088431357988) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 1044926381605847078) (lf 79791760605869320014209028)) (node (lf 130304812884139) (lf 94566321848350) (lf 130304812884139) (lf 130304812884139)) (node (lf 13758980235) (lf 1044951121154342920) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 103358119936012) (lf 1941613) (lf 1941613))) (node (node (lf 1140973577) (lf 107212585271320) (lf 1098981670956531760) (lf 1140973577)) (node (lf 12215279762) (lf 783718702461075496) (lf 12215279762) (lf 12215279762)) (node (lf 53331750363153) (lf 122608163455024) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084186217) (lf 7674674275065304383502) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 828746454143238280) (lf 900799095143383056) (lf 7231979461982978293816) (lf 828746454143238280)) (node (lf 12416639129) (lf 95661807058990) (lf 12416639129) (lf 12416639129)) (node (lf 6510288981) (lf 6936615357632695353352) (lf 6510288981) (lf 6510288981)) (node (lf 8523849851) (lf 855765301651292180) (lf 8523849851) (lf 8523849851))) (node (node (lf 26940786663461) (lf 900803493189894168) (lf 1099005861018108008) (lf 26940786663461)) (node (lf 1630403) (lf 112156629106752) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 9002893888271801679880) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 936853181466918948) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 6567806593440074252326) (lf 1204357)) (node (lf 101716168335497) (lf 783709904489005080) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 918844281589432392) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 1071934784021839884) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399556) (lf 3178857) (lf 7231952432688632627242) (lf 7379454317793767399556)) (node (lf 61026049810471) (lf 8321974302) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960662733) (lf 122606955348004) (lf 130306960662733) (lf 130306960662733)) (node (lf 1080994218401956012) (lf 101163660148748) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1204243) (lf 107213927448620) (lf 1062977062656868400) (lf 1204243)) (node (lf 7852204053) (lf 8855364989270316662824) (lf 7852204053) (lf 7852204053)) (node (lf 1745107) (lf 1004407182856798264) (lf 1745107) (lf 1745107)) (node (lf 132507124957392) (lf 828743699055018004) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 4228112399) (lf 783705504295010320) (lf 855787291883847740) (lf 4228112399)) (node (lf 1564735) (lf 954863182198341686) (lf 1564735) (lf 1564735)) (node (lf 1810643) (lf 6789149491433807593480) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 882798990016725028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 7010564480006927826982) (lf 2483200005)) (node (lf 129204361732267) (lf 1080947480969347096) (lf 129204361732267) (lf 129204361732267)) (node (lf 99135164195684672269221896) (lf 1144026463994642508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 114354578292748) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 9003056036550084984874) (lf 9887797121270128132100)) (node (lf 131404458745999) (lf 927853678659469342) (lf 131404458745999) (lf 131404458745999)) (node (lf 131405666967751) (lf 134154579509284) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735783) (lf 1044949469739221004) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10268876933) (lf 13087244352) (lf 7010609522600271380530) (lf 10268876933)) (node (lf 101717107957927) (lf 94564442914860) (lf 101717107957927) (lf 101717107957927)) (node (lf 9002984002601856041108) (lf 1062972120357503038) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134706416615636) (lf 8560054943508725055508) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 3020234789) (lf 918813493921579024) (lf 936853184688291902) (lf 3020234789)) (node (lf 69823216705567) (lf 116553870213178) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321749) (lf 936823494652854280) (lf 6510321749) (lf 6510321749)) (node (lf 70926889394241) (lf 8590327844) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 13355835527) (lf 3457353) (lf 846767998001184806) (lf 13355835527)) (node (lf 59927477723179) (lf 819747494782369822) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107132035209) (lf 1144046255204171888) (lf 128107132035209) (lf 128107132035209)) (node (lf 8255283307) (lf 93461709930508) (lf 8255283307) (lf 8255283307))) (node (node (lf 113811198697607) (lf 3473791) (lf 882806686598234160) (lf 113811198697607)) (node (lf 62125695639569) (lf 139646433230878) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843434569) (lf 1004407181917274154) (lf 62127843434569) (lf 62127843434569)) (node (lf 9372026984762097385646) (lf 6936723447322287325198) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1253401) (lf 684626310210977808) (lf 936846587618525234) (lf 1253401)) (node (lf 9076653869361651826838) (lf 8855355984270085161004) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777815) (lf 74769206706184) (lf 1777815) (lf 1777815)) (node (lf 16577798329) (lf 7010591491709087449108) (lf 16577798329) (lf 16577798329))) (node (node (lf 127005875314855) (lf 954842292282884112) (lf 8707908152260916215888) (lf 127005875314855)) (node (lf 70922862583857) (lf 139646433230906) (lf 70922862583857) (lf 70922862583857)) (node (lf 106390194929471084095537232) (lf 7231970428395444469768) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3293449) (lf 1062950674377408548) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325703) (lf 3424599) (lf 828755793683021866) (lf 92919001325703)) (node (lf 129754989961386) (lf 95663954444318) (lf 129754989961386) (lf 129754989961386)) (node (lf 8634004080183119200394) (lf 116009885581324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930605) (lf 127550328537100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 44533509398543) (lf 107214597963806) (lf 1044939574134423600) (lf 44533509398543)) (node (lf 133053122240658) (lf 9371765736944066543656) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595533) (lf 122609505796144) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 7674692289463813898254) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 972878684850667656) (lf 79171279896592) (lf 7674728341350577111096) (lf 972878684850667656)) (node (lf 34638576115755) (lf 918829986595995694) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 666607514862911496) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 936830094944108564) (lf 17114816755) (lf 17114816755))) (node (node (lf 31339370061863) (lf 83569326407704) (lf 31339370061863) (lf 31339370061863)) (node (lf 46734412128261) (lf 954876376337989696) (lf 46734412128261) (lf 46734412128261)) (node (lf 1089999768121016514) (lf 8781587002582412951560) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3522847) (lf 104462195081252) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 765703204708368422) (lf 1597575)) (node (lf 101166412513416) (lf 819738699360550936) (lf 101166412513416) (lf 101166412513416)) (node (lf 13490512007) (lf 954873078608461896) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 855765297221763084) (lf 7449927719) (lf 7449927719))) (node (node (lf 2885804043) (lf 3342697) (lf 828755798514925610) (lf 2885804043)) (node (lf 61027123585063) (lf 113254932676638) (lf 61027123585063) (lf 61027123585063)) (node (lf 1062970472298815690) (lf 116010825220132) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826572574799) (lf 1044938474622779404) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 107214598307894) (lf 1071986461069115440) (lf 10403111059)) (node (lf 7852040213) (lf 92367299018792) (lf 7852040213) (lf 7852040213)) (node (lf 1744981) (lf 1098994319904112696) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 936830091722522644) (lf 16577896691) (lf 16577896691))) (node (node (lf 6509813785) (lf 9371729694952907980816) (lf 8560226102284798001212) (lf 6509813785)) (node (lf 69823350956091) (lf 1144014369366474806) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827027) (lf 8560036922513145774088) (lf 1827027) (lf 1827027)) (node (lf 1148555360443547838) (lf 1098971775351734308) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 8781451911086266007590) (lf 13221568645)) (node (lf 1053937981860438154) (lf 900803494800850968) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 113258019946574) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 134148203511820) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 43432789811215) (lf 3187075) (lf 1098971776157646890) (lf 43432789811215)) (node (lf 1071961176664260750) (lf 112158508154910) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 131405532684431) (lf 122606686961702) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 127551939608588) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954846693886673028) (lf 112163273048140) (lf 846774595070951474) (lf 954846693886673028)) (node (lf 105015777091735) (lf 927836086473326636) (lf 105015777091735) (lf 105015777091735)) (node (lf 729111) (lf 122608700883012) (lf 729111) (lf 729111)) (node (lf 7986798647) (lf 936830091722620948) (lf 7986798647) (lf 7986798647))) (node (node (lf 1368103) (lf 1080943082922835984) (lf 8781713133058793504830) (lf 1368103)) (node (lf 69823216607263) (lf 139646432968762) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369941) (lf 74775381016584) (lf 8389369941) (lf 8389369941)) (node (lf 3187075) (lf 882803388063301668) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3490125) (lf 855775197255942182) (lf 1122313)) (node (lf 59926672416805) (lf 92365419511838) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 1004393985495842824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 882798990016725004) (lf 16846266603) (lf 16846266603))) (node (node (lf 927837190414786698) (lf 107212047908880) (lf 1098979471933243440) (lf 927837190414786698)) (node (lf 91882494582086001678942224) (lf 774711499179786280) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434513) (lf 1062965521945559082) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084202605) (lf 855761998687109134) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 84628054252196339615170568) (lf 684626314640162832) (lf 9003083062545895768114) (lf 84628054252196339615170568)) (node (lf 3825655849) (lf 1080958476085887020) (lf 3825655849) (lf 3825655849)) (node (lf 1827015) (lf 846751500762972168) (lf 1827015) (lf 1827015)) (node (lf 15638143161) (lf 828743703887020052) (lf 15638143161) (lf 15638143161))) (node (node (lf 127005338427527) (lf 1080943083728535568) (lf 8781713142954398154832) (lf 127005338427527)) (node (lf 8657575997) (lf 927851479636181056) (lf 8657575997) (lf 8657575997)) (node (lf 876647) (lf 846751505326768136) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 855787287454646308) (lf 3293453) (lf 3293453)))) (node (node (node (lf 92918464454789) (lf 3473755) (lf 1044928579018031146) (lf 92918464454789)) (node (lf 26941189349415) (lf 100059853537310) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 14966325260) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 8590327820) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 3288473613) (lf 112163272884254) (lf 104462195081264) (lf 3288473613)) (node (lf 7852204083) (lf 900812289283194920) (lf 7852204083) (lf 7852204083)) (node (lf 132505178595473) (lf 14966325296) (lf 132505178595473) (lf 132505178595473)) (node (lf 70926083956785) (lf 7231979438893234110478) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 2080595979) (lf 6420223621556246741008) (lf 8781587028970692018232) (lf 2080595979)) (node (lf 94905178124558541550600218) (lf 1144009971319963694) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564368537) (lf 74770012209160) (lf 14564368537) (lf 14564368537)) (node (lf 114852675792889672658419804) (lf 801731996492808228) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57728185999399) (lf 6420223625954293252120) (lf 57728185999399) (lf 57728185999399)) (node (lf 125907840344261) (lf 1144027563506122816) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 1044909888931430408) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 1044949469739221028) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 873778601320824964) (lf 3522869) (lf 855775192826642470) (lf 873778601320824964)) (node (lf 127555698237576) (lf 954846689523875864) (lf 127555698237576) (lf 127555698237576)) (node (lf 8486430125394151096454) (lf 1144024264971616328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 91262015537164) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3309933) (lf 8560145027595900534826) (lf 11476885643)) (node (lf 96218744414351) (lf 8322023454) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 116011227922468) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 882809985133166604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 109964249595968) (lf 134149009473584) (lf 1220629)) (node (lf 11363716799950965997588) (lf 1144006672785571880) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 102762974726248130400632852) (lf 1044957721713770556) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 81372450684948) (lf 16577880243) (lf 16577880243))) (node (node (lf 4362280977) (lf 819734303461523472) (lf 1062952874743267388) (lf 4362280977)) (node (lf 35738356146207) (lf 954863183003811894) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728715) (lf 7674611221371986198536) (lf 1728715) (lf 1728715)) (node (lf 70927023841393) (lf 103358119936036) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 7674674288259443916838) (lf 2617319431)) (node (lf 26941055131685) (lf 8855392002071987912728) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 1080980466318442580) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145189) (lf 828753594659684364) (lf 16175145189) (lf 16175145189))) (node (node (lf 81605370723237347941498886) (lf 3416479) (lf 882803388063301680) (lf 81605370723237347941498886)) (node (lf 26941189333009) (lf 1080977167783411742) (lf 26941189333009) (lf 26941189333009)) (node (lf 8781650092566125265038) (lf 1004410480183771174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 6789068429939049660430) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3691241495) (lf 116561319559252) (lf 8781505960878864318514) (lf 3691241495)) (node (lf 105015642841239) (lf 94566322012204) (lf 105015642841239) (lf 105015642841239)) (node (lf 974919) (lf 1099005866588143720) (lf 974919) (lf 974919)) (node (lf 2023607) (lf 6789203541226405904404) (lf 2023607) (lf 2023607))) (node (node (lf 30239724199943) (lf 7600959357463881646096) (lf 1098982771273924670) (lf 30239724199943)) (node (lf 139650796011694) (lf 112156629106746) (lf 139650796011694) (lf 139650796011694)) (node (lf 1810637) (lf 9002812823478508863496) (lf 1810637) (lf 1810637)) (node (lf 3252619) (lf 1071954575231434788) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40134926082057) (lf 3490127) (lf 9002947947960004640806) (lf 40134926082057)) (node (lf 33538124849165) (lf 94561892663326) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 1004406080123928584) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1098971775351734284) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 107212584779800) (lf 936852081955274800) (lf 9346855575561)) (node (lf 3959873587) (lf 783718698434543656) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 122606956052522) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 1098956382188994574) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 101715094446217) (lf 783705503086919696) (lf 7231970454783723536440) (lf 101715094446217)) (node (lf 4362543129) (lf 1144008871808827436) (lf 4362543129) (lf 4362543129)) (node (lf 1630359) (lf 1098953083653816328) (lf 1630359) (lf 1630359)) (node (lf 1108019664322756792) (lf 846758102396534804) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1035923583082487942) (lf 774702701744472088) (lf 8781713156148537688168) (lf 1035923583082487942)) (node (lf 8657575985) (lf 109959484866624) (lf 8657575985) (lf 8657575985)) (node (lf 1990885) (lf 8781505937789120135176) (lf 1990885) (lf 1990885)) (node (lf 3293455) (lf 1062952873400696868) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187435657) (lf 3408225) (lf 6789203553321033809962) (lf 110511187435657)) (node (lf 34637904994343) (lf 1144014369366392862) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 1004410478573158414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1044932977064558604) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5435957257) (lf 131954482479134) (lf 1071964470836232240) (lf 5435957257)) (node (lf 3422855189) (lf 92365419708456) (lf 3422855189) (lf 3422855189)) (node (lf 132505178546321) (lf 950373882530496562) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 9002947934765865107470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12684845205) (lf 7600815242275805528080) (lf 9003056044246666379320) (lf 12684845205)) (node (lf 4094124077) (lf 1144009971320225838) (lf 4094124077) (lf 4094124077)) (node (lf 761931) (lf 855758700152127496) (lf 761931) (lf 761931)) (node (lf 114852565098911132447113276) (lf 936839987327189028) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 57727649128485) (lf 756688306724732952) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377247941) (lf 1144030862041055296) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 78067741605900) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 1071984262045827108) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p34441 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a12113c5e91b41089602381de8383360c6d7929903824a0c6d741c19b5e1fd46ed83cd05ca36bc3fa8ddb04ea318c6dd8d83034e07046b482251b2a0ab414f8def1b3e194c11388051172203c16c86e31be5089619181e705a6204445987ff1bc507066d787f51bb609d46318dbb1b06069c1128d950646079c02082d324960702112c8071b8e37cc1728daf0fea376c13a8c631b76360c1808df10baa203445b8803106a08946cf82a11bde1e140c783b88bab36bc13a8d8305a607fc92d42e58fea376c6318dbb06de367c17282a1053e04246d78d831aba09546b480e30baa47d401582750f720b6440788b90fa64a7a3dcc7f51bb636bc1e78df28bab35a46ed8c631b760dbc6cf836d1ba2099c6ce42e58fea376c6318dbb06de367c6d782751b06069c6ca832303ce0b946b482a71bde185c0e187fb116e1fc46ae8d8303ce318c6dd81a704aa00ac40381b51b8e0c0490b42e59b5e360c6ca81e718c636ec3fa8ddb064609d40d3804103821fec3fe88b711721fc43dc929b05ca35740158093036a175400447ff8ba2069c3ff81b30385201e6318dbb05e6360a3fac7f51b0636bc0fd81ff1b8e37ac6318dbb1b061d4c1808df08feb318c6dd8d83034e22646ca829d05560aa46d78d9f1bde35a411f92bd100e22cc3fa830105e637c46e392a5243d378e0d387f50ffe06d400081c0913322646cf82751b06069c6f18daf2546357404a80f7014e1f543e888b3116e1fd440181b50ba608a26f1c8991b3e4a546c1489998c636ec6c182a51b5e37bc30b92790ff622dc44c87f1253237bc6318dbb1b06069c17c8dd1258237b48fa85ff0c9a19dc0da84710066378a960c2670719498693087f2a57f027c2d5525d8af2158a91dc6250cc248ec0f15201828e4802631cc631b8e360c185830d24b94af63298293012e08a295dc11505cd4ae651687ab14614ade04b828d04514ad62bc86490ebd4ace02981dea56304dc957c5bd0311485e2fc92171bd54ab61f1847d07e54aae91f87f0a5531c6c175484590f62112953c6050d154a8692f87f0a52b09246ae528f8c3617ba6b8c417003d319604a80ae98c736bc6c18d7103ce36540f2832f03fe37ac30f81e100a2014c00a8c6318ca4a3c175521f9b06069c9504225812e0892177c5e30bd2078c00a82ee9ae3487c1978d70a4af004c00c81e30bca0bba90fcdaf1b2a4a5413a8281243e0a0c92b52959b5e360c0d39295116e1fc494d92a725434a840da52a79b0618046f88d83254b17e492d52a39b064a860158d5ca52b36546d792951ae14a7e04980e3014d4a5640187fb1b06069c19092950382175c30b8005008237bc6b4929b0452367c94ec661054e495294dcd83253309546ae4d719ae20b9a112c1a7047e08926b8cd83022a35c4174871b062e37c294bc6d30d154a566c181a706420cbc6ca81e703854a4e0ad836aa52315cc2b1528f8e3e1d5c2b1528d8c0e192a945c4450c954a2637f864aa42f1d4c6f84de3a42e378a943c05303c14a163148562a42f360c17f83011ae237c43b1c039242d1d6e3ad854d0ec5224e4598892a50703dc6ae5281a4c6029a93fc8b90fa549f640387bf0fcd49ee2f486c88f6b1ed400447bb8f761f4c05342d5850e0b5293cc1a904ea070c0e283230082376c1518d68a4ef184c93ac6e10c6149ce33185aa8fcb124424485aa8f8f1f1c3f252718b4a125a937c02901ee029a936c04f0ac5102e1f2840aa4d7014c2b152698c32192a933c04d03bd499616c92638fa6498645c880e9143076c0ee80130bc608ea3e1c7c31141497e45b87faa4bb35c46ef8df0a4b71d4c6f5525981ee02aa3dbc7b70ff51efe3df87fe911b202c2ec87c31119495e6f78d690cc2495604d823aa4a70f9c02784b70c46107a928c68b249f195c32c85aaa49b06042d5524b8ff622dc406524986ca0ba211cc0190471491e40682d68f6f1edc4478630a48b1ff4921c8b91009490632d8238a47f22dc401523d8aee05ba91dc013046d126e2a7834e892b126c2c88494a473119c24b5237802a105c09b857b08b148d644f87d790f61f5a919c573246316f4296522f8faa210e45988429137226c916c8b30fe948ae33280a10471377e08a8db38e360bb2349c65b0d211a3e34785dd0d251f9e0d58041051a071206cc8c90fcd035e06b801301b136860bd82ec9b3b063c4ae4d9b9b3636746d582911b65367613e82791bbd366e6cd8da1050e3672914c17d014216aa913c5490a8e026404e85aaa44b026c32d823aa447189432a86d0a44315040ab484f915a213a90fcd951b5e09dc6cf521d802e002c3078408a43707cc0f38d84a40f17249035219854231c2222c445086e158a638c6610d95116e6388c730ac5115622d854b08a9485e1f285270c1e102a90ac65f0cba16aa909c57b02d948460bd817d003d483e2bd816ea41b21fc31bc8bf10c918d631b85d10c69482e45f887e8903117c240485f88d613023e2c7c510bd48262e4841308c613b425d5207882612fa902c72105d91b3e330823a8d9b1b3c2f186cca4071d1c1e1520186ce05c62be816e82cf05c42a78166a3ff027c11c51fd86aa0e4416f8328a3f704f40918156a3f315742a6808308ad47de16f837b063947d66f78ded0db636ba8f9c11505d547c60d381b4a3df47bc01580251ab547be71680231b01) (ReplayFast.packedGroup 6 0x1d82355c4650bdd16162c2878688d317bc23486ab09714d6601a808690cb10cc432851a8f6b1ed43f844b5a42a12d42375357882612ea9aac46709254d4e20784a490eb18c443a8890a6a300dc202534f8c161a32456c14b11594d36040810ca697483428d52ed8b7e4bb2993c0810af21924993534987da147423f885590aa21a29a3c4a925ba1e2a9a2c51d0c6e21fc2e0442d8b6a0fb4216851c915f1f1445753438ece1e22956d2ad08ad4d06460877aa67f183c203533d88c612e299dc69b095149868f8926105b54ce62fc91f0a66f16f40c253358e4e147a98bd2150d951f063e085d8a5ab1d1c3cb52cf8c12101a95bc45f09454ab62ae875ea46f00e4203521b8d320ecc3c651fb890e16aa8fbc6090805234e3fb87d70161232639f875e917f104c228452f811600d401b852e9173022c45bc035006e14aa45ac14b116701242b143ff87fe4b0a458c60b0c1a1d642ae8450915b052400f48078e56201a453c00b246d22961aa91f6914715ac8fd4897862a4c5a445c4f3259d22262e492d4836b180c0da488783524ada420c5fd2559173e0f8921a838b06a40e241c38352070a114c1ab045108ae0d5822a87e30f8c1f843f387c60fca252c5c30949147e285851e8a37142c28d45218a1614822e0c5c10b9d1e262e287888323171c0c8478b8b8a1e2a3c3c5c50f0d1e3e2e2878e8957170c25544a98b8612a2251c5c30945129e2e184a690672104419481f9082207a439c88710e51ef644387bc801322cc00447e191661f823e6c8b30f9921d645c88748fe722e43f94855915a215238ac8b50e29151645a8544903722d440d486f917e21ba429c8bf10a5206645f881890e323244384829919220a241bc837114d21ee41b8896908f20dc42347df90f61f7a3e7c87b0f9d21e645288d28f6b22dc3da4877916e228a3edc8b70fb51c5645887148bb3222c2ec4875911217622c5c8770b1521ce43c858a90e321cc2c5486f90ea162a2a2c86f0a891ef6438854480131ef400441c78c2a06a40e352db8b824b6a986c01905d90cc638d811906620baa294c5730b7614a23c6c5c50f1935a62e58d68a43315f4986483586ce20d23fdc50f0ff536ee312921890bf172442f440387ca100a204c3e508111c8e2898722823b145408e45318a1e14c2295c50f0a5514be287852e88df0fa4237440587ca1012203c3e5080d12ee2e484ba883f0f9c20f44bd8b9212f225cc5c9097112fe2e484be89831724260479d8b961e723cac5cb0f291e662e5879898c7318c6dd47978b961e5a3cdc5cb0f354b2e3a092caa667007c6f9814302d14cc603f810ca65f00dc249532d89f6043298fc4150ac5280659d931f14014cae1c68188a65316fc0c25325a64e2cdc22c845709f60fac9928b34a64f104c27a8458a64b19b422f847ea64700d40459321802a04da98fc19714c14c7627d84529ad31d146b4531b8ac205aa98cc5c90826158a98bc30f062e3f1298ac43f0ac5215e44388569bd721ac4614481881e12042178deb10a54c4e0a3816c885b21942164805900a0f82426c8b510994c462628b4c918f23242e288c70f114c3e3b585c507521cd43c4530d8e7e0d9c3b0530b90b2212228ec50b0a394c262078430a60f1d8430e8562a60b1cec3ae47c1801221ec3e053038c0a17ba967c413259d4c062af816890d7221c43548599192216297fc6190d8d4bf63ac92cb11310cae29b8535065514a628785288feb143c3fa48ab915a22aa97dc54f0ac21d7297cc73d0c721d6297bd0f51f420c0485e5055a05e41541808f7ca5eb158c3ac8645083d4bce45e883a8693118c2d54347868e15841a452f18262051c2bb816aa5df01fc90752eda4220612975c07500d2007a974c17925cd48ce2879232a5cf0ca4972c375104620ae45f882aa5c7142c1f6851aa5c31d9c90548219192208235ec6bd25bf1d043a285eea463143c918483f908220fa96ec8cf10bb22b442e52db8ada13942e752d98c3e192a96bc03500d248440c452d589ee12fa3f7c8410fdd4b4e1898fc2a5a30ca4412c8b510492b5e39e87390bdd292e5258ad6900b201446352cf8d6a12e2966c7710ede17ba965c5130ede1c8a964c29321c914b628785bb0a594b1e287852c8a530fd429452c58b7e13c42318492a587143c2944885910e2212047c4170ac50236046800b011d226631f8898a51318643029288a57b0b7c89b52b38d7a1b042f752a58ed20df43bd52a385be44ba94dc6a90d5e17ba94cc57d02d54a561ac8328a50f0e043bd528580ea484241ac57d1069200e1c38802a50715e43228760a4f3196c11b525b90fa487e46488c6a42f171439a839d0f11482e2e28735076a1e2256cc6450e1d292e525819d15b147d639a839d1b3d37ce0978129003d37c62098458917b22fc45e486790ce1dec45a88c09bdf0b7c18e4ded886621964328deb917e212a6f1c2df06e9371e45a88669b3f17143b387a310061e246cec8bd117e232a6cac865117e1f8a6b4c6190f29357690588bc91331cec2e586390bde1dc43548794906b051c0b548078a1e1cb490a85ee8fdb221c3f64805919220e2401c7a30fff1d9c3bd47fd8aea1d720dac03303691fee2b985bd0a551fd62dd83f50a551f4e33086c88f7317d431847858c524a1a1dcc3b9067617562b1862925650ee60ee82e58e7a)) (q (ReplayFast.packedGroup 6 0x36340ff81f3041635ca6c6d445040a07b46c65445a88a35daa28cfaf04be39da84ccfad04be39d274bd0991fba3a5c12a90e0a133426473782531c61426612f82591f4d3e2e01a808a9cab42647c58e55049638a27c5c2511f15426674c8fdf04924262123c247049a097c7ca42479cba091c719544f83da07cc7cf544d83da07cc7d04e19805e00cc0158e189f17098c7c5544b86023dcaa24d16d05e63fba8ffd1ff0b55511e3308234a88b07e47ba5443a88651147e0830f1e195116186830b1e91510e8958f3f062e3ec2a20d4411c4a08fc73154418492090c7cd543f9ca241b412a8f86a87b4fa48f8543b8f321e6c3a292cca87316c42e054378b62137c2e054358b6213642e054338bba1b2aa18c5bd258550be35a84f70e1d50b634c90f2a8570ba4390871f0f2d50a60e6862aa84f11ac00f47f58ae61fd2a12c65908dd06362de81350319508e302821aa55f48449575421a5be1e6aa0fc0c3018e007aa0ec17d02f6506e03b806b003d060e0c18595031950663b4877aa82f4b3435ec7970d7a1e62a0ac633282721ec3fc54118b7e061aa07c54f0abe115aa06c41b019212eaa05c5f9281347c495081c486530bf41945407a6da0fc2a02c4ff0219500e2fc92609437286c16f8a22912b1f3c44a5401896614129ffc45f094d4ff617c8f42a7f709cc9128268a7f31adc38453f78ed219b43be53f582f611bc2d553f382f60b9a9d4d3a903214fc60bd818690ab16d41f68854a7df21cc46152d18a3e4b4418e53ed9cea092483d53eba3ba453c1808ffca7d348b43ea53e78cea1df29f2d2d11bdd4f8e9f193e727ca41c412f8e4ea7cf08fc12a82531ca94f9612382491ccd4f8e9f18f9f1c4609347c253e3a7c6388412c8f8aa7c7090c1208e28a7c308fc12a8e5ea7bf04440a6532180164c829eec00d003204da9edc0b303211ece2e687b2a7b30a9438453d78072102a9a4c5b508be10b43739348a4b71e3492d85c0a7ab16d428f443b889610ec2b153d38c3a186c2b153d18b5e147a9e7c5670ad615a451b53cd85be267a9e5c1ab047e06d29ddc24704a641f2969d3bb27964b4c89b53cb85fa0c047f153bba0164eec8d148c7918e17029e4c115026d4f1e1f6851ca78b37ac3ff53c38e3e47ca9e0c71b23e54efe6e388c10efd4ef66598d2505f2342a9ddc2f922b54ee62df8188a5a321ac40e4def870237ba921c73525a223323fdd243101d0ff61fe81350ff54ede35b879a918f231c43e53b58af2191422853b3801a021a9d8c56926914ebe04d801ea75b12ec63853ab8cc20a8411b53a9a6be12a29d3c6b509714e963939286a7470fb48c853a18c324b329cfc6190c0e17ba9ced2cd0f294e6e0e48218a73319542f752878ed24a1a2ecc5d9108a0fc29cbc2ad0d954e5691783f0a72719243b0539183fa43629b6c8470ff12d0688185191e792cfe323875a967b1afc35d85ee967718342034b39883e158a42ac51b10aa121259bc76910e12cd6307840296670dd4419c8331189280623384988aa3154450081310b7a4db2596c41309712c9e0a3816e964305140b44a61854e31c2429c06f028a214a2a8c551167d261e22f8870920f13f424b481f8e721c8a2a8cb35023e261c59e855116662cec59c85af0ace1e845a0873b0e4e147c431886d10b2207c48387950d6a29842668b36920f2804483857d0ede2cb444c838124324dfc59383531bdd298634a86b50d6e2cdc590840f095202ec530538f8a9a15840b4538d8b4e125a9bac60f08112cd64c38b3d0aa22ccc59d8b390b5e159c59f87a116821cec3939375166a13641f6851b10c621649c687950b2616a41c68186a71b1a5435a8b372717103c95b537b8afa191c1b48760930f154459d937b130e2cfa9c4c5af0ace13641f69344a70f032400f53818c8e0da43ad4987823e2ccc59c85af0ace28049c0851f0c6e21fc2e084c309ce133426c8987166e2cd409793858b7e4b1423193838812183424b53818e4e2ce29bdc55116662cec59c85af0ace2cfc9ba8b3509b20fb42e0887f0c6e4dea9bfc73b0ec14df61b4807d02cd4cd639d8794967b2cec2a88b33167a2cfc3d58b390b5e4b6c43f86370ace4dec1f6933516694dee393851aa66b2ce42d78567167e4cd49ba53798e6a4d0a995c6430bdd229e23184c090a715f41b4816c8aa32cec4298a010aa201fc45353258ac205ba441c85d1105154699593250aa213fc453c987033629822a8ca010af6241c322845908aa229c2af855d0aa2155c20984150ec64bd2992ca6126f213fc9925379940215ec0b4855f0c8a1162995ca01120e13e42df93750c8a04bc45392112655214e4298b38a6ef1ce417453258336261a429cb3b167a214c4c384eb0b5e159c59f87ab0b8221fc31b88bd266a4dd459a866d264a1ddc3b48b2ca6eb16fc9b65333828a4cca9b9c4130a094c963938b3e90a7280403f885323d7130c0864853967a2cfc3d58a0100fe15ec2d785670b8221fc4298637266a4cc40b48167166a1a3c2af866d264a1d4c39391eaa66b047c99a533189f64cc29b8c047043137b61f685b51bda14729b7cdeb0eed4db61c6818ca6d716dc0919334a6d31cfc3b05367806e021a1fdc5730e5a0fec96153658086021a9b1c0450ac54d8628b83ed26a247229afc85d0fd5023e025808ea6bb1d9c3c3535b8aba) (q (ReplayFast.packedGroup 6 0x24e61f283e90b7e13f424948678e4e219c28f47818b721e041bc8182921b15d4a184909921219b433a890c921324e43378908a88b16f4a2251d189f654f28e7d1cf220a1b6c8e8554189f6124aa9bd4431eaa0bcc78e4d9789fe54f22e7cd8d2a6e173c7c081fd1b2d54fe72a8261048d09aea2a826aaa5b1d1ca9654458aee5112a9ec3e507ce01fc2bd8452aa7713dc9d3c3e907ce4e9aa9cc4ff010954de6c68db11f4e07ac81253b587ca0f9c9da5527aa4e1ec43d5892f0bdd54d62ba95338b7a14aaa98c5750a5554be2be851107ce1cfca96c1470ac554ae0cd88d6aa53065c47955278bde24ac3d68946aa4b065447e51698e7e1e6a89fd1691fd60bcc89f4f239e663c340f38f22aa4724841f68924aa43031423584baaa3f51c434586570f2954762b385c0a6df16dc9b7851e917f13cc45f551b8d2a18b438452178a4e10221b9c7a3242d0dc61b9858906e14cae31e932a8ef3186432e85ee8b031de42c08780a903026c330948098bb31746735519936a2f9ca8bc4dd17b554560cd8954aa271acc35685eeaa230f0c0e4834caa1f065c514550d832e2872a85cc032a132a7c0cb8a30aa0f294c57f9505832e27ea925c041249501560e58054a9e3011c0424c5b98b653c2a81c5e3046d5406a09863093bb068c4ee49df8346277aa7fc19514c953f666f824918ed53ee0ca819d140553e6227808aa9ef0cd41e254f5866a53ae30f81dc96bf2d643d48b5ea9cb24149755489842653aa671c877111d32a61d18397150932660318c698f9e1fda62fc2432911313e62787a91891317662f81fd1939316e62d8c6903fa32a262dc1ff29c9315662e8c551926080462d4c55840e07ec62a4c5d99c632640fe8c5ca9e703dc16c54f19926316c1028cf2a9df187c0f054cb808e010c15a4cb98b96532c65c94bf29db31ec5504cb9a996172c53b8b97196f0ebc5c24c8b9916338c64981e9196d322ea768c8b03f632e2a76c1ef03ce3262a75c61f29d3011c0f054e7a96e539c1db83ad1501539e2e58aa107562edaa72c20b18a9538e60194e183362a7aa6fc62503b953762278106a9ab01340ed54b7a96e5352a6dc3b7176d315e62b8cb718b607ac6494c5798ae079c0f88c5498af315c0fe8c8aa9b3193433b54d787460ed45b154d58b9653545b583a314d553562e58395072e29caa69c7af0f462dfaa68ca6d16e2065c50554c796e21e845bb4cbb993a339c0f38cbaa97b00d40444d138c3e531a640cd131902534467181e9040252f2640cd1303ca324c64c81ef040e322c6408c54a9a307940f381fb03fa32e46408c5ca97b07946898cb71902316aa59c04703b532060238b1d8c3e077a588cb11163a322c0ff8cc2963b07cc0f38ca89623324c67981ed196d2b862e485cb15c22ba42e485cb15c21a6c5884ae18d321a5c5704b0f8b92172c58e8ae50d422c3a628c5c901ba03cc07d8c5119021c14a594aef81ee0b6a030c0df007a0182527ca4f14ba0ec45774a4f876e0ecc5274d3188421402641c5cb07850a6e6418d31050e0a6a698d4bd19d1320e6418d31050a33d2a67c56d17b1532ea6594cd87460e741cb8a74a997172ca658b89072a29faa65c5cb07220e6c54854c9a7d2029aa63c1df002e17baa62c7d7014d530e1d78b04a9830e5c52e54bf876a0ea454054a78b962d9c53683af16ed526601f94a698f70e9c5db429b84ea0a6c14b8c7b293232daa5ec27505120a0c63e9499197952ee31281dea9731ec43d387ad189952de2e583a1073e0e4c54854b58086036aa59c44f0a0d52c63298228a95f1b843098632a95b149c9eb429980820a64a534add95ba2ba41d78a4ca9570e8c57a54a98c3217242e586550dfe1b1aa53c6170389529604b9482a9471a042f754a1a43e1e2aa4fc04301a55276263897c8ff7025c13d87fb05a5526e3129266a933172404d91bb809a036a689d1bb1a26338c0ff8c98a92f15f43b05495860e0c2c7f051bba37633cc1018c92a37707ec1048ca8864f0c9c87a907b0522446a859cfd322fe07fc86b4327864e46ec13e90a0864f09e414390b2864b0c9c2a18324a92707fc1028da6a92315e42be808aa91f05649ef548d805a0fc491780a8a91700948f8489b8bfe521c44d8676a82b184ca0a5489812a520aa0ac5f9282a521a9cbc6550c4a1c042599396a90f00ac8f85485880e00dc10f54838ca609f416b87fb8ff608a2a3fc04128fd52061538236a8ff1854925c28105ae492c0e2547d812a09dc1144f3fa8fa3cfc1888fb0a8fb0bec17c8f0ea8f71a843c55479832e067451554778ac21e543cb862505560d0c0f15129a2523d447e582ff2249305660a8c11099a308aa3ac30b05ea3e6a894d1291e8a0c2c7dc512985e60bd478b4fcf9f9e0c2c17a8fbc9f9f3f3c17f9128981b137c60654738992133c6074c0d89a613946064c15898e136460a54718caa1a2aa37c1050a1151b67b78ffd061645eaa35c04502b23e2aa34c6b1083212e2a33c4490c1200dc20452ad8af24ab2a32c55f087e05a242ac56910a9518e79b8f6b1e2e386c01581ff26715186302860b0eb1517e2b684cd0b81044e0898099003d51762d985c0a8b7233c468885d110a128c29985c0a8b315dc03a813302d1515e0989336a1c7399c7cf826321c551561398234a8a700dc3048449080d5116098852a9b1b) (ReplayFast.packedGroup 6 0x2cc26184a497130e8c5c4566183e25262b2fc195146d222606586b9111159763438272acb7103c262842eacb301340f056578c1a182c96148af899e103c05d869b115d4ea6267840f01764ea2b2ac7970f2a1adc1de565387562ddab28c197144d593e2f1868c844705e43b48222ac9b01f4086532f8b6e219a419c5bf0b4e4cbc90843838b4e0622111c3ab04460e0c337837710661df29d4c3ab0d364ea299dc40f267558f61c5963cac0316dcb00564b8a7a0642b24c4c71759591e085810d0186010c00f564589fa04329c1d38309255446a88834aac870e7c5b0564189fa042ab1fc46309e2125a3c0c8bd0f0158f63378580a71713149c5563b832a28e2b1cd32126b158de1bd8bcc9643515c2bb8131288a05f40bd8401003e4bac590563587ea15cc6b8806d08a558ce1fa87f526aa2b82acdd59b117558c610a810c95c30ff4570956aac5f0e34b16c687092d22be37d88af095158ae2578562ac5313fc3884cb7876a32dab06c45f2c19589e73b8db701be3b82b12c2cb1629588e45b816cac431834201554b8af604c41fe954b2c3b51141f2961cac3f104c27a9554ac3b4844a2b561b8b724a92b0cc3c12c2f450c7b382ff1fdd58563df87d4ac27072410d56118d7212f2b07c66508dd583626584a49ae30f9c6b8560b8d2a4adab04d27f0f95581e3a383bb0f3958163a383bb276d580e3a38794ac03048c43355ff847e3f8aafec7670ed22edaafdc2cd13fd019e22f8066a7cf16e49f355f9859a2bb2afbd5f716f60b3457155f7857a0b1458a55e18b265782afac3a3073e2dfaaf9c41d0c5555be0e489fea6bf132405d819126be55baaf8c6cf2b7a05f42d555ef90ba21a22c5c85d0b1557b6af68bb107462f3aaf6c395075e3012af5c195143157a61c08bb0abcf2ec4af2c1951441578e08684b3020d57862d4818aabbf0e7c1ca8b68a9f753ec2a855dd87562dc2aedc5dd0d0a08ec13655d98d0a09b2570c8ad15c1575e0ca8a46a50f458c1888fd29e7f3cfc7e2912105fe3d32599cb33250d57560ca8c02aba70b940f055b58bb656d2235c3e908d637caae8c0cb0a01501603f9404ab9f32cc64482ff1a15573620280390305572e3808794ab930a8c91255c78bba177c3b955c5822a0bb2ae1c1db03ba014417255c183be01441a555bf888622dc20355bd814208ea570c417252112165708d468907120c2bf8484ab7756ec1d783a7174956ee5e783b5170d56962a6854f069948cead29232a59f110496755b98c1a196434555b78cb61a2aadac5e30d1556ce3b48866ab6315342a7834aab5f1c643b955ad816e1292ad5c347069e05241764fcf8ed21d9c5e943419f9e3d4c78d82f31e8d0cfe1a0833f0ac556a63b48767179d569e2a485aaab4b182c3068530ab47177c2f4868a966f171c59b478d88be131c350945b0f19568635080b927fd567e02180c32ad5567632d8234ab3703640c855998196481a9c3c0c5270d565e065810aab2b56541d783b716d156565e783ab16fd564e84e907d04a63e6220dc41b098148ce91984070a6156462de85aaab1f1ae406584bcab1b17242099290ab17033c00f5371a6e2087aabcc7432af1562620a862aa7cf1da49f355878cfe17baac2c54d09354dc69b88086a7cf0e0c9f35583898e2fca9b9c45726e61152ac0c1d50c5555fe3b388c6aafb18349eb552188265482abdc0cb05714d2e26c83ed26961702abcc413263254844565577897a13042098508aaeb13644e155738e4a55262bb954897130e6c1ca8b88a99b5334a6b8a90aae30f8497985808df31a6cab788af0df155be34d93feaadb0bb41a8556b825a04d400f556982fa06229fac0190a2a4fd2ab3d1150e0a4462ab2d4450aee4cfcaa453338a9e4ccaab1cebd06023a12ab0d173230611f4747555f8286047298dc54d2635015620b8054aabb164c2d48184aab737848da82051fdd55660be846b0145555e2a9851305da0d32980c54b26010f2e1e583d307b243a21e5d0d907aa45921e4c3c907a60f2c1ec90da87930f2486683d522b90f261e683c92195535e1ca94d6aaab116422995538c12102aaa8c19d034a25ca4e7c19913a525b64b68199034a2b124b6c96d033a273a4e5c4e309be13244e5554f919620ac1ba40678a1616d4437406580ca000403352dd8f1a4b749ff4b3782f22cdaa2cd4452a92516499f554d828e01f41b1816eaa9705140388168aa9304c4918554581964d5e27a9356897f032c36284bea78f16d49e354d787220e5c53f54bfa97e06640ce8956a97f27bc0d2894ea94f031c035810698a3038c628489b84c6226aa3fc1f328fd4fde2dc93f6896b164425a4ded8ad237b2216c569085922c630288b0961f0e74a5f4ae195c22c3aa4ac3b729ad523ea4794a6a8fb090ca3e4c15981a3052a39c4d328e5524e1019492a4371cd490d5465861e5252483c54b28c91c562df89068a1b143438a48a386b2228aa8ec5cb2a89539e2d7951ca42f183c90b43738ece0dcaa47c27529cd51de0289476a6d70114a4753558b7e4d52445c56b26d506d62e5888a834f069c0da4841805a210291dc2a12475509e25f84bd0836509a3a2c7450e824b3494d8798a523143c94855478b5612d604e84b4aa8b14441f3857d0e76158a49dc37d27ed242626085008ce32424487893b0ce2252aaa1c07d0c95)))) (q (q (ReplayFast.packedGroup 6 0x844a7743b9ab860ce41dc57518bfe098ca43574f90b2487c95b853f0f0d5d360a3834aa873176c30f872f0ebd35766ae9438936725b44d9574b8696377c41a574983be011c900554f85be553c98747eb9a66570c82b45398fd21fac437885d0a7212aaba3c1c905695d161098088ae8722643b7933496671da459957418ed20b7c1c08b32a41f0af40dc920f07c14ad61b492b4a41f20e44108324895312a443e4071828a01c490746838d0617bab9fc6050eb517661f185d8a4fb49f4443573d808e113c04694bd2532051ca44573b8e761e6ab9cc29f0c3e499ab5cd6b9180230143cf8c02ae6f182420457358a9e0ce4a8b57338f5e2d5ab98c61f2a2d5cbe3438494aa2f1e140f080510ac5492e30b81e7249544d6a8b89b489a32f6c2688bf09e93004c00680889cab057c0c14265a26a099472a831305f23d2289ad1352e5e3f841818fb2ae5f0bec18a8fc0a26b3c3478882fd1e3939561328f4106023d72132c31706220bfc89a424f8026003404242479caa091c132824f1c415cb636d94d8ae5743747ec81e7208d5ca636c94d898d3009c6348062ae4f07140028228ae4b1e8c76d4113821a042c0c4818300f201b4089563589f60ff43fa83f526aa04b4b1a956aab6716dcad957238cda0b1437c5721872e1e2aa2cc5772a962c84a2c571f865a0b9ab8ec9af12d206744e3571bae360c2c17f912cae373d5c1798f4aae3307ac0fe902aa6e75c449b98508a79b4f344d35515a97e2794a8a8a2cae2f5c5cb8c8f1f05f63f0ab8cc31105f23d2ab8bcfe31ebe0bfc89b57159bae10a48ca5713882a115ab88c5790a11264e4c982cb059e2dca4c9c993059a263a8f4c6e10dd647a2b87c2e7257604640b4570d813609a2b85c3812d8d5c2626984df155d31a663481a6ae0f570c0ee861f18b55c1610f8219008e078ab81c8c3110a539ab80d0f720ae079c7f756ff813608cab7ed6fd222a1b7c88656fd8dca1b848ea56fb8e360ba2ae4c179027e0e9c0c844ef8b7e118c277962ca2c717cc30a842b0dd218ca572c2732b9209a212fc97715ca0b4456f425b84be096a895d1631f8244d4182912aa2c75bec7f082f322c55bee17882f91fa55a960b3816f025e15542ad81452d495be61ab81b905be40b2b7bd6bf1a115b2e09781828953216490f84a8a1c715f43ae4fdfaa621cba787c1ff290d38b604980aa9c33010414081c4806338647878e13006238b2787c029005a3c5274ccf9d1f9a07cc7bc42619e1e0c0c7e9425f84c2097c12982551d31097e1308e7104be438a130c26104c6095c733425b9fbe096c711826521c5096e12d96ca9fbf3ea471982591fbd5bd61728b38ade7005c00a800b019e507c28156f18cc608d2b77d5130e11571e38c95c70e5d3dce7b991850616402a2c2c50f0a261cba254c4a9094e14fc2c256ed8e8e08ec3318794add71ae4b4956e9801e002c17585e503c15b9e21483f0adcb0b9c17480150bca078a7aac0dd2d322f6c2748c009e9b3d347aa83131e1d5b8e39d937aadc31c9cb6fc8670a6a367a332c665046d57061a385e50e865702b6ecb750f562dcab47cb930f562e52b3fc0cf2cfd56f63d08b94ab734824b4482ad055e0d3a623c6410c764b325e3cbc7075e0e545fb4bc7975a0e8c5e34bff97fe1ea43d78c4697ff2ff43d08bfe983f307c3d087af17c1533602593de87ff1cb42ba83fe80ab01cc02a4b899712533249dc7ad127512d62d384b4916315e445853d18ace4f42a5bc5672d1d122624495b8a78f15a49e3548fa96e523a92bc6652b790bbe19e829d24ae0bbc11d52f5a5f24bd29a4c4cf26914d862109360a9cb01f4a7252af831a4aba432c56910c912062628480927716e449d449b89361d82b6dc3a71bc55b6620c84c0adaf1c3c2468708adab1c6c397535b8a964d6ab69d467006e1024307875eada318ec20a8450988b31143d88bfcad9f30ec3d88bf4983f2f7c3d48c1ead9b1adc99a56cb84ba38a2b64c73d0ec158f6393963cad8f16cc2b38866ad8b18ec3b056c38c161cbab60c77706121df276dc7670ef9383670680f31db55afe28a851305d55af6323836aad771d9c3c556b9ad72302c3d58c08ad731e943d08c06ad6f1e8451856b5a42a1b22b3fc463083559b6b3f966d17b959fe272967ead6713c408456b18c8a1152675cceb0b555abe1db947aaa4313d4a9056ad8a9e0d42b55c3ab170958be27e962ead53119c05144658d0e125c23295bd04dd5a9e2d9877cad4b48442d556a3935a5a8626a8bd6ad335a644d684eb17b95a7e31186caad3b126424a84630a0d5a6e27384cd13610d8e0a383632a210dfe1bf8bb4ad33139c27289b6ad2f16cc3ff56958c1e1262b49c0cb09e2118c25e56919aba1df2b47c5af0a355a360ea82b2869317241a4558b819a562ab45c83303155a2623184ed16595a1e2d284c0ad0b104c444566d89ca59b2b41d41f020d5a060618df2acff134c5eb567d8b4e0612b3dc4190ac51e362d8878cacf304c40b3558389be560ab3bd2cb25354c962a69324aceb020499647458e8a1e5ab39c1c9042d59c627284df17a959be49c892cacdb13345f94b6d89b22db2b35c60d081559a60cb8a2498f732dc63d8b96accf0fb451e56658b4e4e0a90bc039242d590e1cd9642a9570e54a55452b8a564cfc963538589e24e12b31c107021a) (ReplayFast.packedGroup 6 0x5ffc461888528be539c47a84c32a795ffe1f29445274a23eabfed525033a236a9dac4ff276954960d19524aff71da4491493d85be0e4489149238ad60e1cb0048f9927a248c0ce88f8aa6f510ca9b82f505fe3f4abfcc11f10695fde2d0859b0ac55fd62c6858f27a51a9e03c810c8d4b1a942eb86a697a70e545e957f38bc217ac34555878d0a561a032c0ff08560192b81c65128f9596e2d99703274936562b48d95278d394e7328e27047e394a985c40f07da117cb2d930b09495fc639393d0afdf1c9c96857ed9c7639940f48e22afd71a1c38657e99afa07c47bd57e783f640aa254c4d30d2e12a294ac3a90e6a4a52befc8cf10ba4e2abe6c8b5116e0212be5c1e921a55f0e39f864706ca1d82ba7c4fb02154a5698788cd104a04f416f9294ae9706942a84a6794ce1542967c039259d5c9e2ba9230adeb132433687672e4a1a5cba788baa13f15040c84ef9917624ea769ced304f60a1484f4ed39df209e47695477a8ee49ae93596f487bb0f7486554ff8e7e438c0a3974aa05b410c7bc830120594b9e09f92e6a3f33de417f902c96bb16dca7f4b5b9bbe0d325acc14502dd2d4e39e86390ec12d265a490d1207e079c7e54b4996923e940f78f7e969307a40fd9022964b15848fc80830ec6484a591cda71b1e079c6bd4a05823e060a487c90f16b5280e0499726921f2c8c5ac85510e76280c5ae92831692243c50297552e86191c35a86b714962d4c59282bd06ba13348684a0596462d642a8873b1406525c50256e78c0e4e825accb2316b1009e01396e696475f0c59153e58e4e048c445835927c95f262ba8760af8f1cec2bc8c470ec12cc682081ff20352c8e5918b30a9ff15a428f4b23afbe1cec50190e3292e181c2be94ff2f862c8c48585cb2dc644cc94188991496161435a871b165e5f1c5948147069a54b402996f4af8f0c840dc835705be5f9481653a18e765cec9d08796a9ff5f0ca7f8a0312165f7c35b91338e765d0ca4b4b31a9f62992501d7cb16b61cec5018b310aa22d74b0293b72caa0e3c3b2876f14ce1ebc1be8a6502f2242c44c8b2914960d4c1c682e905be3ecc899837503da5f32533ca6716b12cc659797c316612cae80e8ed5051a41c2501cb2b06ce154450197c716560d9ca7fd4ff0aa12cae595857d2f915f1608f955c89030fb42404b2b96b65f2cbf28b2b2f895f962e594df2b865f8e2d0933494cf06745334b2baf96292c2a882bd2fc61ebc5958b3103720e341bd901c940b068c50257e39496154415e8b29037215445ac8b2f06fa0e3480e57e183fe3df2be7c1b92f9d5f7e5ae8550afbb16a42c98188afb701140a657d987760daabebc035026d5f569678758afa7057c3b18456a5cf0b7c0bc838125cd4b969728324afa30774a6f86270f355f3e1d2902eaf9b20b44128324ae67356471581fd1cd136566ca8156a5470e4495152e98e6a04fc1cd837b0ed62d7e16f92e896bb2d7c5ac87b116b92d7e3d6973296b715445af87af0f462d6a501ca050f5e280a988d7cd099a4c42be6cb47098e2d0abe5c3692f931544a7f8a052f8e1542a7fc7af29fe280abe3c19514cd5f165928b232f871ebc2a857c18c0a1bfc3464ae795ce2b7c3d78ae2af7f01140ae8084af7b4a84a4c57bb8c2a1edabdcd5c51b420612bdbc03716755ed62ae8758af6711e407a89bcaf631d6439f873905d55ebe23c89bcaf5b01f424157a7aaca10129c9c5790e7e0d949c9536da6da069abcfd79f278d4a3639f857d24324a343ae44838afa5e9a052c0a50cea120a195c32b0a3d5eae6ce878aa68f1a849a357a98ed61e2a254c4a929cd5e9e1b4816ea5fb1cec97e57a58afa5e8e39d97430eb152de31b94b6af431cfc1a6579f90c621649c5579d8eb21d74995836aaf371924bc65799a7a6192a5d0c72b0e5a4aca5c9c3ed21f1219e2db856910cd197e32f846e94f72e845c9819d14f54fbe3b4850b27de4e92bcbc5790ec15e562ed86190e5e1d62bc9c57926315e460a19298a6674ccc0b7578f9642552cab2522187da13649e3886910da213c3e39221085d5e362bc845895eb3f1c81d81e72199297657a83ab075a297257aca51076e2bd2bc5c563087e05babc4c97715c6066c52656e78bee5b9ab93c0f1014d221e30b8653051e5c9a3f3d25f247e1f9c2eb88868f6f1edc0e257879bf6479421491caaf0b009c8f74707ae861c1abc1c9b50f4226eabc0c73f06ce15f490c875d0c0e5b52915c567081e4d249c451ffa456196c8ff577f85e64552bbec37b070e2a3abbdc3a72e815de602394bcaeef1c9cba05775825e0612b21c66d2ae129a6b21977314ea0e4c534577387220e6453550f1a1de43cc36a90f0aee348bc057576f81ce03846a8576d88525232a96c5cb2a595dae4799210aed305144595643872a590a04cc09901a55d9e0f0815d05c909461288f84ac9f176cb2757658ac65d8e21e8049083d2d8e6b280f11c052d865b38a6d074e2d8a1b7c36f05160c8c5b0569f8ac64854b4f5761828e0ef2bafd6f1288e1e52baec4fd259d186e30d93d3088a5d6e2ba8408a4bb192c39f925ca50f04c40c14f4d8c321954a9348979e9a225c9434fb186263ec2bacc2fd22553f167e282f7061a3eca7e2cfc506024482432c3ed10c9264e034807f02ba2ce212fc99304bd5d5e2be836927255d563819742aea7)) (q (ReplayFast.packedGroup 6 0x1b3a666c5130a224e7a665c6130bea082493a4cc78c4a0aac0f14cb5906e1a8a646c27d2961321613e8653045220243eb9258850f0a1c6464c798aaa151c0b74c6f841e53c262cc6151c3118ce01b966a85ab17e40f686150c650a1e6428ccb050e3e547104287998e31640128e4f047a321466581fd19b61fc43fc87f324be21ec40782d519a604046378cd90dca4e6416b8cb504ea0a1c66694f519aa17e421594ae98df316416a8cd3004a07f466d87f910f631bc83c8cd498df1864719966085ab31647278c6f19a2335416a86191c6609b216acc5918de334466a8421004a07f466d87f124be32146658cd92732569c65a80e90422187c63c93ef05aa1b6c66b4c6f98b200940fe8cdb0fee1f3c7278cc918f231bc13680f300c600fc65a977f272e3364bd982d599aa316466c82d519b95ece3718cdcaeff331c727823d18de09b49cb8cd90dc25052668ce4f19a209b2bacc063000a029a16ac02503fa336c3f9880f0fe2497c727823d190a332c9cc82d5196a333415494f4acc309b472755a7804a07f466d87f3101e1fc492f8e4f047a32146659399196a084430f93ef19ae1b6c16b82750512499c63c53ef8c0a1c1432553998506598283cc1fd0dea10ac31a4cd18a1e10842148cd1091a588266dce4f047a321466591f10c0217e466d875319a93ea630c8e329f2b143c28a8e5d82be5f5a727ccc71c9e09546374e4f921e3372719c5130a2218149cc4e218b46163c0c24cc9807a03a40314c858a260c2c1798c852b8a3322400c28127dd1f7e2d1858f03110bb6289851505d909462a395a6849720043ef80be848b09141258e7120f23ea2125c24b20f20942125ce4f0496388a122c24504aa09741218f94848b0914719823f1cb9091612282571c415646186977ea8cb182c92853838c161612608c4e709d63042971c50f2b21476600b801b01a147262b492e2a25716fc9c14fc59f8a138c26f89c09f8b26f42758c0e8f2715743c984b89d733ae475691c308f647227aec4272f653ae67ae91d908f23ae27aec47708fa3aca78ec3bd2c060f0a44bc8971e3a5194788830d1eb923ee47d8fc5225523eebac88faa9335a742844f1d912e519418283091e39480e90183bca48b194c1479499248a08a2947c743251d394e19e82a92dc9244e48982c305a22dea489c991058a2742488ce5312223e741218f8892230954124906e8daf1b5c88886e7222d1b5e36b86dd221d23b648988ed12215e1608f938891db067447657358ac25cd25b0ca6916c14d262079348a80f00cca03406180460182707c0ff1c1d4ba61aa92e8aebf1d1cbaf577387365dca787c2551e1d47a637991e8ac6b24e4b1a4d158b623452aabc5152aad0fce30183f2920b16c448257778caa5f02b97c32d05d15a5e02b9784a9eb0844a7a44b58b3e12d2b07c0a12c1d1996050866487ff16ec1ff53a7a74e11faa9dd53b08fd4bd623f92f4abe31984af855798a2655e237cc4c90df14d262b49348a6c311c49b055578aaa555a9d8c5b5276159be3d09696a74b16dc9d24cb7874632da1f9c03307e5550639e861f292d54fe2ed85e50e7a18f4a9ed7c90e5d41e6131824920f10b561e782d4aa6f16fc2de840aa80f180ca0381a6a9370ab4a4d55318bfe47c2a95c11b1b653dfe0f881ef16453a6617f830320152d065a0911e96632cc474c8fa503e63fda74cc1ed03ce4412598d05d204607fc7bf41f7966254ac74c81ef03ee3e9a598d531166207ec1019024aa633de47ba82091f0154ae0f381ed2f9553e626389cca8bf17a42ee872e9c9317fca454e0f81fa03c47364e019c020a0c1408e0e9c0339241448e00a887042ca7c8106930726144c087a113054fbe0f380ed05a6204491687bf0ba347c42e88e18a7530bfc18b830b21725bec86b52b784ea0774be7491daa5624aa478c5b7070e54f223fc8f108fe2472441c4c70b6214d429f85c111064ada478c47f11e2067448c534b8af2115a984c62f261125362dd9530926324c43d487af129924c649787a1126123860d188e0a49b15cca1848e5834623928e8c19d034a235247bc19d11ed3ec627e972e9b2f05e49d44d158ace4d2a130d53728860bdc180826092730f941f486978b7e550223fc69711e611fc34b88df032e24aa482c5b9128d091ea9f824691f744ac47c8fb11f8923e689583091f8923661f4851111af05fc926447f88fe1a5c46b88f3033624aa23fc69711f224bc49583e50bd617b42f385e108fe24848e8891f099a5114b3789252a4e596a23fc45f1256131c1f285eb0bda179c2f09445124a2364a93892d1b2e23cc23f891e91b30f94a228925098e596a428c73b2ca91a5ea2f88fb2a4a23e42e183e511c61a5c22f89470332236448289411b2e24d4262893908fe511449f447f8b72142c1f68569166e2144431847f0eea146a49cc5b902f20f94a2293ef127d24162dc83e5127622eca228b370a1624fa34bc8fb28be24dc34b8941127224060cc88d88d2f23ec1f2952511c6511449f945f02f20e542f585ed0bce1784a938697122e24044a346978da615f447c85eb0bda144400e83e70bce54b4a9783670e7e2524363869705da34541b1835d120954f639391f486b70d6c16683e0a8bf23ec47e49018b6e5dda47dc8f92ffa23ec0ce890091f716cc3d783e5033a069446a944511f6) (q (ReplayFast.packedGroup 6 0x615e2bc88bea4370d9459f4ba7a4362e9ac2ac9db30a71ebc4ea521b8f461ea45d14ba7974e1ebc5d24a4994921ebc523480587421e9c162921b06aa2012ba6c73f2e9961462ea834cb09f0d9452b46ab828a01a40b743f7a946125424b83f70d5552e6a3d806711950cae41c883b104218dc1954c4fa972313ac26c73f028e0d9cbc0834a989f313c3d787a31895528e34494a2b097103c262842ca677133c99d584990520dc2964c04301a941c676a92c920e12ce61b3847f0afa1cec2e586450ea6226497e851305ce00540a18b38a3b30fa48ec583d8bca60f2959c6c508fe4aca92cd2592669611e9669334b08b0b441668980b08701fc08458419ad216849e9527586aa49d2b73c5cb243254bc1dd96e72d815e6630484452f3160fe2bc8758b07b17a436546fb8c5e1bea2b8c4cf0ae160eec1d87b10f5e2b42c1dcacd0f5a2b2a5e8c7b10f5e2f42c1cca7b0f621eb45d1583783ce3f6ab0fc57b00fe587aac7c4f72b1d60d620a86d0b06713740e058318e7660bea30951eaaef55dc282582d8eb61ce4397529b8c321d823a2d29b0e895bc6b789334af3736cc8d156918b661da41c09690a4eb0e441bd82df07c249d41ba56c186ce1cfc87156b789fa1a1c7d894670e21550e03f9542ad574eec0fb533b81764cea341c67d0d054db627c80832f354c2602780daa3f3130423f426f8d0208bc1374c458d0e1c22614cc450f5e1eac5fd4be5875e05e43b58c289563466c8bd83051ff91dde558877717c9461688184291b6d30a61c0954e8eef0674614434584e609a4b2b95b686870d0c1a2926a86531d9c39a813f076a482c46588cd117a20943bb877d2d820ca2873c3b701764d1a2b8c57100be4c221f9d36d07e52bae52387a3148927e6575835f06aa27e2575caeb06b227ea792d1f91e49426651996b714593d3e5ff8bf89d372c143d08afe93273d3c7e382ff22450966323821884a709644c9825304aa3a6a4c9d09921cd09667f08fad04b238da0b2c165132544b68c2912d1f860c348ad5441862e431a8c2d6ab1faa0c048c2543fa88250fac15c5cd21d91ede2fa87b6a137426c1448ed0afcf0fa4c1546b18d661ac406d428b84ea53acbda907d20560a2c87b57b5af6a415c13c9016af6b09dc13f90a2ab27544c15953bba7764c44a44959321b257fe0f39044ab2707a4bf353bb9faa3ebc10381ef1b1652247c15391a6223f547d782071b154c469888dcb03f636da988c20127210906ac982412bfe43a2120d3bb04823eba8e4c3e707d212e423f4b518a965ed25a5c5b523912d169888b51169613645a2582b87ce60b423f5451b056514412982591c7160ae74e8fe304aa43a2a89c6b908fe544aacad82b2b2a29bc1d68ace80cf170c033501185024042ab6c5e50e9255b2c16c4f7097560aeaca8a8ab05312cca0b4e61847e095473058279f5e41f41248e76b00338dc1218f96ae375c6cc008f1eb04b020c324821eb0470bd47125475a8ea608c79a82ff2171608e18582f31e6551d67ce94751e15325617b8c94acc338e47d782431f313dce17698229eaf3dcc7ab830d061e3c7a7abcf57062e3f5285ed0bd219943d687a96611e8543d617982f51e2542f687a82f7217908e617482e70bd208e2c11d52b0b55608622f93b0af2f04040748e0cae93187cba4527b8e765e5a8c6c7ab2cb52b762f2927a95b745747eb8adb061a0c2c8c68ddf1eb12b6e8ae8fd705e644ba52ec73b0f2d293e52e8adc949b293c5268adab03f16ec2ba92c29f9b3f3410082071f4d3f3686981fd1f99607605c9346b03716ec500581385d25bec38f90e2927b0d5449e56ab85e60bdc8055515aa2a604cb5581a10327064c54d56abaa2a067cc094b6194d22d84b5583a507622a02b55d6ab14ed6066c0c981b218e0bcc7d6581b861a0bdc7cd5819a1ae3e7418090b8b02f0d7415e83e0b02b154c90a8ad6b0275454c0981a3032a25bac09c9b5032e2592c08c2a7008612cc08280d4a9b31b54a6c580f8bfa00b41f840d581360352c06c5f9040a47c2c05c653051e08a2922c09503d609249225809985e1e8c61646cd8b96172436658078b0a1d625c0cb8116e22dec3d68b7cadbb15d42b140d1809603425c0d6dd0f5e1ec45c0541788fe1b2ca0b86c69abb1eac6ae5805853e041ac01c76f0ee24acca10529b8ede1dc494d9420a5cb0d5c16f83a503724b92c00cfd505ea3f0a6aec4df1aba4fdabffc66d18015f5e16f8b90af9715d4be551d987ce11fca9d91d90d6a1302be5d7b30e5a1d62b48d6910b815f062a794b125f55ece304860725855dfe2d485930aea1ff43b08619100d59861858fb4ac2b365c54f55a7801e0222671c5f30c9a18c467186a2a9e309a49f1890e8f6f010430a82810f6d52c63038760a4b3172ca979258a73f2e848b453998c46107a981d13705e63f8a165c35d0596432a93ac829107149663b787710b42172c0a383670afa4864be3913326564f4c94650799b5207e48704e4f80fa087a574c2a32dfd293657483b5149938ce07980b09c3309d416b4d1d88864d4266ec28905ad336e93182d699b317f46534cd78fae03dc0584ca78db6193423e86768a23144c2888cd69937326c0ff8d1c98cf329c0ff81fd18cd329e629820b194d335e32d930299ab0a841124c5983e63162669c1f32c2a3162668c1df0026) (ReplayFast.packedGroup 6 0x5ebe21397aeae833a746eb802321d203cc0a9919f04ba5d043698fe304e607f472487f70fe61f5c40780a705ae024404a8275046642721c1c59107055ca621297fea46b02c491a9728afff11e42fb948cafaf08f434757d5ac42063459d57418a12466c07a847b2e23272427289bcaccf11ec23c919f2f6e4652b12c47b08fa466c2219194abef4684c088ef4abcf2e445b881b915fd577e210850294c312cc5305579abee2bfc60082c116e151ce5f38bf907da2f6a9a6d78130a10b3e9a6962518020b3c57f534d93a261144da5247a4be491a95fc4ff26994af6b8a919c8cc7198c92a4c13a8e6304c26d8c2098f7136c4e3434597622e4451692951809054e0a983448cdf2554512805d13f5055651c9667146d054e0aa866f21d231ec95e95ed231e054c0ca83cb06ca4afc4ff41538cde4af4af6918f21d262840a9864726070d949cd4153945a1cfc57f92bf22ca4a0c0a9820703de5c447af52bda1d22a6c1e583cd06ca463c95f8a5698f75b041b388351bbe4c0c8b2466fb0ea31ec54d415582aa5f74b664519afae2ec20aac5190e76348c692866f2af2060c0aa939306ca5f0c59f83cb0aea1d8c5f392bd17b5055687495e702aa0654aef83cb13fe4afc8c7415596e22bfc51683ab231e4afc8b2928302aa07bcb88cdd7209e011c7c552bf866a4afc82755798e765b8c2be96c1028e0d9c41a8ddf30a11466abc96052d9a1dbc28c5579953619bc53790e907960af4c2752bf83ce3f8a63dc3c118f6463a95ed86717f13486091856b27a9303e32d9257257e08ea3c4c2270b5519be5b083bd231d14665458a7905d24af21a2c3450a321e24566866f2e22467a3c4c519068a348c6928acf15362b345458acb15665ffcc5087672af219bc1cb88bb157a467c8c7921f2b6a0f043c58789028e1a54398857d24320d9c98c8563254e4a34554865b0392136c15a84b12335146669083450a32629c74e8183023e04c40978c0f0e7615f4b88919f08f611f48cd91950ec65f52607cc2d177e1ddc0bc83950ed216dc99787270ad25d046078b9b00fe480228cd711233e14640cc963b18055c462be98309a430d14af6918f0782051c6918d250afa1cfc41a96c124320d9c9838ddf2f160d8c94644758e765c44c174345868a348474e8183023e2b34337919f15661ceca8f860b0c1a51848ca890d0af211e423a8ac527622aa2690d8a9068a34840ca8a3914422914521873b127619b42dc88bb3146467ac54ca9b068a629e6908be71802300c5d8963b0b724fdc8cf88bb0e76628e59b951f0c1a3a7423a91949db716e476d4bd3952a19b454f4ad395a6629c5e98c089783628c5f6839517812b4e54e8ad3072e2a32c53c3a3075e2ecac52c3af07462ed2c51c3a3075e2eaabffcacd27ee2aca939d25724e519be565866d156514664e989c70cda27421a2d515314219bc1a2868f047a09d406e8e9d21d21464abe9195005a09a47f1865b254e46740ff8f0f0fee1fcc3eb880f253e0b4c77a83cd0546463a28cc68f1ebe09a432d868b0c1618348d191950a322fe4562819514790d162ba868f0b7a0d12337d19f2baa09cc337563baffe2f9a5abcbe72c762aca337c66f16ae19b45a658a1878656548c755d5948a5754566589f8cc61dca337c66f0cea30aac4ec525249d61b6b2b986cb13707c47c1589999021752c4bd54125194b761d9937895ef166424c405980b225e402f89ac80b3016c02c8af681731a8426580b925b9625636384b3056161ae29a986b117557d621590deab1b22b4ac6536dabea4db456757359b52437c21390dcae47432417f8fae8943128451d488d911a08a2b7ac4c92e4555e62dc96f4a5cf0e9c97343a98ed60ea2a6cc5ed2af1509e8e494268be717cca6c48f986a623e22aac5552e695ae662796b8a2c707e48b1580d804a6032c07c47d301d5f062b097c09e1f17e478744b58b3212d2be9c6af0d521ad423f85eea9ff0d9ca7f4b5f874e2d7abc5c57b2f1550e62f294388c37176c30d47eb9a6a1faab91c7ad2e455bd63d196f4ae7b058cbe952e78ed24b9a383d1c90e0d48862b39220aa9f084cb9e4f4d8c0a3d321d4c3a92a9d55e627a9578ac0315acb0044698e9211a2c49cd7108b111a62ae874308d135ae0718d6a8e831d04b2a588db11a261a91cc4fd247159ee2e487492cf562462588562a6a7117c9a9588fa5be572ac01c3e707d247e235ed8030d79623629d8788b1170b14ab85123a2d63f1c1809122b11311fc27b91c8b10f15d4396863f0eb158b627e962ca6a713149a9452f8a1e22d429758858f521ebc56a5883a5d65a0ac3ac3c11712463a5ffd87517fe1e8c62057cd8a1e5f32c40c369162d58961689624b0ff1ec43d789d6b0fb4b2c959587b8d6a4cd2c3bc73f0aea143cc3b834aafbf1cfc1b287fca8f71a84bef947ab0f3143cb2b9250b0ef0d441b283b8b0eb2ffc6214c31b0ea1ec43d78c30b0eb30ac3d68c2cb0e712ec23f587197961eb45e656d189f65b42c37c5290c9561b6927868ca61715a4262930ab0d7487c9a1586988fe507ac33c3ed2329261e2e18986a2bb0f6c8ae586580fe13fcbc658638f462b32c30d5872ddd617e1a685850ba9617639e87392b0d4db61d083a314dd2c962ae864726da2c92c2dc35506ba2bb25bfcba5163206e45bf48bf8c8a22fac2cc365043d))))) (q (q (q (ReplayFast.packedGroup 6 0x79c24e919b08e2090484e8e9d005603ec05887d50fa248b491f91f10ba3174ca3e44978dfe1864302865504264a24112949b2412092a120c0c1093a466c03090e9004e11c474e802b01f602c43ea922d0f7e4a7477a8241209e079c2e842418c32084c66a40c1a8a212748cd90e9004e11c47f187d91fc612748cd90e923421b9424b8ef501de0304925904e818312748cd90e91fc6125c77a80ef23421b94030861f2912084c11280c104820adc0fd833522c903068d090e91dea0a2424e919b093e03bc372802708e20a748c78e9d012602b43e887d70fb621dc40980c10d4a0e8c16c4497893a466c87491a10dca009c2388497209e079c1418e9d005603ec66d80b0892f468403090e9004e11c424b909d1d3a00ac44dc0951909127612b802728a23a742469195005a01848748471093a335c3fb449784265ce212bd19f21d2009c2388fe304ae226c8cd84970fb34674328ce9d01f600ac4698f0e892f467c874889b23361bbc7f182570bfe018401384711d3a09cc24a80fb0056519c05892350b761f543ec91a1092e48b43e184672ea219dc0f38651209e4eac84e489ba33e43a47f18257004e11c474e82730056329c8278a4b233a1bac0ff8f0f11361fdc32686510fae468484e80af01224eaa653c02b21d2095c2ff8061004e11c40f395310fe21fdc3fc923f0fae1f0cb818ca6949701842278fe321d2095c02394890426292c0fd9165065e3044b8b4ca7a53e5cb4afb909c9823057c7c541c584ee0712125c2ab282d01866eb90e9004e11c47f1802503fa304474e945100c203cc8ca80b1091a1f543eb919b245a204c787948b233a18048d18ca704965ddc8d0424b81e61b9462f824b2139329e246919b07ca43a474e80f328a23f8c0fe82690496468430c94a30e3644dc179875322c9092e372824b05ae3bd413a92249823375c8748fe303fa00940138471233e095ca9887f70fae38cc74e4b4f804a5324c064b43a47e3232120d0e9213a0904a5242d583fe09dc2fc861505aa223c448925f0fe6071400091f09407544cac449c98676158a4c4d5750d271384608464f808e5d12131d4f91391092e0748cdc804f092c8ca82630c1a3a747f18027047a0924349909c804f092c8ca864f28a6467474e802b004e110c8cd842121d203ec0ff86f51e1e50543fb87f323421f5c40780a705ae024404a82750d9e4272327ce9d1bae008c125919504c6183401384211fc643a4a2880f303fa193c7f191f10c02468c3b197170e3636840c585bd0e5d227e50196091991098e1259195004e3a748cf889f0886514cb12919d233e466c3748e9d1fc6098c1398711169d227e8cf80271d3a375c01184211fc6098c87480f303fa3924327c7f70fae1f3cbac45f38126193a125c24b1d3a00b401384211fc6180c2f9919f21d25144422919b089e467478781ff0fee1fe43eb887b253e52bc77a91a1020a211e3809400908b00b407d84790f9b4e54058464f81ca5ca22fec02d2ee20fc22f9cfe3005a1084b12980f04c62114423889f0fb202c405780950126427477a85f301f2466a2f9c44f302246742f991a08497009c2108dd71d3a43a4079802d1fc651440fe81a718d21fdc00294c4846703d405ec4792919009e74e90e9004e02f48ca9351006e514c7f194512aca46740158f0f0fee1f5c94f82331dea466c082936482a7024c62c8041049502f60a986d3017a3a74016802721d23f8ca28849d0fee1fcc3eb880f253e08cc77a919b0e0a1c048ce91a103fe03dc16b8c5f04ea489484e449d9fc6069c78781fb03ce46748b2904f29120cbc3a992d282a702f40138e9d005a43a47f1945102a61fdc3eb929f1dea08cca37919a846703ecb3380b082a7069c78781e503ce4674827860525b102f605e86d31d3a467c23e85fd21d20974016815304e62d0c2b6823301ba02c40c187d50fb2047c42187c3108219ec33b864f265d08ce8cf847d21d2097407b8988817b02f48cd8e9d233e11f42fe90e904ba00b401381530a12037408280b11dea060c3ea8093023e210ca4688410ada16bca73887f0c6e147c74e90e9233e0974139872714cd02f674e919f08fa17f4874825d005a009c07d86ef246a02c48d087d5245a210cc078425233a186405e8e9d21d2467c12e8fe304e6069c5a281e503ce1ae4112904e817b09cc5a74027804e4654bea8dd721d2009c8ca8fe303fa51441f28d231d3a008c079919f04e639243fb87d7253e029c77a8091012a42740c195cd007204b4a0f8232804f34948cd8dd721d23a74013919f017a1c14380919d2e22468205ece9d21d2375c6928027233e0fac74e8dd7004643a40798fe328a207f430191f10fee1f5c3e780a7000a0254031909d2e2a196c953919c80c33a7401190e901e63f8ca2881fd0c0650f40584027a336008c079815304ba17f423e80b10faa1f443ec88430f9a1f6c3e18027194e46748d087030a0212742598ef5007a024c05e80bf04ea0a04142904f231e53d48b28207032e0182692d1eb1a4743a474e8dd701e6348c69297411ebe466c28487050e021b4c8ce91a10416317c84e9711232a58843068fe328a216f491b8f0f2bc21fcc4078e19181d5c4610584290bee52bc44887f31e1e3f8a7afd0e91d3a03ccbd791950c1a2cec7f19237001e3d7c18b979b2e2d55d6b8884df2ae9) (ReplayFast.packedGroup 6 0x38c8e447b79cce03bc74a44f98f6e094a073c0e72d710a66a458f5e81cf039c24b94f105321a1c38784fd09f238b410d821906d249043dfc01327650a6607384970e1e1f64716821b0432457411e941f09fe0414bdb82990f7e0d94469968b87820ae214cd01d1f3e439476a829921b9507e073926d1c5947263ec901d1f3e504c870515d81ce38b410d87d90e1e1b4c24b94f10cb6243c348860d0c16457427f81051d2e094c3db80b1183e2434a9e90dd04aa3f628aec49729e2196c348860b1c5a4e04a8a47b79cce39043db8e089c5b039c714c7d9163132ee01a8c1128d64c8400a80492b1216749584ca79f3e364476a90dd0056069c9f48e2c8a2303ec0718eee81cf039cb5c43dd87be0f72073c0e7092e53c432d87050c7214448ae8cbb283e329c8e4868728a602c4b9584791c51472624b865b0c0a1a4438291c902164ee40218832994f191460f86050e0a472456b8647011a329c2be9769006a5a2c34380b109ba1364b9691f8ad171c148e486050d2216fcb454e299cce39040f38e2881cf5ae407384970c8e1c146ab810d130545763238b189aaf355cb9f90df22ba3742b9fc0f501f636a26abce6722ba355a8ecd1d92e85522eb9f87a52915374e3238645011132166e98c852039364686e847921bd32166e98c851b215d1633f9741a5be5f743ca539d820a1c3a3c9c4b90f2610649ce4dc397b613145f84995a5be370a4c8c98f13221ebc4ca573f93b61eaca454a4b949618aab96c9d52e2b1e8c4e954c58c165cfa719c0351c65522e4ea89d10f3e274aa0fd41f21bd1f66a45901d289e4382073c0e70fb2407292ec7ad13a541c64da87ab1371000e0018c8c90ef4974a754813902641c2106c87721c2432c1068da88fb71f6c7cf8da9040a438224ec49d298a36a292ec61f163a014c92e5711963a53ac00996ed2d71392690c954103c519ee14888d28cf319e42e9867a9933392401f8c98ae073e7c1f990dcadbb0a0477754c5a98a437ab47c4210a1131c630c84b318e13b4602288b296573b445955315a1760c8c86d50798e961d4498a8ca69ba741e40f981f11ba553d6aaf92ea81cf1f64a7a8f9e81c3038470480e71aad49c62c99270a71b16549c656258f365ae258dd625163537c62bc978d1be260d292ec05124b9599ec1c968f17215896b1287ad0f622c5ab12caff0f562c0ab04c5bf2c7d33463128cd0ac0716fcab486ce8ca317b41f492b30ca157dea9a872e9f8b13a47e24d23ae762c6260fcc1f1a4557862a998069f673ecc8c9842b1b9d3ece21284271ba53d0626e84e116113b267048ecf1de2504c7644e9b82be525a58fc32d077d2c6658f8e9b0f5e1e8c58c4f119ace3ecc17a8f109acf0bcc1858f4081c303840788d669e9f5f74b014bff97fe3d3aa81c57d06d5504e30a85f90c62504ca4354f983b607740099502983f307ca7c87a31839534e2fc82052a0260325c1c73f066a1d8258fcb17163e1ea458148d391a6534c5be87a91705562628796dcaaeb5f8c2e591690f361534ae1553da6d20fb45ff54c7854a1af24a5c27505424074a2794c68d771aec59e9527129530c66188be917d61eac5f3553197a22ecaa7ccc1f183553d60f58da8a98f0104bdd54c581d63b52a57c6c508fe0a949d047d38c321f4aa52c013001a022aa46c72b0ff9522ea4581e703e63f72a45cf7b03fe412aa3ed83b153951de2f286212f2951be3248506a87b066c54e5421a53a042aa0fd837209150062f29794a7572744c3f89b69fb744c47ed82ff1eb54e8ea9f875aa72b265c4ca87a113214da669183ed1e9d4d4694e8106a5b32fdc3d08bf49ddb3a4c0718eec978f2f1c54b51a3a3f23d3c69184dd27450aee48783df23f20aec4694931926225244a387a323454a8639082e8a4db0864925c3692a2948ee1ef91f8a46b2bfc0cd8a52a3f35e0c4dc51a3926224aa8b2c01304754586baf923aa0231ad423f86af0d52172cbe992df259a144ca3b4ed1a0223b4413b8ecea02309ec808515d820203cc74a513786a21d0ca89449d893a37440778d66a13b086431297049fc33dec7648fdd0f6e3f8284dc36526d133760d18c0696372c0458a87af1635252e496894b0f5e2502619c8ad069902c66198cdc815b02b400180b0a09f1cfc1b54c658136034c632926ca09b3354b5c41cf8ee24b34a1081cf039a0ef27afc9b713b21e8c4eb4b5f827e2d7a77ad321292138ce99080849c330eec8b44dd78a9615346e1c62b27393496bee93349a47307c5ed4c33b0121ebc3d48c3299bb2fac5f687a117cd1efe3df904d05023bca66dd8472d71034604d82a301a1335e0bd8136879f0f3c8ae4cd58eb64cd439d876f2a79329e044808d0afa5da2642c20b03e2412a632c04b01a5292e2a58758910f48fc44348d3a98e2dd243bc8771ba6081c8b04877841608246e14813a13609f413d8ef2892f125c01347db8fb635f41058fdc8fb707fc0fe8dd28fb35fa40fe81e71b211efe14182891d9d0a6614c92a1034d1a9619792a88ca30f9c8fc44078842101a12bc02504ad127608080e91ddd125e12d8273121d095e07e824987be4982120c75130a101861248060818301849f4948680c300ac6324027a8a23f8c8748061233a12748cd802708e21942030cfe304ae0304030823d2eed0186874802700c2095c0608497209e)) (q (ReplayFast.packedGroup 6 0x17bc38d974c8047039c1ee84970e0a127437f98032e8647e424889830c0a09d41e7890f05923b548728da921be399c049849f007a008c05f94f10fba196c93f869108e202a21e7c49707ba1c1424e80d10dfe600cba180e723f2191460f84911306187c343958730ba144c35d94f1053a31741e787530eae0cbc19c872324d61694b0843cfa91a0f3cb1097348d77307ca77800b167648ecb9a44f984c627421eec49701a2187c30283dd3006336a248c6470922600c0688213092e181430f80e7308e038414c449181a2125c1eec605041b19541ee41a984722f9a073c0e701a206a4106849129e25d7ca7c41a98d7606a4c0180e701a2125c1069605092213e4347874489f3176c0f094f100264902248c6bb0352125c34298032e8a083610686bb0352039c06884971632457438784ff0fb6011c606420d8d7606a424b820d09f21c3c27e94f10cb6124227cc6bb22ba125a106c6bb0352600c07384970d0e2c64058985d2506307c3da820d0ec25edc2ba953d09f243723dac4970d7606a4c0180d130ba4a0c60f86870162039c58c861f0e0a561c084948d28a654f46c8915f03f63f6235dc1a901ce034435d8b8110265ae4aba87b5066a22823dac0d12e22125ca62904c8d7706a406896b90d635cec347c29d29e11996023857d2ecd13e68c981ff1fb106a606880e7035253c21eec2352d7106a61508cd081cf06a407380d08473370c26c84c717ad06a61ee890f035208e4068849709f2084c9f1870f0cb613f4248d4c50d210f760d482392fce1b4c0f280dd01a2125c11e86850cfe1a1c27c821301025edc1ee84912e821a1c058985d2f924da2248ce931fb2464c24890dc89f308e424b81090e0a087a0d4c2390352125a248c02b280508e606880e70472600cb5c80d1092e5314161861f19a90b0ea62984684735ae4068849701ce08e2125c2a129e108e63128655298a51c411a86cb09e2118c08484bb04264d6a11ac6250d8a092a087c54b0aba5182073c20f020d0356109810681a308e406a80e701a21ad435b849129e24b2424b80e701a253c406a86b70caa08d4073849701a21bfc3ec870109f2124411c80d5274e1abc35b86d30caa08f434286872b0e043c96f89911de24c541618ec90c664644332926c8923034424b80e70e021bfc6ab8c85043653c494e80d501ce034435b82390d6a25fc4c084970e021bfca2386d3047a1a1ca4e810e8473039c11c84908ccb17cc720451196de2db45b8449181a2125c07381a98e02042a087d0df1dde465ca3f904881a312440738497021e4a2432a86190c0a06a412480d50a22507c36586bb0bda03449d0451189f2113c07041a98352124608787d9163506a60738497021e4a2432a92a70c3203540d486cb265a1124962425381262d3a068d41f0e76195430c92891f521b2c2bc931901a253c2124d3ab20e261fc92e410f821e039c11cd29d29e1043e06a873b092e039c32a810f0472243cbbb868d269e1ac42ed946129e2094c2a58665275908e608784f901aa1cec0f2849701ce195411e823927561ac47a692a70a222e045958d25194e12441244511892e039c08784f904724eac35881a901a908e6087810a835318147f0410f81aa125c0738655021e06a411c868d269e508ca62894b29e20da428387bf0d8a49e211cc10f0352125c06a8475091a123c238873b03ca039c32a823d0d1208e45c08b2b1de2092434785070d9615e4af094771826145cb8185110de64eac7168ec88d1f1afc35d42498a261dbc60987968473043c06a873b01ce1b1428397572a2906a624b80d508ea123c2e580e70c0a18647d486490a0e1b1435d8b810ede57c4595410f892e039c32a9047021e243c347868d269e13c42ed94c50d9653c474b836504a60a94b3382390de63d7a087c49701ce041c0878689091e13c4243847f03522e04b018b2a835303542e580e70d824acc9668513283a16aa087c10700ee01f4040823d208e03740f280d5092e039c32a868b0a025edc2f085f1298a1b141b28b812cce50740c192b1021e3bc40d48f7b1c82407401586f3049106a677881a9037e46443da8e66a3231bcc1408ec88f6b3b5486e8f9f01260f8c01987b5034d3bc6870904b05023bc2823c0d5092e039c32a86050c324a9c27886cb1fc352bca784e958d8a11fca634c15982a306461584c51869329e6538e669a4b1bdcb6e90489827172c3c895f0981b30440c1494b8e7660fa498c11905cd1ede8cb8dd108524642358c6b10dee1bc487046b1a1be1bcc8cb45f5981a304a06ac0d52d711446720827f1d2113e63db85111fc10b0e8e48e6684a73a5c9f187d909f2094c74a85f512963b5206acd25092e039ca45972b2766010c34380b1096a24c4342823d0e021bfc36986550fb22c64134809b30ba035404097b7183e0b0ca9e93150d6217ba161ce93208e3f64a09919281ab010c05888d31262125c06a94690bde4c543198d9124760b0cc2b91a2ae573494073948129e1522e0738d25283f0a9ca784d919b22399a6e7cdcf232610ac8c853b38dfe321410d8b18a4db437414090469a4b039c24b86ff0e023494085926c89f31f6427c8e96a62b15d439587589c530f9c1f498728f6f1edc7044d2581ce125c37f8e2881cf3494073515d8e0a042a7f0ced501ca437a7afd31520393a5612a8fe09c5b) (q (ReplayFast.packedGroup 6 0x44be09f83b524864b827ebd4b32e0d34967eb82ff225d194623f80cb0ca105b66ef8db3221205b268fc6871a3e3494b20515d87ea14a466c84fb0e560fda884c0152b4d43a62758ab48ca3178432850e589be27a234fce6103bd050634f8140964b5d5c5929380a1b75e7ca8d984aa13b5a6cb5140e189d60382838c4d517e54136a739049a41a4f4234ec6d522111516572810688231cf498f41418d3a1f040a084110a89411e3229628a0231e845cb426b8d0a09aa7f0c1b90766407a432c5b510c908d635b8234982707b4a0942d5854a304a119c427046508fe11f82d49d9318f49d1415381c6054a44dc243113534762a98ec899c7184c67147a5ab7e3472254c7a5095130561b498248beb17d460a4fc581ba3f12638c2a718e1359e1828d6699b315e4b68425d84ba33627ecce192dd93ece39c93149f3f0d9cba64f7f8e7252322aac55b0aa92ce631c8b389ebf166cbbf4f4f87764e7a778c1e5256d3bb6ba494ea9d93151cc034ea18ab26052671c6d519c53a5e39e93069d270d9c9464e618e7a50e2592c369164939269f098009c830dec9514e2d836e3dfa70dc02321d115862b097610f2d383e26c89ac9bf313345f14deb8d0e13f49c64de38332269a353c4ff0d4e591a250d58f0941373e27b95969b3b06746ce49df833a277a6e1d54912d9369ec138e612cc1348e0d1819715410eb61cb83ac8d4f13fc353495992b2068c691495992b228c26cec1a313c5281e1c88393140d36562b394ce9b2340ec7be82011b2535ae28785750ba93566a2396f09aab15d43ac4ac7832e2a7a2bfc57f158e11fa6a6c5bf06924c5a692d29d04d9348e0d089b89a3f13f4bf54cdb834627ca4acc1a512b13346522819f13a5331e6018a9f033626e265bc6670e2921be28585b710dd329e27384e117a92b1e3628e18951b27c454697fb158d303673b8c0d2231327626d8b92993705e46f14b35966a47dc3ad479fa3ee588438846b18f3e1ac21eec56907b92e262dc8b88990b35ac6b04c5d9bd2358423e8df8981b11f48814bd78efe37ac4454b8987da15a439393c50a35029605288c290971cfc424c14706ce0d32251c8491096216431b84a28aff0eec35e44a38afe128a3dacb890f6915fe2bf851e96c74ca45b185a7001644aa5b6c04701152d8e419932896771dac1bb4b2b845a5562076c0ed2ede2d8a076c0fd01da03dc6a643ad875e0eb45364b0f81360a7c8dd49c980be36524c8c0f302023a824c1c17f30f125ee4bd80f701fa35624bfca5329862bc24bdce6901e236aa3f7c7ef01ee03f46aa47b58f6a53b45cb485790ae302a430c50f30d9215ec528a9e8f6b32dc3da4813946628741d789e48fdf369c0788e648fbb386c17f8e7c8fb30bfc8a447b7aa4256323dacb0f14ed1aee1b39312814b215c05246b18cda3b6a24bc49711951a466ce93a48d1f21ac5a5449d91764e9224bc8bd1db5120622f9663020e216c43080b310de1fbcb2543dd8b6a12021e7ce0f1b5e03e46a842ef8b7247d215dc0ef01f6353214dc0f51c050a663b383b728f5094e54b8aa10d4229b2106c4292381039e04a8b4e81c3137c4d740278046009a068c4e112f502fe16480b081533ecc3db4023892e02a4011922529e102a60688023053e53c2011c0d10152008c05f82250c4e18a43128047163a52cc0739219011a093c2bc94f12dda2e0c3b08b1911a60a6c106824a817f53c424b80d101ce008c05480e1017e600c023820f0426392432d849104a502fe24b80d10152084c011820f0caa039c05f40e1892e03440738023015203841078213008e3924b5c8b81266a49ec409865704a71efc11d40e1841e084c32a80bfa13a48649c987bf047653c2054c0e10152034424b80e7004602fc129899110263d3c450425381c2260c9ca88130cb61f6c8b28b1c8153034401180bf29be039c24b80a90dfe4864a8a40bf8576600c070802301ce034424b8253266a195c3b7932b049226443878813017e5bc2129c2bb01c2008c0738497272a204cace80e10532191c11e923b1daa36a473390e104a63e7a15dc0e10046039c068824905760bbc487916127c50bbe07080e704920aec39d84970e0238a437f80d10c4a1a1434395870e8a4c54a78821f05de0d94b3b8cc70eaa002c029955520210aee24b87011c521bfc06886250caa008c0738df1183e0f3c15d8da92bea43821e7cc1f092e1a1cc2e958701624c54a9e96211b9d092e19c89c8841b326c67240bf8d0a19fc0e7988e8047008c06880bf041a092c1ee8b19093a0f3c332c047243215f40f085db16a64be42c28664879f034407380bf041a011c1e7449d9a3e339c0ff8c9c8923531456b928287bb0344b5c824b84961ac21e7c085006a060a106c20d017e008c06887db29e20a74691420d8496034205fc49701a2039c01180bf041a092cc01820f039a0b0c3ad94c5039653c432d85ef15ae1cac9bd9283183e2ffc3df9367079e0fb4058868724810f3e86e8eed2475083606880bf041e125c0e6820d30060b0cb5c420da98a0832164d53d183d02fe06880e70592072407083cf2e7602fa1e7c68f01a10b2605480d10392039c24b87010d6e0aac24e80bfa3f248ec5d390db073a6152054c0e701c20922011c49707ba1bfcc0184910c0a034430f80e70c8a008c046948906ce5b04a78865b053a) (ReplayFast.packedGroup 6 0x11fc2e483e5002217ac2f6801d0bce178411b892d12562484a93801b11be54bca2282eb2c3e249448f95232712345418b83031f6d006e00b8237125a006c46a8989124224ac1bc856f123235744974237848e1ef412397fd046e23b416288d5131224dc2f385ed0bc217aca93801707ca1a2c6064247846e23b446a8989002e11fc1f28011288a587c1468941126a24dc49f82c5048e3272146c017073a23544c4847f00220f94a22961f0b9254bc11b88ed058a091c1de828d09be1394499428d833a43b41cc88ee848f08dc47682c508fe1724a97824709660ef4146424788fe1724a978237077a17842f683e5288a091c397951d0e76007423f85c92a5e0bac11b879d14d255740ad90bc848f11fc2e4952f046e23b400d80170bd6179c36483c5048e1e3c1d0839d058a50b21cec19d11fd091e1bc8017128225244028916846f23544c4847f0b9200441f4801d07ce55143288c7b098238a434a84c3046e54bcab2824714be2522123c247120a1e3c3d4819d11ea23bc2b68735073a496a123c8d5131223dc49b423791aa194400d8989002e11fc2e483e50bd617b42f0868b2d721dcc46c95350e5e08dc1f2847f0b92235432885ed0bd61dcc46c9535002e5ae41f4954506f21ef41e682470ce224d44a4893f1712251a338c1a311ba23a435888e6848f23544c48888846f30345a087768037006c46a801713125fca00dc27311aa262400b847f00220fa42f5801d07ce006c12382370ca231ec26086712d720a9488c919f1e0646e41e3818f11e5222647089368f7b005c49688e51281005e3de80172a5224aa3dec01712561ef400b83e708fe235444488ed2a7613dc2e483e51312236ca979445078a2454490952309b246941d888f291b7005c46f47bd802e23549da891e802f23549da8017126a067447a401791aa54ec00b89490f1f06744814017aa4a0f9c23f88d5111223b41d080170f1e262447b478faa4a0f9c23f88d5111223b41d080170f5215b4c4486950b92241426c819d24b6236c39a952f11dd108e2b69434802f17141f3847f11aa222447698890d2a54ec27b85c907ca007400d85e7002e238c47e952f288a262448e891711d6078c1e2893f126e04fc3c7850b07da15a44689051234a1ef40dc842329ca376248ec767128d24069f4806091ab240446a895d11e52406480891c94bf245c49f892b11e2251a4efc02d1135096e12d855093173e6c7d683031e1525760d288fc92034744480490f87ae008a1e9c3d321720f5489043d387b20f4c85d48eb922e1cd44a4428d8bce005c0f188ed0bd6006c11d8b6120e6407c1468ed6909f2ebc5d483ed175509c61388247848e15421cfc39f14d62dac1d18b66873f213c1cf94da909f2a441d08a808aa31544427898b2e9625722a8c90f13be213c2a8819d071a23aa4efc84f13be1542487c84f0aa206745338a63121e0e3452f8769140a5c2a597c3652ce523ae0c688eb2f1d2ca60c6978e94cb13fcb58498b8aa2067442746918d224c3a427ca65109e53ea485cc7b020d213e1c681830262298c094812f023e4a444c5890b0afa2ca40a392010e7e015c03f92d7168e16342c785bf0ad2158c5a6840d07da4f1c434884f085e130c5a2938702152ca653281830262298c948898b1216243c594936725ae16b45338727263e2cba9b3cb290afa060c094812f2522262c4858b2f2e1e1544720968307794a469488550a63f05e4bbd5291833229928b5cfc7062645aa8efc5b32afd2d561fe8d712521298e5aa8a63033a1542773cee72139111e21c84470ac5475eb5c8f98a39f2ec4aee8a9aa22f014c12547498e921794ae2834ca21f5bf488e91e50dea476a883d1e10db6479236cc69d220a443c36c91108d3b1a7437486df222d1a7634e9106a13b473c37286ef23bd3b9e37086f523ad381e70380e301de3a22703cee701f6381a371c6e30dda477a0d4d09d03514c662f1967b08dd4c5ea7e8cb2826715dc0995315916e1fd404541338266588a821c3ff30dd3f4e82190d703ce3f4a8aec5bb22b92d6e39f8147312e2d6cb60529b8ade517237dc2c10df5359e545919d158933661fa8cd898f7032cc3445dd8bba08ea49cca3b0176283a089c939022526261f292c508fd1a4e3498989138231ec4e842f19e7e359c18382f11e19364639e929a932f3f1c6e281eb1b21257e4af89969f8b2d2c5cc46938d263f1460c84dd18554c4e3b4970aa60f28149e352c9a31a26ca358c6b130d6357295bcbe5134d4a8e4d9811f2d8d3216a73887f0c6e5fc2074d627190a03a40798e10a51b41146cc82011f0549e610c8e612e0949ce939823aa4db0ba4b7d871f0eb9497647d92bb112d490e31e96c8a3eb60b43b04b598222158a4d1c06f16b126367bf872d30c1257e8fa895f076626324cbc9a312ea0ec44cb523b8af21042906c73d0af25b120f4c1e91b1547d61da898ca393048c02f8dec84d7177413551bbafba29728cec7692339044e2df84fb0225468e95d93f105cd43a627090e8a33b0e04b00519780464672879c76b21e54596a1597cea1e71cd45af48a1ab460ba2149c1b9203e2284a6f94d520e643cc1498ed6a2c345948b097193135464e0ee94eb2b86176c39e9806a32343dc6f080f31d4d45968b08d8b03ce36628b0cdb72e323eba8afc753121926364c683b712c1)))) (q (q (ReplayFast.packedGroup 6 0x15d4c3c4e29a46e48c26f9ca2f13e237ae0ce834e947f0d3c6f58a3f17f606945ad89b29bd737ac09888349bd728bc0ce89f08f1f15f446c88c926ed1b2695d8ddf2d8108f611e86c88aa31e3c2a84b2b965615421fbc3f70aa1328e651855084d709ac2a8498d931a15426ecd3fb0aa1375eb1685509a3f347c2a845458a8a15426acc23d1ab134ce6f58550988b31142a84c35986a1542615cc2b0aa109be13785509a2f5adc2a84c4b847a47fa574c23d15d1312611e9240969b2d342a84c3f9f62154260cc23d2ebd13be277855098035c342a84bcb847a5bfa572cae50aa12deeb2e855096bf08f49a7446588ca154258ad5db0aa12b2eaec8550948708f4ace49d1847a5202340c6810aa1099e1338550845f08bc2a8422d845a1542118c2310aa119fe33f85508d0f1a1c2a846898d121542342c6850aa109a613485508c9f2fa45ee8bf330422fea222d21f31190d3e600834f1bae290a1a7cd1713a23124600838717961da45ad8a7b069e0d5422282df15960a340bc8b5f162a0dd429a853f105a20c440d884d104a1fb419295c90166042c08384c300ae01fc0348075183258742188c3f03da1c9c18d434f96f63124600838717961da41a78c4b14f62b2c1de817928564b9449e836916291116600839117950d3e3c18c0117965ae41cb8dd9148637cc69a8d3315964ba453d8147309a1cfc1b392190b7a271ca22834f247a04cc222864e9be737cc4e88d179a2e30026f9cdd914861e0c1e08b5b828e5eb41b3883525de2d6a6eccc011baf06545654d6987764b5268dc58527065a5268bc19915950e8e2db872707461d9cb6f438d84d20e32683d10b1e6e0c5c7d240b9899602e429f981c99f303ac701455f8a96157c2ae985083eb07d47c38f9705ee3e22443d25f110d0c8e7898f0d06463c1a66fc6610bdd32be39f88ad069d2ca63b3876b179900460088b2887ef00441fb4ca3802245724c6c01113193276008958a8d4f00443534b6380222d8a64cc0112c8d1ede00887b685870044161499580222652248c01109211e4e0088792839f00440e74c978022375a64ac011287530ce0088c3299130044c234469802211a2623c011310530d6008985c98570044a514c23802259da341c0110d052b5e0088ad698430044750474580221d1235ec0110d792e860088f5e96d700447a74b6780224a3a5a6c0112b0d2d1e008941a968b0044be34b4180224e8259ec01122652c86008933295c300449c34adb80222e82548c0112f1d29ae00897a494d30044bd14a6780224bf2531c0112e85297e008975493f30044b7749cb80225a924e3c01128b126260088c4692bb0044b19494980224bb24a3c01116412506008941c90670044419493f80222b8249bc0112b3d24d6008956a915b0044456477980221de2499c011265524be00892ae925b004459e492b80224baa492c0111be5201e00888069133004444c492180224b7a48fc0112599247600892108bdf00442f7401f8022007a48cc637260d245e14e81de922b316ca8b49118022057ca7a4905820e04bc0948c7a9207432c86b83131f3909ce2af854f2639096e139825a91ff27e41ab835d06c2285a47ec4210c9523de1d6965315410c2656d916b06120c147f647bdaa0a294a047c0110b7a143c295808f24211a36b368bdb17e2133c600448980221cac2de965709125c6cb5c873b0d92547c3b094a32aba35a2244c0112a6a122439585bd2cae143c6d0868d2d72172c39d86c92a3e17ac3b094a3240a5bec0a493d28d1b1cac6d09535091216f434696fb1b661cfc0a487610f7a23ccc3c47bd8022143ca51861927a6166c3de468d8d1a154247ad6b92e3523ce68d8cb306163222477c60b2da9237e46f8d1a91db03ec62f48ebad323d544da48e99f5e436417990c891cf5ae489648e591ca325c68b830119f123964728c95195d2396179830d1a0d238e9c1989d2d851496b5c912d2d861d44292987911c3346c65982f31a15237e659830d1a9523767fe830d23b908ce18691cd1d7a37f48ee90b70c06025411948db9f5e4364186911e91b315f43af48d591aa3a341808e7891ab0bcc1868e82911316ac1a485cb0d8d218698d90e28d1b595c430868d0cb64c5a121d43f28ea244417982f504851e261768788900b15242ac875c83eb07d484a82f3211107d6186830120fd009601281eb193107a6946880503ea07a2402cdcb03d63f523dec47125c650446598c771a8e099c0158cdf113633da131c5c90a0a098c69e478f80222d4cac3438d8aa20e349f146b1802217a4b61956b0d61090e78482431c251b26008964f0d1a1954c2346b18bd257da21cc5752a6a14ac21c95888ce30c3418b8f528ca316342ce81848bdb328c65285aa8bd716ac1288553296216122f3cfb91ff60bdc7e544f99cf63a1c1798e2a84c7179c13184f90996135461544f989f2179e4e585e709a6135c4e345e7939627142758c2084c730d413184e11845178672493ed1f591306008979c84b30da412c447faaba5952136c26d0aa10fa6aa489b287cf08f41c643e59d32512c78f42f185e23c42177c38705dd0e86bb4816e873b176ca19428d80220da403e857d26fa268cb408106848f00449d74237802215ec03f9332803b004403492850309006e011918e802f41f488e829121ed004646a8989002e) (ReplayFast.packedGroup 6 0x10bc1a7831f005e01fc03e8b9930b62bb431782cd21a510be2be937f035e0e6e9929496835f0c7c0d883c1072a00bc0cc899f00fe01f403a8a9117324dd4c2d8aed173e459c7e383ed035e30fc5cd431f863e0d9c109d20129fe084c0a3873f069a0a7402382a9065615f441a817f124a5564051859924d65e2ca4b432b8b3e168c0518925048609849c1826c842753fc9008367028e1cfc2be83c30b960c7c1a6804704262c74c2881df1192176c2c24213a402051c39f8367069a084ca4b431f86ce1cfc18f812910690c7e6d990e286374e349944319866a0ad2171c3792b6506f639287272a922e7a0ddc199133d06c60ce802f170e04941bc8bcd03622f3c3d18367106a4bc408f83a3179106c6092802f170e0d9c9788125036200bc5c383670afa1d1c0a39201106a06ec6ef834d1cc20894aa68de2837700bc5c396c1024906c6092802f2dce2e1a0aad36d06f2065451e8a0f148a066439385b70ece255c3ff8d9f1176230c4628535243e21ac41f96af0a36605c51d89ff09de4c9c0aa413f805e57aa092c19d2bc900be0ce802e82430fa44a9402f805e5454090817905be00bc1f3835507360de4092834f032a29143b492e70f5a0dd429a853f24ea20b44188829059a206c42687ed117627fcae493f7274a02cc51c8a3d0216041c2df96350986015c4a08a37030a10bc08f83f3063104961f3812102f20b7c01785e106aa0e6c19083790e7659543b2876f06ea22644168831285e20943f68325032a57240db893901661adc9fc826705690486af2802f8bc200bc0928bcd0f5a0d3cb7183210e7659543b7857d11324dfc5798199134e11fc090815f077a5f442e74125805e17841aa839b06420de416f8179024a1da497387ad07be0dd4398834f105a20c4b2a881b0fda5724059813f1b865f14452413facaa1dbc174847f020e057c85c4125824a2c5c0de89ce824b178409f81252a922b6c7839334824b1784017813f05be0e6c190857d024a5bec0d883df0afa178439d82df0b960d540cc89d319c242e409087950d8a0abca008165020d06c639d93b70d7a0d3ca308607227a1b9c89d413f83ca0b7c1908b7d077a5f448b241258afa079401785e107ce0c840d9812503320922092c57d0e761d64871812114ba1e541528f5f251209b2090c5930b525574bba812902be242a017c5e107ce04fc1cd837903620b7c0bc8199005e25144a189d30afa2dfc62081bd162e0b8c5be831f23fa1cdc39981210e4a1ca4092883906b60d3c0d9c6b714d104960bc80d9105257241b88375012e1db4446412187ce00bc0d88355073604fc0cc89d3037a2c5c16f85e102f20b8c5be831f064a06ec8fe87330e6e2dfc6208943128a0de419588391076036441488192b920dc41ba88a50636025c3b68125024206cc3e0432b86aa0de41f0835b03ce0d3c18d8d1f280a2074616868f18350c7e16f837910462084415883906ea0d6c3b296cd069d0b8e1aa8379241d06f6190828d2f5a0da41de893c805f0d541cd81b102f20b7c1f383790ed24b9c93a83750a6a14fc39b882d106220a440d884d104a1fb445d83252b924e940598041050206f4452831b0b0200bc0f385ff281106f63928dc32a92042c5bc810709860a3402b807f1626305c0f9843083630f9c2f0835507360c840cc89a718862efc0d88d1f069d06c6190839b06aa17845e68199134e310c5df8b7f179216dc393891b027e0de45b48af3059a0d6cab88839107619a433580d9117a1dec0d88589023e064499480b302f605f44958106836320ec31b88190b6e1c9c1bc832b037a0c7c18e852116ba06c417185d896d30a341b48b69077a0b148664c43979a2dfc5e4872706f2310c08f8c4d069e19b4617957115e60b141468b68989b1cec1bc94052caa2ee43b2886698871cec5e6837926fa2bcc617847f069d30be166964296ff1cecaa48131138e55743ca8adb0ac117861aa837916fe43cc0ce8bcd11e206640ca8bc9134e2884aa48131128e1c9417785e096ff0f9c1aa839b06420de40ce8bcf189a0b7c0bc876925ce06541ba87310a7e0664523882d105e20c441489d5104a21743f688bb064a57240db80b31886313c9bd810b1a3e13dc5bf84c3185e30e4b05968a98874e94621810700ea2a427cbd06b1f060c0481c4f5f8afa01fc320970f30f9370ea8a87250e4e370a7aad0c11f4a0c04885493d926224f22afc5cb0afa1614b6a952d1f3e0eec2af4f538c1e5b4c2c284469e9f0aa40764e7ba8ae5b0a666d6e30e76172c2be96e724b2051c1b392192d8239ec35489c7199a4d320dac1b50b4a61ea788c2672d1a2d32786c5b70ffd05462b585b526160fb49a981512bde1472784c6b514c650ba783c1312ab93c0e22f93b10cce436a773c6b71679047608e801e9d43247cb2a4e99a7ea0b9a743d573136539ee3a385cb028e5b8c2be8367167a58149bf86a92d824a0c666816d30a1125e3d08497261d39e635c957a9baf03c471740dfaf2e383406f8e6c948759f424c46d98db23b9c375909c8cfb2b5cac445bb97ea1c9c5f744ef8b7613ba2f0cbe7177e2acc617819525d22e6c41a8a3889df13dc23194692c121a0c28984ef281a16fcb7585c9148604342f088332b8e16aa2ddc4630b76375c28784f7281a5bac2e49609258a19f4200891d148616acad785e09c93)) (q (ReplayFast.packedGroup 6 0x1af4157951f01ea02f41aa84cf069e066c18f9331136d133e26184cf0942135c0858444899f130c27584d31362042403f950e86ab2a6c54b84d3153902f636286b701ea1af4157857f0986007426784ef094229e426b8355088a02f4084807f01020daa277c4c309d6134c4b5810900fe068c4f544cf89860d3c55f84d5034625c4c218df281eb1a3400e80f5069e2aac2668abe81eb03d425084cf155103d627284d3154902f635b86c50caa02f4a6289210afe4acc35e82350a260abc7bf80f50d1a10fe00e983a81eb5314a8f85cb098649ec3248b1b087e2c8c0848249020203d467c443f8af216fc2619467087e124c2b185a726d6061205ec6b70d8a195413390d91d1e425c07d809509de17c4344860d0bea45cc21080bc89df3f5401590d90afe1af411a96ab055e411477587e70fa24a7a252c10d12ed128655e801d17e11206559801d17cd11164b7801d136910c64b689b3085f2a640cd8bf8880327bc4f884e513cd0e8e2f28fde86ef3e6405f8f8e863f0d3c17ac1971be50a36b288be6843b27b40d18ac48377367454541b1a1160c0485b41afb0f61dbc35a973b0e8e1a145a68cd508320cd431541559d7e3b1c17f8ee2805f4f7458a401d833a065400e951502aa0d3c00e8a450f5a06c43b4802f0e7e05e41ca8379035e28f428587270b6e4e9459988bb118a0b7406c8829166e20fc1bb845d044206ec10e834d027205240c880b3051a0f84166810713fe2d1c4a080a2851b0de41ae82f513fe4cbc0838081279d08763d681b1274a231441f88bb01b20de41ca81790e4e16dc5998769005e007410e83e106ba0bd44ff932f039214dc9e78191264e24e210ec2c5059a55bc50741bb86f20d4c1b295fb07c106be0d8801d148a05541a7802f0e7e05e41ca81af03761724086810709e202cc2588a392b1224ec09c959a8377007451d81bb035e15d40aa810d020e130c059821d141e030c49a93372a6624741fe84010a01087600e8a3b0aea143c0aa834f148a1eb40d8876907ce00bc39f8395058a5bd451c8ca3146e103c6cb88af268e04e4316862f148e27fc2e5836524d608720ddc1af02aa0d3c017873f003a052c08380c7009e283cac482c50d361b3467a41af8aea143c0aa834f003a29143d6802f0e7e06bc03588b513fe0b3467b41af8b7a15d445b81b107ce0074522876902aa0d3c0bc839506f224740c28935035e06ecaac822104ce0ddcb1f88291df228e20ddc5bd03620f9c2ba88b7123a061449a81af003a29143b48155069e05e41ca83791476042c0dd8ca32d5228dc110822d06ee283c417885d267506ee1a787ad06f228e42808081088627fc486835d0e4a30ba0d7c57502aa0d3c00e8a450f5a0f9c01780b3020a031449b8a3b141e5bd41628a3919464d5451b94a50a4e22bc1b2862d119105561f3802f0e7e00740ca94bf02aa143c2de8575051a06bc51d85c909ee043408588b7116a03143db89350a5506be00e8195148a06c41f394bf02aa0a3451c85b90aea16f4287839502f200bc3b481af15d6291c39f8379088a06ec41c88bb0e4a5c9496392c32fbe199c09a812d13fe605c1368a0f045a31ec49a810b020e074cbae8b1111690a362de86872c8259146999239008624d40c241bb8ed216e422288bb2c3505560ca801d03620e540bc802f07ce52fc5228769035e2bac5238379147a055428587270b6e4e946cf88bb0a86036490f8b3703221e2c22e84a0835f29142e383792c0a3c2451d8939035e28f428587270b6e06ec3f4885b032214dc2a081bd1472261c22f88631176129428d84770efd06f668b9644837716dc3938379117a21bc033877f08ba32dc51c41afac0a172c39f850f0b7a15d4c4397c30e8a27fc0d7937f1f662e0c19b97d30b9e158c38788b7116a10f404541af8b7a143c2e5863914c6247c37f95f104d904fe1968a66805f04fc00ec02f063e06ec0d7834f005e0c7c00e9549173e142c0d8839506f22e8cb338769037a16dc9d288bb11862cdc435845d051a219c1d1852117322e941f5873b0d2e4ad45cd985b185e2bb2146c02f063e0074aa48b9f174606c40d79667274a231441f8379072a05e40de85b716660d3c08f82f526fa57e41f041af803a55240d785bf09fa58bcb2294052c820274034892516c506be017831f003a55245cf81af0e4e2e8a0d7c02f063e0074aa48b9f173616d40d78dc7280a3f120d7c8c1105a007418f857d036205e41ca802f06f22e8c3b4877b06ea2e9c16e8a66803b0c7c0d8802f06f21c940d7874d08620a34217815d02be01fc0348075138e00744a48b99173e164c2d68b9b169659545d18dc7174e1da49a0442f863e06c40bc8395005e171c1468ba3021a59143b4940517362e6427b85b9173a103c240428d863e00bc1a79667005e0c7c5d181af06a606c41ca8379005e0c7c1b48aed059a0f8441d88bd0e4a30bc9d28b9b128e2e7a0d7c31f005e10bc30381af09de2d041de8ee72cce06644cf828d27222bb2277c31f005e06ec18f81b1078200bc5d281af085e15f41ca86ab02de31e40b3855b030205fc277828d0c8e18f45b2834f0d321e9cb5a91bc89df06c41ca802f30b62bb4a778996835f10bc303857d035e10c4355954300ea1794b0e872e88630c7c01781ba835f10bc303874b063e18e475081ae885f0c7c01781bb0736) (q (ReplayFast.packedGroup 6 0x6040bf844d0d8e1dcc2e484ad11ae09442a994608f8351c430586552b6a568c2c8844d0d8e1dcc6858d09095a235a226c17f2b6a172c3a386c50a02141426781072ec600d403f844d026e14545ac45919f8616448ad47b78f6a0f043d3d1bf1fde0c048a1477daba214223b6c6190c3e0aca39bc7371fda0c0c7da4737862e0bfc8a047339e863c4c1808f648e3b228413395a32b6a57146d093372aba1c744778d692d723d5c19782b10566195436380cb2d825452398cb31020a173a394c20b1f991c761dd832d2d721b9e7ab860b2daa15d42444699a37e3fbc18b8f668d2f0acca1194708a7314e47fd8fb906063c5a29cc539229a0bfc7b6468f8c02474a335d1251f960c048bc4669ae3644b4ad788d68beb3ff47b782ff229d17c615691368bb33ff48ee83171edd164618b8f4a8b1346b47f38301227116067d2910b061a43422b9c301218106d60da8c028a833ff47fb86f31f4914e618083171e8914a62d585ed19fe0c0469d451b936a274c4d38957133e27543d19294899f16f42b99878899316e41bc8727277e34821aacb87143246745cf41b5976228b45c893e517f102f60da84cf0902146c26784c9003a0d5405e8687069e13a42c496891551146e26783550889133e0da84c9003a0d5426781a50bb225a43438970899b146c34384cd1386134c4df44cd89ca13344e6451b938a13344de44cf836a132400e8355017a133c2c0968921d225a2267c1b5099200741aa8687034a25a20dac4c9003a0d5405e84c3099e06d4270851b240e2cb406785910b4e068c4a7846b0309146e0da84c709c2132400e835512d506d61aa844509c60d3c26784cb0a3606d4250451b89c60d3c26584a1099e132400e80bd0986199c1bc9207165a104c066859f159a2b3c2dc97251176487c61a85790c8a22fcbc9978d06e600dc4568a78899f132400e8355099e146c26e8aa88a370d542648445099f007427084d912cd13261aa851b099244d42708e0e899302f41aa84cf0991146e05e835509921a1c5f389af03362a52264c4ef099223aa277c4ef136a138c1a744ef89c2137c4db44c989921354b4480e181c22fa226ac4d720e226da264c34f17ce5a2426b4355817a0d5426484d517ce1a1cb49868d180658d49988bb117f228b49f2919d08c62e4226ac355099202f400e8ab3159a2a2c34396930ed20d3c07a87ad2c6a4cc4562892313dd13261aa80bd08e2132400e84d5069e136c26184ef2b322aa226ac0bd09862b6426183550992007455484c52b2e1282264c4c30992565c11c44c986aa02f426184d5069e1324acc8bf089ab02f4267c4c315b10d5605e8355099e136426f84c70986135400e8aab2b322afa26ac4d909be130cac1959917b9133e1aa84d9098e130c26784d52b2e08e40cb94051451135654b96851525133e00e81a3021604340658aa500fe27aa1aac4c306aa1a1c2678a95034627a4a02810b1546032c2668aae899f0d54343801d032e289ca028dcf1bf22f521fcc0b114c61c3a1aac4c307f2042c06580f506aa2a74a3e8ab515a258d49988a8c86ab032c07a801d06aa4cc418f44639c325ae21fcc4c309a6042c06580f507f200742678bad17ea58d499887ab17de467451443f989a62a5c28d8ac1150e1ec4b1a9331157646744f540bd817a135435c85290a721b0c261854108c630ac2df84932b2e0fe4b4c801d0b03160427584e7155516064b384e512e10fe628985bf24120fe40678c9d123a0d2438e818502225e4a2a0c6b90d2a130c2a08be92b2e03822a0d6b90cce00742fa45298a72120426a80bd0d725ae41bc86c30d2a199c6158541180630145d895fd153657b45f2878b1722232c45e8581274a1c945fc8fb30a525f7c94445418d725ae400e86950cce0de45668a8b159e56a41cb878b119622f43be8581274a160c3928ac507523dfc7d9852914f20d94944453989aa1ae405e84c30a720d3c26d84710d721a54a3885f111622f6a29cc4d50d7202f434a84c30cce0de426f84e12d7214e4603801d15a114e67e796a71176487cacb866889ab02f434a866706f2135429c85410cd6131c5fa8bf72bfa1e8476d88bb178e5282335c54106f202c45d58bed17d61dacb5388bb152a487c5e0878a8a8300742a084c7016217d655b8ab906f21d9cb5388bb243e32a43c5454186f217d40588c25184e2ef42d985408beb00741bc85b115821ebc5618a870a831d9c2a04539817a135434a866706f2120429c8bf1186e2f0c61c85b92b521e8c2a0c3972f565c9229cc0bd09aa15041a786950986132c22f85f10472300c5d889b52bfa16e454d81792bda042c0598539032204eca028a2c8a73170c29c45f18cce00745678b29159a00741bc87a31db622ec90f878b072e2a2a2a0c6550da656d436344d5817a1a1cb5c86950cce0de42fa834f0be215047e785b30efa22ec90f866909aa2fcc5e29721187919a64db89a92e4227622fac5d90be31a1c05e86550d8e03d43108cd90af250022f0ca57003a2bfa2ecc4d7003a162427584d312d5135e2ec8bf109ae26d22ecc4eb09a626c22c4c4a109ae11122a0cc3b09aa275a29fc3790b665fba29bca8d15a1146eb8484ee899f0d5426784ef8902132425044cfab06134c5f14355869e560c5f440bd8d6e1b1405e86890c1618144a585f4817b1adc36286551242) (ReplayFast.packedGroup 6 0x1c041a1839b2a290d0e0bf818109fe13dc08396f3018624d42378cd506571d6c8fa95af04a1028e0bf87050e021b4ca6584f90c9e196427f84f7020a3e2ca3582b7056a0cac0b08925014616641a195d28cb3193c24894bc8c9f00d4608815f2a7113e627c815f041e0ad4082951489f3079410c939b0be21ed41e0913f09f203dc62f908d1f1a0bcc84045f19242073c3ca45d79aea3e647c98f8f0852307a06acd0105e63442044c0bd0bae17c404490c105fe3cda044c5f1017a175c3ee802b011e035404486d304ce193c3fb87d70cb23dbc7b583df01ee07fca01465985fe421404a926e8c9f3c3c3ec94628be302f42eb808f0da609d41338e2f1f223e9478b80951ffa0f7c93780f724c9175e05e85d71ffa175c08f808f01aa022405e910d0be2193c8ea914f03fe0bcc42d882d06d245ea327c0d5011e19fcad785d702fe06040449383017a04c43878d3d2a8e1a3a2f8c6b70e1d175e0c080d50ec6023c04493830e4a1a1433f80bd0e1e1adca8986b92b5e1cac5ff85d70be233bc86090f927ea0bcc05f86a721a211540af95148be3023c38786b7016219fc36980bd04ce199c2f888551cb23abc60f823f03fe124422a8e45041e2c622f8c0f7011e1c3c35b817f030202f413a83df0da60b648fc8811021648b4aa38f0f1a71175e7178ca51f4a3fc49fa80bf01ee0f7c35391f881131b4c05e827504ce1bfc0448e2f1f223e947fc8ffd012a323425f923f101a1d4c7e5835d29e5022605e80890ea644a2044c6ff0da602f41338089097e3acc855910d23b614e607b8c5e897f1bfc3238a631631022605e808907fb4304179875321a102260f286ff017a099c0fe81c12996191401a8f8b01122494061810a81ab023c34280bd0a72047c06a83fd0c5a1bfc9f580b115b248dc60f8647163224345ff80bf1bda43e40fe8ff087fb02f4047827504ce0ff436984bf1ff638bc7c88fa51fee025407b82d710222034449923f0452175c3dc43fd817a2cc40f2808f01aa1a14369827504ce196432783fd0aaa0cd438785f106ce1a3e08595148cb3023c06a80bd03aa193e3da83c10b11035635b80d50e1d12fe29484bf0ae715cc88545299d620c0473e44bf805603dc16b8811245a47c4787868e87fb60640fa85e711aa0ff404a802b01ee4a0416b43fd83f607fc8ba40d5a5962262047c0bd0e3a023c06a83fd0c0a4a9c3a994710cae4cd422543fd811e1c7405e83fd2d72112c759910d23aa3ff430581ff1e1e17e4a3887f923b621ec93b43fd81aa023c38e80bd089a14e408f866727d60ff4450894b0a9615f4294864f0602430425f91488c9f474c88584bfaa2a0f7c37984bf0c9d14a62a08525863e51f2226c7553061112eb5c93ea846f173c41640d5811e1c7405e9129030205fc06a82370b3e166432c92510c16239c39d8e4911b21d7c9ee95150a9612fc2374237846e098ea62868a846f0354894817f0302195c12883fd105d0356894817f0302568c95385250cae19642e588e30a51023ead1871d04ce113404792a70cae196411b80d50efa112c1fe971b02fe14942e588d711c6239206ad2a70cb256d415a957701aa53749f74237846e023c226826704c60adc15a82111071098e0478753046e1c7405e877d089611041fe924d10dd08de04792a70cb21814226871d046e14142849577019e0334225844107fa249435883e4846f023c30295b52a86098c08381670efa030c097823684c7023cada826306d24fba131c08f0e3a112c1fe954b0c0a56d4aa195a32d8624141f2408f811e098c1b48c151c9e1422131c08f089a1c74133888d114220bc458817f026a04b42ba85bd114261e42e58263115e31ecba348b191420f94aae8755266a0d94457c8a107821ed42de96171a6a260a450c57507f9223605e871d089a568cb61886f2d720ff499a894b0a9616943be890890df0f94433c11f10b71fb441f4847acb628c241fc4750d2e278c4f689f32cb627ba40ec4750d2e278c4f689f3262627ba34bc1a30ffd11d654f881d13c9023e22695b50e3a099c04782b7056a11d434b882f10730cd41b5482f91c25c6c3ad94c5030205fc9c192508d2f5ae4bec82c288eb1134133808f056a0adc38e84750afa0ff223ad5b508ea182c34592190cb253a4267c1072aed11d689683e502be0cd408384750f6d023e226871d0efa133c047857b07fa5c6c1b3871d099e113404795b504ce596434b82b2905b1784416801d16062bf4b2d8af0905b296c52a965b14a11a5e3be857b30620f021fed8312d71023e3be95b5011e59641b581f716365c6a047d55d2c0e5ae4b8d83e50eaa1d34ad1865107ca5b0c99b83fd011d133e34b877d2b461c7426780c3018e24d4b61874712965ae23a3d5a32d861d1a412c7ff03462a7c40eca81233a2a623ffcd6715991fb600e87e7032e2ec45fc8c030ad60b8a3f3ca1d146228ac9898a2c8f830074a824747a25a0dac39f983e899f05fc28285c9099e55f471993728d2f04a40978c7b193a14122c8d0a5295a42ba226d5b50e3a099c32a9471254e18343058591089a4e5c157877d0966211c06180c7020a1b1c34b940f0e8e4ab49a5836b124a4c023a3c74706a116462c896b8889b51c43058655254e1c7422687b70b231b144a5850087cb0f942c8444da8e2182c38e87c107ca51c432a95b52b46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c08d8217128251ba08dc2af2d721b0458d93ef06ae5d3c22787ef0491039e0fb821916350266b5c86c10b961d4c3aa811b0436173c58d408f800e1a043448687017a099c047848d091e121c04c80e702ba3d5c0b485e50a261c8411b93f311110ade1579828846f0cbc2bf832d312905a6003808f091e12343448267017a1a1c340809901ce05742988f5718565cbc31282b10d8618643128621280215e42838105022d057638d8fde81cf121c247848d07ca573c9c18fdf0e3216ac1f287170bca573cb8d87530eaa1cac07382ab02f6045c08d857f24321b1c278951482370f0436297630ac60574bed4117843608da073d417096612bc1588563049601442aa811706d2053204cc007011e121c247848d0d1202f413380e72e360f94ae793831fbe179438b87190f2a16ac3aa872b02360acc15b804d0132545c107803b12390266026824b067212c493584fb0131046eb8d83e50eaa1d4c1e08319170648641b2882d0e625452073c007011e121c247848d04ce039c2f287210e361c7c3ca8f5702320f0408c82b3056e0134b2c9753041e1d6401d922704a2046c00f40e7800e023c247848d0d12099c7ef8f5702320ba2047c0070d021a2405e826728da3ff469e8f6f062e0bfc8ee914f2daa0cc438d867d18565cbc31186290565001e05e808f0d0a001c07386ff0d6e544c380871b0e3e05a42ec80b11f661d642bc962105923da47f88317238105a6003808f0d0a039ca89871b0e42144c35c86ff022a5ec47d985490afa4f7432f88d681cf05a4003826702324aec0734119865e0cb415940e7800e0464390808f04ce5b341d1870507823ecc159800702321c6c04783a30e0a1c7c3ac81690afa0dac10787212d9a099c15b80b30f6a1a643be80e68747023c00381190e425b3438d80bd040d04660b48007011e1a141338b4d2e5e1db4ac982b71e22075c3148627039a5afc1b591f305d65ba42be801902320b942c685c901a6619429588ef0eb105a6003808f074605a2187c5811e2e3fec1878fca8b0316047b6830d1ea11606185831722f1081e3da83c1235a3d8c18b8fe682d305a41038057011e02f431687050dfe514c3588a630c8a19641fc8c1f17fe02fc6f68ff1061645ba103c00705ba023c05e81690e0a318c1d185810d6212fc10381fd1f951ac646e917a8cb330d43fe43a38d0a5b5438d85750aa10e6e2de82e72576003c9194169800e022404740a38d6e2484b0292a10f2902263428c350ec21d6c2ba96d4800f023c34280890e021c14051839b000e087ca3a971b19aa2c6461a92830ec215d459a80bf0d623f346f24007811e001c61a83a2800f001c04780890e0a0e6c0b49613064219fc342870101460f4436980bd04ea173c58c87b91f6654545a680dd0c2219640e1925f101a0b5c3ecd7231e7919666cc8f8329a6419a1d1c007011e0224382839b02d2584c13387010632028c328955d03a620e40ea83391e22144c39187550ac6545425884ff083d05a6047867f0d0a022438080a3000e0f441cd870504ce039c1e0836b024e0acc15b81cd016202cc5a68fb30e39001e1cd80a3011e02249c7955d2b96001c41a81278f6a5862003c08901460e6c9c7808f2aba572c0a787050e021b4c13a8267240215f49bd87590f6a039c1e08169163225ecb9983df05660adc025814323f20b640f0890b1022203c2f280210fc249fcb6180a70a2e001c04a81271e550e6e04480a3011e0e8cb8d865907ca4e0c38082670e0a194461a839a8cb3023c38086850cfe099ca8a810506860c641b543a38146023c04487010d0a19fc1d183d1924219621d1c3d101460224047868504ce30d41d143d18146023c0448701186a0f4432cd55d0f290f4604780890e021a1433f82670cb20f4458c4659811e02c461a8057014602243828701017a099c0f28659056e0ad41e081d510720984941898d0e4a5edc60f8bff05922194a3a86b183fe08247e44659820a093c04684f3293d0c6618c82b687471c14380857d26f648643ac8b1927060e6c2c68b110f4a0e8ca74439ba92e05749bd857d0cca158c15a84b12ec6105408285028147023c04487050d0a099c05181310fb20e6c38287010d0a19fc61a937b0cb21ac23ecc15f09f305848fa40a3811e022438086850cfe099c05194cb02a20f46a8a8343820a0adc15a97470be20f020a8c0352a723e2a051c0a3011e022438287010d0a19fc0a883432a29054604787050e021a1433f815112421e5432c81cf0435054608f808f0e0a1b4c13380e72c26054419a85cf163244547d78e77182640aa0a8c08f0e0a584c38080bd04ce0adc78880b31f6613e4a8a885b07a213fc27b80b117fe42645e38151183d1ee658c882c89f343dc8778fa11b5607261028b1881cf0f043da8fa11b5639a483990ef12f6039a051c11f011e022438287010d0a19fc05e8267014613e410f821b039207342f883c1169a0adc05983691f66216c3bec0b10e3b2ffca8a83df09fe13dc0da9099183e065c0a88a9689f3099c047867f0d0a022405187050e0202f433384f906a6196438e8c350d611c7608f951509fe13dc08380c3018e24d442d8b1901622ffc1ef8c1f2132017cc10922109411ac6098816324021d641e096c305660adc2f296588cb31c0449087450f2a5f643b781312d8629aa27cc0a30e0a) (ReplayFast.packedGroup 6 0x4661b285cb27e616ac3909248817b0c043008267050e172c46b92bb0ede420c728893301ee0f7c01990870de6498202ad1ef2206429c8e5889b1d59001e0038687023604642468055039a057c01a80bd026e145c7ca8169090e1a04344847104ce607c3958c2b046e5ae4ad788d719ee32cc6a182291a6d08de7ca815f006a172c1e88e1929960dac9b5801f068648ec3df40bd80aa04b408d81cd02be05a400381190d021a2434380bd046e24841e887951c321dbc48f836b2d86083c5254237ad7204b4433422983fe0fca0e6c11b00aa07340b1822902d2001c08c8487091a1a043438267046e04a4097970f12160ac46158513056e141c22b855711ae1dbcad78318856f04bc094967f193a556449242b1ae26141c20c8c9d114d08de08d8367039b05a40038687017a0ac415b81cd2c262c6c41641cd80aa0adc11481690236047c00386890d0e02f41b5821b039a08da18cd6b90f6d08de6448236856f05a40038119091a046c15b836b0436607c0e6872b18550ade1148169000e0464246811b00aa1a04344868704ce0c6456b981f0aea1cac61581d50c565c4c20e84190a36141a158c169000e0464246811b03ca173c1b581d518560ac4395981e8563001c02a811b03ca0dac0b485cf03aa30ac2898c5b0232121c08f8687017a235c3b78237ad72216a114c1690232046c02a80070d021a2434380bd04520f4415b96b906d60ac42e782ab0c4a0cbc19c9417185608dc7d9875510dd0ac608d8229056e01541b580070d0e1a2408c83d12d72123405e87b9303e148c25883390236015411482b706d6001c343868902320f44b5c848d017a1ee4c0f85230962052c19b816904ce12cc36186232696141c158851b818624d2259c055000e1a2408c83d102d202f46158fb30f710ade1148169000e1a1c15b85cf163605a411482b70b9e046c02a815b02c612c600386870d121a0402a811907a205a4246847115ae1d649c1844b0d8e188ca0085630a2e32cc1f98d3688971724b1543d1890e172c95986c1123e144c46b42b7823601540ad81630232001c34086890d0e18946158513046e1b1c2e5892106ce545a11bc5130b9212bc39c8562845305a408d821b055618941b4800718561a2434386bd2d7205a402a811f017a3ecc42d4169800e0464243848d0236015408f86810d121a1c133837902d25ae456b87530eae607c11b822928023ea436394a9056e13c425784ed0562158c325815b066e085407488d71366146c3b296c712b108a6003811b0d0e1a24340805502d25ae43a9822906ca0abe95d87b68453046408d805504ce08a4a65815f089e3e2a114c0070236046434386890d0201540b496b915ae08dc246847104ea099c11491d71f5e38e480489df1fe908a68b082291bf636dc6d18d610056226a114d697055e08a47568ebb1c9a069c44387f0855f429c85a90172f7a069a114c09500c21f543e8922d247e47c42e98228846f1234344868708e2187c1088c2b0c9615542898421089e10ec67b8c6b196634dc0fe9406846b342c65983011a9505a62bf92bb1242172c3a9875730fa4b2c26097e31912056c9e941198236015400386810d121a1c05e811902d208d42e5857f0ea661f496597e3185624cc3ab929327a508d63a9844a82d3001c3438471017a099c0b496b91ffa3acc855910d07a247520b4c05502fe001c2df811b0d021a2434380bd124205a42f285130ede0d243ca823516623ecc157815f06d22c6c08b4169800e1a2434089210b7e015495987950b4a124c01c81690a4e5b0a0b4c759129615d4895411980aa045408d80070d021a2434382670b7e05fc17695c525765c7c2f2872102320d24a0b411b80aa001c344868708e202f413a8267023608dc2588ddf02d112c62588fcb21a23a2484883d122e912c62588e2f1f4a3fdc07b83d9041202b493182d289630bcc8608e7d210a45241e8c9011e1d0ad6b5c86b11ffa45ec6ef82f3229d08de003868700aa1a0434480bd090e08dcb5c82b502d244b215ad3831bbe0e8a11bc007090e046c02a85bf0d1205fc35e875b0b9633543c885ea82370154003868702fe1a043448267046e4e0c6ef874b0236121c1d185cb0afe023c3b7891f0ef25b0c30e861f28ae5624a6682b487475ae447086688237001c343823700aa377c05e811b2d72453c7fe83a185e645ea08dc055000e1a1c11b874b270605fc2df86810d12172c2bf811b0bca1c641a487e5055e4d5418742af8f2a505c157868e861f1d2c49281450ea20e8208dc5cb000e1d2c02a8c2b2d861874ac4812d0262046a11bc0070d0e0154340868908e202f4133816903ea6064473892130fa4b2c615876d0c3e0eec11b85e711aa00ac44d917705e6452a11bd2fb11ce4b2c2e588e5087644b43fe90e312664c8458d8f8b11fe38b4816416982fe0bb4ae292bb0e4215fcb5c88df011e1ac208dd515029a002c022890a811f123c8fd4055800e1a043448687011e5ae41e880070d0e023cb5c868925661af43c8857f00aa207c9f993288133474c18b8f6a80ab02f400386890d0e023cb5c857f0d02248435e82350132046c15785bf15b61d4c5988b1b043601540c2415da7d202b202ac5bf0b4e20cc249804500aa487208dd1292df60c3a04cd6b92566144c3c886c50b7e599c2e584870b564fcc0bd987d0132)) (q (ReplayFast.packedGroup 6 0x242f185e52b6a1cf4ae281bf0ea618ec31e84c1046a2434297848d035906fe39e81bf0a4e35520dfd5b508e205fc004800704ce07349628229037e5aa40829354837f1cf449a94b5009201140df86cd2b1108a606e873d0a2e041c1148091126a012c20e804d2b121b34315422984523ebc73b9115169e36da114c22b1b1637a41148df6845708ac71c8ff5200217dcbb6422b83fa0fcc7568b4f238d07360989514837f5aa40838935008e0124315411b90b620fc00e831f0236065c0918bf8823728ac5188a1d231a28b2081cfcd0e5208147ce40e78fda216c4128400811f04bc4929769164101560048007298a039c0bf818100aa040c470912d27065b0c04c8719249e49441d18add0692023c23382b501ea15e48fa830f0c92046c78e95c082370efc47f93bb149a45b2081c00901ce01540c0817f000e377c17695c525761c84057978111b6237cad18349011e1d749e484710d6215e401a868d020647ac266891281cf1b9cb8d40558aea16f47bf850f0a2e5314004826702fe571447088e9225a493c92885270bde11c49068ec91b223a5ca35939100aa0fcc7cc8e3913be4022057c71f2b89002600494c5000e099cb5c873b2a3e1a042df80af037e039c58d8ec90586247c2f786cb0a260d240bf817b02fa20d4a8a8b472bc5039eb5c873b2a3e172c0f280e702361d6c66a96c3307a1894a4d82252d6603b4124411b90ee144c68940e7ad7207940e6873b2a3e2e04333955701ce2d0421f822b0582046a115cc0717f62ecc0b48df2839b1cec2af90e282375ae421f80e703ca172c5c0811b0f2218647a69289307a35342bc841302fe0cfca3a411ba4b2046a0dfc009298a5ae439d951f000e2e041338f7f0ffa15d461584890ec2490c6c8861f02622c6c21f85250582046e05e8361257102f686a906f051e406a057c009298a5ae439d951f0d02001c5c08267015e15d43b083bd168102be39d951f015e07342e5930504c2151c17493f30bca1dbc6a682c2815f1cec0bf92bb013207d4c0c875b21c64b2c13b893311fe53ac81640998e76547c9c180af2d8500260038009017a026408d96b90e7606fc0e6d6c30e3208da0dfc007001202f404c811b2d72113434087550c164e0c7d98c2b037e073458d8fd70b9d073610d86250be106fe3aa873b0b9606fc20e9362837f06fc2939355126906fe419932882375ae422687550c164e0c39d85cb06ce0d9458d83b90b7e173c45a8833023602bc98a96c2815f172c2f28719015d046e2e59383116a304401a895d010a5b0c9ee810b29b252d204cc0bd2d721cec00486670eb2252c6aa857d02360d9404c9321182206b6086951481335ae439d87590afa355404c834f1be630a421f8c07176605a63b48118823702f4b5c873b0eb215f46aa80092cce05a404c834f1be6046c61493e519b905a6b3380bd2d721cec3ac857d1aaa002400392bb02d217341a781b50f5a1bdc3788bcd05be430a0b4cf552cce5ae439d87590afa35540b483df05be06d48a6914918521c9c3798c06817b5ae439d80070c0a1d4c5a087572a3e0ef42e5832d066e4b2cc208c2a815f353464440998132341c3788f3922260c5c7d340998dee1bcc04c85408013002400382670cce0de45c096b90b961cec05e843f015e0d3c6018bb11536473c250876902f24b94b338367145a04ec08c8d9726be2fe45ed8c3109f61fd449f80d702fe5aa205ec43f00120794b5c873b000e2e043338379015e0d3c6018bb1153655e48e7876902f24b94b338367145a02f419b811917f2143c2ba85bd2f9659ec2258c8882330de439385b717ad02f639d879b14ba1afc2c9876f123e30ac7a6860d0c165f2c4a5947321d502be5c081e5015e0b043d58a9f176a0eaca8483672cce0ef414940af976651f4603876906f205e40cb92e5145e0d9cb334009800e199c0048c312d722c6c450836506d20ef452e8765087e06d461495090f5613246f94009800e11c43448681091a2e04b5c8b1b15ae0d94b338237123e1dbc31e80bd05be046c00482c5176a01863d58bb08013099c0048f8520ea0c041f9907b0a2e5b0a004c2e105be06b40308fa71f46388c36e83e3005a02540578fab0faa189400481bf1ee901861808119012a018406087d10ba648fc11541199cea39acb61851707e502f624784872d722c6c00386890d022b5c1b282370b42046448f863d08e2099c05e90c320da398c7cd85f9018102f600396b916360d94b338b81090e123c246835304ce0de405e850f129a607c08c811f0e4a0c7440b8821077a2d841928277210102f658d83652cce0da4340868915ae5ae40038b81090e123c24684c306a605a41d282370b421dbc08c80bd04fa0734b6182b10e6e1e448ab42b18e4a0c5c39b87911f7d02f613380bd1f0d08de1de8796839b0de4b3382df170209dc13c83251046206418e88270f8a20ac13d827d2d721d943b796c3098215941ba8587094e07341a78df3185214fc66e41cd858e0b1412492c50b7505a65c0811b058a06d43d58bb4823754c41a740bd96360d94b3396b90b96001c5c0868108e2099c1438119023602f446b876f12665b0c85790890de60b7c1ef8bb282370da408d830105fe3cc470a8f2d0ea6501c79786f30852304c6b6820f1e41046e8418e511e520fcc0d381230fee37cc3eb82c70159) (q (ReplayFast.packedGroup 6 0x3ada1fec0090e0a0ff4226903306020bcc82f8753207d113600486ff0e0a03ac343826703ce12fc9f591db21561d8c44391c30fe24f2a1fec3fd0ae50a3e00486d3000e099c333844d220a409483b87012ace0254888828f0c2e194cc0588d310161e0c65a444d8012099c22681e708021064242c0090d0a001c57388d30432119e1b28457877a1d12226c0090d0a1b4c003826720ba404c380809520c6419c13e8653191a234c4058c890f0620dc30886a288331b4c8ea90b10e02025407b948323c9100613b828321521c0485643ad884a0eb21f0c5f923e21fe443d86310c6a18542128e42875b17dc42243a584ee2b9a171c12305c50e7e10d85cf163109fe469827f04ee3e4c7c681f3077e5f0c58c425f8276097c1cccb9520222e4212fc3a507662eda09dc399174d03ae00480eb000e1a1c12f8c35075a04ea14dc401153d04ee380955d073e572c1f0837921ea585c058813b18062ed454f8c0b032e43cc51880ef172904eeb0b88d30e4a199c1bc95fd0b721dfc45d80d91052100409d829b106a065c84c413b976205e41ba8b91106a28b409d81912a2a02ec27b8bf088032a6c3d08aa0875b002461a80eb0e02001c00e83ad14de2b3454583932aba0e7cae596170f462b3a1d6c00901d61c0412f800702d21ebc3ec83cd2c2e0e7eaae8f1c82d300740048c3527061a140038cdb14e215f4077937b077a29f452d87451fae0af47f08ad481df3e7c66683c281d7002461a825f0e4a1a1434380070cce0de4aae80eb01de05a45408a9f152a1da42d9877f118621ac1cf88352a2a2794086810b1a42010c54c85bd0aea4cdc45b976a873f2a041de8a7714ba125c55041698cce1c9407783790336065c0b489af144e2dbc5d58beb2c9a20d40bc876915f24b945c64169aaba1c9433383790b6205a441a83bd16c2297487a829b176a302c8798b9485371c9433383792bfa1dfc45d8829243e0a6c1ba8bb70f42482a1bac37919350a6e5cb87a12c2d05a62d8819706f2545450e95091416042c0bc8769075602cc3bf88bb01b2487c0c8853d0a86261c514987b146642649a140ef86f22a6c2408bb11806473c2dc81790ed21dfc45d80d910520dd416f8b91106a5454516810b02764f6a075c01d2aba199c075933530f6595437f97d3106a3ecc10e81bb01de2b340b489ee81df068c4f989e913d61ebc26385f481d700741e180eb15160e7c07740eb87860074075829b159e2b343d19616853703ac1e180efac2e0f7cc1540eb96c256541d68393106a348c50940e581de03946a840df81d6037a080ce0d02020a6a161c2c312b50fce2c6856287a30ef45b0805486930afc15e91f884bf0024342800704c2097c611874514ce47641de8335192d097e1e18055037f0e7c47b83ad0726007453940f5931603d479983011e7503d617f9440813338841dc40558e6e1cca004c349037e002400383d12c2e2d84003800900aa06fc1a487d907a2099c1f985bf2c2e0f9430593832b9e1d541b283b904be100452e91690b521dbc48f8099125a3f7c66c80f5091a17d2200c39f15a6293c16688f687e7585c1f2844d07e50f46003800900aa06fc1a483d107ca1d543a6860b2706573c1de83c3066e026422685632a6a1cac3fa8681091a17bc2fa841901e90f461f287550e9a4e0cae785a9077a3c741b383370caa54542b186230d96112c25b810a869306fc02a8009000e0d24196833308ae0f442d4952b0f2e100222bc5930b7a1e5c477840186321a641f9c3cd07c323dc1cf43d1837e06121d1d48f1a69097ebda825e86930bb49f996fb05d21c84ad185bf069260f499a83bf16c21a621a1d4c91e1d0c96a6491f086333ebc79e8317223d0a4e14996f685c33ebc88f830121910ad615882b50602422c7428dc1248a40e215ad0b71d7a41ac9228dfc8563456418091ec837f0b8415a92bb037e05fc02a8009000e099c0ad815f02c60ac406e8b61077a428c7f78ea72286378404a8301169e46fc3a991b485630154004800706d20c9418c801d06860ac41df8a4d2322256a158c009000e1cecc18946101320ac496587590ac6187461543438d9a121218cc31915f90c968b091930b2e3f5a18cc97915fe2c0407684eb29aa4584578965b16050b8615a92bb037e047c02a83530012001c3338319064a0b840d1801d00121ffa170c05506a60024003866706f237cc1a18a21141e291450382e0868700240038567068628441718a08868737cc02a836b03ca0d4c0048379058a0d0c1f08399072628521a1c5af0ace20ec41e8637110a5fc428e943725b6286ca038f9a864b0de418e8df3147a283450f8a4107260b143b483e125e65a9a18ec01d0d2d0c663f381b5061f065c23a42e18e4e622a161c01d12f10b062e8948685630bb415842b5856a01541b39514856b06fc08f805500120d9c15a8e5d021a0ade261885a856b001c0048055037e0ad426181150a2a003c1b393dd26420d940c0817f056e0b042e484f128ca21ba160c107000e036a15bd321020a3044a2184fb0e8d0ad6088851506ce4f74990873f06ca04340858c112f2652d2158cd09052732c41808d48839b14045708106837f04c40c0817f00aa002400381bf2a2a0734115c5cb0453523c1e18d34839b15d4b2b850f249e39242f7872b1f662434821848d2c6106fe2ba813100aa) (ReplayFast.packedGroup 6 0x77c0ee92192641087e07580090d0a1a1c33f800726f64c849ee817f0302078c1b29393043e0cac9ac84f728490086316848900122d343958719186a1a1c3b193830bf219fc00387010da217240e2841126f6224499087f302fe06040f19487301a47c4aa393931ab600840858086891300245a6872b0e3230d49c18687000e172cc3d81c526f61132243d2ab1919106606080ab0bf2069c3fc887b24ee03040d387f910f6000407580ab0bf2002436986310c222d3431a84210d0e19fc003872b0822172c2e486d1017e351a208c009169a1cac61a93830c5a001c0e2937b26421064c2c81e2838b077c0ee828f222e0b92000c0c1001230d407586870ec602ac2fc862d0da6099c00081c5043218c431a86150ec2525c2a495a5083223fc6c7842920790d267c5946b1165071607580ab0c5a0d2410d815f04ce00243438763018200042fc86d3000e0d942088418800317e4447889124be1fcc0d3948723e2095c7218e57000218540e24419a70618b400486870da618c431a861108422d3438c872b2c72235c22684f7021612d438744118b960f14a478c73182632f21a4c0c1001202ac36983490b962c646628c1318ed0d2600480eb01820d24343876301561a143698007083210443a28b19149e119e82b8c131d4d10461b3800903021d5461a86870ec64e0c00383370ac61044b61844d0e3261ec1e144118bf21b4c3958b4d0c22104420e8631117222443f981a723de47c2226d3832d864f7438c942511ad1066003836b02620ef40048685000e1d1458c8a4f0f7246ac2008ea68693030407580090d0e1d8c05585f904ae1fe443d82b58da618c431a86130c2a409c8108701084a408a12bc1a7290e39aa060c009186a03ac3438763270602ac316800704ce07940ff81ed018240840fb85cf1622403471d875502be00d404a836b116a193c0428b3101ba5ca2060c1ff03ca03043aa83b91fae0cd4a478ce8818307943168c8129260b941fe40ab81d6002400380ab0182095c0f2834927060ad464082e507fa3f346e481fb1b610ff601a82250bca52442a842b5856a1d541dc434983ca0e841fe8301224e341468190c3077207f41a48dbc87fb079469f9113216635040fe83b91bea0d2601a80472921095e05580c100121b4c003826704ae0e841a48301215e444c75a917f07fa474c38091e323ce317c13e80f315ce083c6fa43fd8156030412b834906023ad48898267215e03ac00486870da603ec2008c5f238a478cabe86251f662d321a4c2570156030407580090d0a1a1c13391531cfe430c8438601005602548f887f1247e32348a88701069248dc61a983e87430bcc186915284af02ac06080eb00121a1c133876304ae0e841798e7f228a430c8438349012a069c38087f1168645421d0d0d322e23a2c84981a7012a10043f89175247e1c04646917c8693452473f91450802430a172c051008e087c14782e50baa1c5c5a6428f802a002c291857d026d095e07580ab01820a3c0048685000e119c00380ab29ee099c00380ab018203ac147820f00121a1c3b181bf0da643bc75191a71bba100420c860304ad0ad62e594f7291e34b2147d38300121a1400382d7051e077c0ed85e50c520cd419c96c32b121d1415a42d78a9a15641dc428f80a2014c0048007051e2d34b6181d90a465624bf282b59632350a147c047009a002434387630da6001c13386670bca1c640ee8335051e1c04ae58b192ace479475b90b101d2317a147c0090d0e001c1338109051e3b4c07684a4851f11548828e6f21f63d746d840c180121a1433f80070c3e2d340608241097e23a43a982e08483144c30f81e503ba077c5b3805302960a0c3a98c8104810306004861f169a1bfc38286850cfe001c06081e503f6077411281df24ce2d9c029814b02120a0c38c87950ea64c44703834927290a0e96587232fee0f0c3ab834a8183002430f8b4d0a26001c25f80c1225a08d410887570771030600484bf0e0a03ac34387630ea60ad41d0914e815703ac0048687000e099c14780ab0dfe030416b84bf05061d8c3a982b585620bcc7428401228d0ac68b984011d1d0a0e8968f97056a0ac40af821505062b8c56f81a313ed0b5e06080090dfe130c0758687000e07940f381fb05ae40b47cb8ad914c6234c1a4810d0216010c60842d78ec60b5c3a9904485af130c3a9903d05ae38fa060c0090dfe130c07586850d0e030416083fd0ec642fc1798753219d0ff656c923707e3440418090be8583002437f84c30d0e0fac16082e115b2298c48680be8583130c16087532fda0b5e23c83f885831d4c47440c180121bfc075868704ce12fc83e902b223a0b8444387630fe2069c88140ab851e03ac004868704ce02ac8618e6f20ee0c04179911321a61d8c87d860308f2030400486870ec643ec737826720ee02546798cf103ca173c0af836b186a1d5445a8c11084217f2055c28f01d6002434382670582330466190351c8e404c18082f3005603ec04a906520821d8c82c860308f2100405581e50b9e1f540af884306d60fc461a8755116a108460842c1851e03ac00486850d0e1b4c13381e707fa03ec200844d04ee0b5c408880d245a48fc160444da10e0c042c8440181f611e40ae81a687fb079c1338e5b04ee1132147c00904ce0ff41478e6f1c8e079c200844d890a)))) (q (q (ReplayFast.packedGroup 6 0xee416b94bb0aaa058c6b593208357000400480210e023e9437f8fa7000619fc003820f1aee10ac0b48df1183d05a6001862500121bfc07586850157122461140218002099c7c2800301d60024342867f000e3eac01080ab0be2001c004868501d6000400182671f0a3eac01080ab11a60a441b283bf1f4102ae6498c910772058c41c87450cf63e82010c00101d600243438f9d30321d8c7d180ab06ba0082055c3e304ce3e147d586530356002434286d3097e3e9c66a86130bee2c6443a953f0e262d32010d81900023e746498c91000603ac00486850cfe001c0f2836100421c1466a81c52a824262010c1e50e1e09046894003800203ac00486850d0e099c00187050dfe06bc0b48b4915b248dc01082c11f450086003800900061bfc13386d3000203ac0d781690042070c3828ad91692079415e82bf0b9a26d45d8810d2df251ac0558b908387298c46941af8dfe1b4c25f8e391f323ebc29c900882d3002400186ff0e0a000407586850d0e05a47d282c115b248dc7d141698012000c37f80eb00021a14343800704ce06bc0b48e38835f1bfc3828ad9246e1d4c531875707f250c446982c906ee09f47f941699f3240248b080f7012a3234a2988091fea1f5c01680a68007000c0b481f6800700040018fa71f02099c7c98277090a40020b4c00100063e047d382671f2609dc07580070b9e057c80083df29a100867ea8f831c723e647d7900901ee07bc62f40038042076c1b281690c5a173c5888001000e000c1e181bf289a3df2001c021001230d4424862d01d61a14343867f035e000c3878995191210740a841698042076c1b28009186a2124190862d000203ac34286870da6099c0ef85cb035e070c0b480039846000cbe9416980121a142f08021186a21243168c9714ce1ef43d7816883bf002436982671632070a0edc0210c5a001cad2834726fe0f0a0e1cf831c723e647d7861504ee03dc92381c2815703ac004834d0e921d0c5a640218c5a002434280ab004215e40e88c23192d074600486870d0a03ac91b8001000e0efc0df87b706563f92055c0eb01820004003826701561d542be821911fe3e247ea8f9d074a3de2060c1e503ee173c0af836a81570024342800708ae00040038267077e02ac7c18f991f860dbc7f740ab800e0efc000800904ce121412f8f7d04fe3e82010c009186a18b43ac400181d6002400380ab0c5a000401080c1047e07442e7821b03b60dac0b182c314ce0f14526897a83b70304a8a83670041076616180d701d90746010800703a2077c0ec836703b507660ef802101d607440b1815b047e030400080ab0012013402980ed04ae0cec0ec97f70e462d3212bc0090da6001c0ee94df14d618441e2895f0586534c0ff8daa83bf00841b481d1847e008400080ab01d60024369800703be07440f285f906ca078c30894d30c6222443f9948708310746342867f00a6014499081d1169a207c2cd867c83bf0004055862d01d6002461a81df1aaa4c820efc009004220e411f80c1000202ac369800704ce52ec0ef861129a6366c12b8db50602369212bc00703fe5e2211fc0c1004203ac01a815f18de0084075815f006a030405580090da6099c12b81ff056a0c0422683f10c2a304c7408e510ca608fc93e842126ca38121f8d037201e0fc471e444d8156095c0ff80010c5a03ac00486870e02113471e9033080230d46aa957d2061113600080ab04ae07fc3168267090e39442479562856b02ac12b81ff01d6000431680090d0a1a1c3698267056a1c0422684871cbe3af4247c2770909121e05580090da6304a226c0ab04ae07fc000862d01d600243438e4b20be100461a8d552afa416a15ac2b5202a392c83483f1812a121c78742b583fe17e415a81a7290e3aac72f9237084208fa15ac6152a01095e00080ab0bf2099c15a83f1060241ec73a911b04ae40a21f8c5f920324314731906d04af07b444387f1290d030606082b504ae07940108001015618b407580090d0a1a1c33f82e10e1e13fc91b83f1065624843a28795123e29ac41c8a4a8657002434380bf186a355215ac001015618b407580090d0a1a1c61182e1016230d46aa87592afa15e416483f084af03040108001015617e431680eb00121a1434386d3000e0cac27f82e1246e095c3fc887b089a30d46aa836906ca18c415a93210c22078a226cb190e8a29ac41c82b4865702ac316870f0011030607580c1015607fc01080010c5a002461a8d550eb2058c2bc93210656041c0858f8b09861c04437820f1c021212195c009186a0004055862d1aaa03ac010875902c64c849ee80070656043427b80da8833357c208c3011aa50cae0048c35000202ac3168d5501d600843ac8163264215e4343957d018207fc34286d3000e04147c5870f0a520d941078c23077e2d841f080331d3d06c610783b8818302ac0ff80dd000217e400486d304ce00aca4392610fee1f5c053809507be06c2010c001015618b43ad40038e561132000c0010182002407586870ec602ac2fc800304ae1fe443d862d001219fc36980070c6218443098489082233d42e486d08007000406080eb00121a1c3b180ab0bf21b4c1338419004218443128631111e224491f87f3290e47c472b80031d51008620c80010182002461a80ab0c5a03ac0038b4d0e561224010870f043e) (ReplayFast.packedGroup 6 0x38e07e930b01c60f72103c767070e5b820fdc1ed1b25078e68b808c80b3016433741018086091a072d2072212509a02ec05d3065037e06f81c101ca078c6b240df81be04020c5d359031507d65cb801d14fd07ce6768cea83df1534b5641e3af2e0aea0efc1072a29077630c8cde83b71cfc46c40ab895a197a000c00107ce23e2000c353015623e4000826d03b623e40008fbd1f820d4cc0c81dd03be3efc0f18fbb03e607d43e1881501ee07ba0fac64d1f8217ec130867704ba11c423d8fb7259e179a0f7c2db05b207940f782891eee5ce476241f386a60f64c0c41e3999621ec40a83d904122bba0efc1df06a61d6a0efc1dd06a623e4c0c81db00023ef47e0912d07b61dd460387030bce11ec33c889d10f21eca0eec35311f260640ed80011f7a1bb47e141db91f20d4c18682f303b60004ac885ff015600ac0ee86d303be4224c0c81fb0dde1b6c3759487229a455c1d087f718e21f5c94f8ee483bf23e4000822104d907761a980ab11f2076c000959105e60c3486380f70bfe07ec01583d924c1076e179830d06a6076c86340ab91aa02aa0edc25511a903ee6958d2d0ac503ae6508cfd05e6343a04bd0f51325022667d8d0d05e6327a014d2a927825e42004c5cb242a4cd2003c6cf1fb1000e07d80090cfe0004075871b0d0a02243a28773169a23bc2ba938300061a1c00382670b7a5bec6d981bf002a00640a493192cf63dcc06d8c7d199e321c6398ca11a5a33a404b80e300520d0a07dc0011bbe03ae001800101d603ec1b4878e81f703ac0048b3f000e002434280890e8a06fc07581e50006000434386d304ce0d9495d96e50736086c319803103be07140ee80fb040e1a6446980b104f61c7207dc0fb03b5077600486d30006022400386850e8a06fc00080eb06ca5b940e282672576077c343821b073618cc49892490bca30d4176867f0da21a64bc988d3065609dc82840fb81f6317c0ee41df9e56428418b8f8c83bb46a42008fea83b73a8c1f08e2a838b071487741d18e421dca0e2ce691f42304c80f41ab9c52243209dc1f32fc103ae0048089000600043428687000e1d140758c350eb635543ac832f0af2100c09d8b19017e06fc8d3905103e643aa09dc0070012000404486850e8a000c075875b065e1b4c0df80f39fde119c8da40eb85d21c7c05ec75b2a061d62044c0070002022419683bc812b0d545d1408980120004001808881172bc4581931315f9014e9eb96210c66484a00bc4210115000e00080070006025458f826700121bfc00386870d0a000400180eb169a025405e87050da6005c0df90f7235e46f475388ed2145005e0f2801700a603cc1b5405383ca1c6c07981dd0c8a4584b80815f0bb2014c18c40f3865e06fcb8040178516005c19797b4817b1c6c28986ff0e0a234c25f8ad90eae191c19380bd06ce3f5c07991f717fe02fc39381ab057a04ec87541ab972a302c0dc83b320a103ce38d9548817b1d5c38d836b065e02f471491f6817b24345ff80bf0e4e02f48759021052e43fa05ec2bd21322b1c6014095800200240758b4d0e361c7c0018687000e099c9418f7f21c62cd404a80f311a612fc05f816922ce433c13c908e812b002434380eb169a3dfc000871f25062cd438d90e300061bfc0038267077e0cf404a88d3097e02fc05e816986ba0d8484c40bda07a02f40f38fc8812b00240008003000e0efc19e868701d62d347bf871f25062cd438d90e3167e1bfc38286d304ce3d5c46d86b126423e2c8b0809504660ac2079c001001203ac5a6871b000e000c0df8fef22da0c348df40eb8c720022029c3cd0a21000e00486ff00021a1433f89210f2a164c39097b880030024342867f0006000449080530dfe187c48f879480a7000400480f30d0a014c66a40ab9c4a0bdc71b40538002002400180eb0d0a1894055402181025452000c267000e00240008003004203cc0b480eb00a606ac37f8625169a144c3ad82e50012000c02981ab0c4a1bfc38080070cfe1b44079868503c611a43b083c32b61014e00380090002000c01080f301d61a1433f81e500a61ca40e2804707f907166c282091af5014e0f28d13163a53ac289805300a22d9c141828f313106ae00480f304ce06ac0fa8c350006000407581c51f3106ae0798003000203ac00481ab1f7e3f4417b9007186a40240e2cb19097e54fc3b0870f0a46087a0d5c0210002001c13e88d31c72008400486d30a7105a62e585c9191e488c656827d11a632ca079c0030002001c07981690b9653dca478ca081e70084001800101d6002436982670a260a1c7ca8c5318da2d3407986250c3e32ac6338c5e812b02547cc41698042000c00080eb00121a1c369800704ce06ac3b187550ea606c41dc81e506d20d940b481d10c4a5c4c0e285d683a32d340f18fb32641071604a88d3183e09f47ff81c39fe610a46c340959c72362c804809501e6520a0b4c00300121a1433f81690be106ae00180090d0a001c0d58745066a0ef20d7c9b3135a0fb44d741ab8006000407580090d0a1a1c00381ab0772058c2bc8575107248dc0df8fef017e3f920d5c009186a000c108921b0eb215e40e8402180023ebc0008e2304ce3e1404a80eb00121a1c01086ff0e023e9c7d281ab30321d8c7d185f7084a11e42fe41ab8006008431280011926324407580070356)) (q (ReplayFast.packedGroup 6 0xc0e8018f1b06063ef2244c6e1236d121e0dd8a80843b087454c44858bc21f044ee8a5288ff25fc00e847ba9822942238d449228511bea10870c81d7172c65c83c101d5028e00182e905ce177c2f48019014608ec13640978f6a0f0404b43e38b7a2a442bb88b72cf10006a4c969d07c61a4c00082f30bcd0f8eb4e83e288d343944f74467945a00744f744638c124a2a22bcbb1180646745fc416b82d6051c498444d8b7e290a20cc36106ba100650e8a2b108e28b21fec91d03090fe67ce93a91e690fc6914826c87d3051cbd043e38a121a4c33543e187821ed489143dd8b7e1262195c32d07810c7e2ba850f121a5c9c09a812d121631ec768810b126a2474221822d019a5aa428042c98b7a57c2156c2ad1e8a0c447dc42ad85f60be478b41f39be60d3c18f81a31539075e04d824482a7054cb5c824505460a9cb9d41538ea61c24153824482930084bee838d01d329741529334810b167c68d40218ea61d343aa80e900420da40af8129025e48040ad890b010a05249db839f05862c643c2824518b64e0c2b14149ad722c6c124973b01820ab407640858042057c097812912160da490080e90ea6021458d82491e9e0302042c27727b20912010c32b01d2075c01a80850ea609d401082a525821c24b5c87831c32030416485248043377c07481d7006a02147ca874d0eaa05241b2936b02a6172cb9d8ed10ac61b14010939882a7075c01a80e9010a377c0a483651f2a1d4c3a687552a2a5ae49b5805702fe0604392811f294e4afc73c9217183e0f749ee8bff07c21ab4153939902165904bfb856309861c04058846f017e219486d81f318ea32fc0a98c7e87c34e7415c43dd8e561cb449b95132d15052601a874d06d60d440a497bf28d604dc3538b6b2d7102161078b6d008e0dac042832b054209fc231432b84ee09120ebc3e703ad0b0e14f810701da036606c801d0655075e07487530e9a000c0eb824505420a74384962483af03a43a9821b0ea60dac2e7839f2c0a2c6a08bc11f2a2a242c086812d056d03a6074811702be241208bc74d07ce000c122822d01d208bc3a9811f022e1cac3968135025a24d42f7890b168e011402481d706d618ac152956c822f000c1228117253a032c38487ed10b620944f58df309a627ba08bc2b7021503a6074924b07ce000c122822d0ea61d54a8a813102be04a40979161022e0b0c2f084c309d6139c3889893161503a692583e7000609143a9874d05420a7c14e879b2a2a057c90080e90f6a556c16143db915a0d421ecc28d15290ece2be8369248509a61348c0f04b50ebe0028c6885fb0ebc7f682fd1f690ebe18982f92281099e1338d7d1b120bf46bc426784ce36fc1898db884cf0be41808dd483f3099c2d541eb83d607e2037c06f124905165d8819b150101be0a2806f09050e861d0951487535f4c38443a596a617ba1d0c99b134a26e41c0876906c60dcc4da85b3074a5b8c4bc83570742008c1d488171bde047c1b1873b08fd0ea64148965074e0dd21d2c99b134a26e41b989b50b6609241d0d31f12c90d8e06c951506c64a1c4d9436386c6266c8fc89bb12ca26e45f289a486c747e44dc9515028e0d9c94c89b5023e4c4c4d242ab993a106c00f4287ad960a1a154c1832ad224d2072d201106a051c1b3873f0d924864425834b06c63bb415582a92a9e03921cdcf4101a213644c040d196120344583437f8a9a152cac041fb870a0b920f5c1fb20a607ac6ee41fb840a07ea0fcc1f91fd10dde0cc81a514ad07e67be81f91afd0dce09089b880b3023402c81c086df329ca8c41f583ea56f45c843558aea55241a1c759209e1d6a19ec4d109ce5a8219dc7a129c1036606c89ba865703644ba432795ae0d9c05e42f781b22612178c9bb180a066c55042e587160dfa16cc2f11e7d0b2616491e90dc6441a164c6d7223a44646719114857f0e1c15f42c185822f7c1c08ba885830e1c1bd8bba857f0dec511427b84f6198432a8270857b1c9c78642b1833a253c158876705760e1c15f42b1833a16cc4b08373119622f409088028323168c768891c82431c9439383e881b311141bc82bb0b8a0af4090876b05820ebc0bc83a9134216cc0cb8951056222ec46180d9243e22149a1878b0a8614d429d86950322517443880b3093e130c22e84bd13390b0615e896102420de415d9295261e0ea44658583117a253c4b982b186f20ac4a0c412192c60af44cc83b513560b0415e8999088a0de415d9379119622f4b3787250e4e0482160c4450346269215ec445057a269416081a312a50b0615e844506f20aec4d58767057d0af615e84450ed60de415d82c112ca065c15f895485831dac2228379057600740d1894f057f0d9c41a92f125450af64dc801d12e50aee15d87a92e290aee3c191f8856b198438442b1a74a3a1a14bc11f26250a46492857d134501c6038892480cb458c44a8064851f3b44042428b83064ee401a891c850f16fc11f4283a98a2b5a104c70504b5043ec3d85a50d6a1c1c25c810f041109fe27f8ad880131dc4004425584aa100213ec7a123bd09eea2a827084f31314c1041538502054a13bc3e70005099e390989e819b033459542618e0631c2122c24504d909765af800284af0ccc9e1424180ea01a411fc91d031108ce38d85ee843f057c65d42098f26325207ec3211de1) (q (ReplayFast.packedGroup 6 0x53ac3d38165005e18fc32281bd1632102405f92f700f63f920c5d6c116c20ef400080bd0aa61cec16b80a102d707ac58c40d5aaba4cd2050d6c107821ed43db86c90d3102760af897a80f707f40f38d9280030da4000886100020da40b383e700f6000c03e836900021c5c38d937b2e3651d41a08249087e1bb417a407b80060004429807b123a0ecc1b4857d013a557c00f826d046208b42f789330e5a486493c409d80020da42be816a8003047c1b4857d030204a409781310522000424193252f824bec9bd97570812517c397825d0e3228044e581cd0a121a4c04e80ed049206bc8e1400186d20a44098812902fe06042be807d010600049bd8e9b0eba5b4c32185852daa517c397825d0e320914500949901421a4c2d580d50bd9000639c873f05d615642a9808300fa0da400085ab014211b4141824480031ce40c5864728ce1d2c49986570001062e39d95c70eb504ee3da897b01b103de09d80f682cb00bcb5c413b805e53fc3da40f7805e03641f396b9000605940c5826d253a076409d88d3016a382c07b8ed68277000c13686d30542071412c9235027612fc7f441d98cc225ec32287030c8e44247a4819b04761ae4a7f833d05ce146489c418b805e0a6a0b2c02f02330074060d88530c62b3a017d73b01fa1ad48dd802f0e764edc2e58a5d0b421abc1f387450ede2264a4b857d023233349bd83b92aba057c06081d8823305949a88aca805f03f452e91bb07ce164c39d87452f964edc017955c81fb03f41a78119075630a40c58bb3180e0fd4b60942b2cce0b7c3939141074e2a721fac0fd0a490dd64c4894a85eb50f41a7411981fa29742d4811903160d3c54e945705e9046652e876f0e5e04640c5c18b087e008a08cc0fd0bb65cec52e876f06ea168439d85cb17662a740f9857d2432525c1b4942b0232599a1bac6070ef1046658d82df074e545c817913b03da3ed207ed1bb01fa1ec43d5852314ba169439d811906ea30c41ee927109620eaca858cc70afa13ecb9b8758875729742c9873b2f962d046aa4375ae761cec52e85a10ede03f43d587b10232137c5da85a90b2619742e5955d2f722a7ca858cc716b655242be90e32eea04a40af815b2cce51dc485856305be0e9c36584af2271046608c8c3101fa1ec43d58a5d2e760fd408f83750d8a008456d96cf168a30a49158bde86eb04641fa8763023e03f461887250f621eac5da8a5d0eca2e042338c290ace4f544318829198e542454f8b5b07560dd4b334467a88a54221fad55d14b9046607e87b10f562ed42918a5d0ede169439d973b0b960f7430786bd123e24b43978b810c465b3c1fa958917be04e4b0a40fd8e7614ac07e81190eb215f423341198a4614ac08c8a5d0b4a0f74298876f0b5216842c9873b2e76172c3aa860f0d7a24b43978b812d3e0fd409c853a88cf148c295811914ba49c4261853101fa5cec34a873b1aaa252c3ac85652a2a582421f84670942300c0da8bf917b6103c1b281230e4e128c2b88b1a823314ac07e8a5d0eca1cec29c85371aaa046229cc0fd0a464864a159667087e2ec46018a9b0a3258ec1d3913c8a6f297429b87632ab914de29887550a5603f452e876f0b5216842c9873b2e76172c29b97cb100e2b6c496862317025a7c09c85390a7710fc2508bb11536365c5ed453997025c4c2288505020a020421f91cf094255e454d80bb1dad14de2958a5d0eca0462298c52b01fa148c52e876f0b4a1d9439d973b1742525c3ad872f0c1e0f7408c40fd8a4629743b785a50eca164cb9d873b0ef2182430397cb07ba03f4871811881fb29742d285232e761dbc3bc860907ba19744998b1b0b261cecbe58607131218643b281191d26599c07e942b0a121a4c21f858917620e9c54d40fdacce164caae97b902be04a4097843f12162ec428c80fd1701046621f846718062fe4b1d81188a57008c0c5826780c2300a0c5c37b17a261c202dd5c52d864c844a5818b0582016c133452394ba16a42c9851b00060622030c38100c114765d98381180d146e1f381fb004514563959726891343c424486eb0db646ca244c489236107360e6810c8a23542c00e84d68a0f2f640918a2489d712f400e821d0e4e135e66d8acc897b542c39384bd043911a623496d489ab0f0c0df897a89a31724c484419883220b225aca5b003a2c0a234d52b266d100652c801d16010c6e0839763021507e617681f8837706ec23a84b5080106ee00e81bb104a0874233965b13e5046e1f3800303e6046c261831b08d1133648684c98fda207225fd05303ce43ba04cc651013112f6a3c8bf88973007425ac19708ad12b680f813b20a511a6234801d07b2137c22b8a2c88d3209423444819be612b400e8536861719c4185918088230f64240801d034627a207fc4b501f203fc2088d4e896f1e2cbd495fd176912d607c80ff1abd12ce6f9834f034612b2258c0392ab912b65d98c07233a2fea253c4d509ae0d3a252c3bb0d3d127e00e85672fe24c4c0d286371b8e21fc46094e7286e58f42698003150e258cb048a848933007424c81a5159d126600e849711e2069453c4497834a2b32247c00304d900a641a8029068111166e494931af5089e113823a83b70d9c0ed430397664a5460441af88625c7422281af271200744b342ff8606123c8aa82ff1ee1123e18b83011e8d) (ReplayFast.packedGroup 6 0x43da07fc1190002019407f96fb06d61ed423840ff8b7a3ecc08c80ff0aea0194287873f0ec2054c0018021048a06fc1dc814b091203ca0a9cfb302321cb403284690b7a15d4001961708fe06fc1369337045a08bc0bd85ef03aa55b48b088b71159046639680ff0b7a15d47d9800100ca143c1e083c317061cfc3b0833706ca00847ef848522c23b4422388b881ff02ac00080650006350c6a28cf701fb1bac0f940ab9f66019400180ab0e5a27e411480030e1202ac7d9872d13f2143c2de81528157000c38487110b7a15d47d9850f0eb25c9c2ac817f01550196001850f2d723ecc2ba85bd00ca1d64b93855902fe1c4438480aba42a30843b983ff25c60fc4055406580065ae47d9872d13f216f4287870900ca15640a5826c80cb1cb400196b91f6627e407f83bf11a6097c0b487090aea143c07e859d02fa05ec2b18b550232494c083806481fb16f400096b900064cdc29380fd2b1205ac2cc95152c5e02c207ec55701f905ae2ba958908b634bc23e8d2882d3000cb5c8fb30e5a27e42de850f0ab61c240a9c48f0297627caf8413b974e0e6208cc5bd0aea000c28788b71da2247490a87730592091207fc0032d723ecc39689f90b7a15d4000850f2f861cfc58c876102320ee407f8337029606fc0f597cd208e22e208ccb19291e0f0c6968ca103fe33a207fc5750e7e16f47d996b900061cb44fc850f0ac603fc07e870881ff36841e1987681fb188c40340f7848a0a8438640f18e361d4c16c40ef870a0e2c5fe40e9856a09c2072c18319ae0622051c2ff20063dc4196830a81431494240409d8bbe179432540798a1e15d41aa9799121901d62ba8ef480ab01b403c891d00aa0e74c1e85850e5e16f4b4f4055af26167c9ab402982d22c62000c02900ea5e040a3836724320154000857d24020f8ca22844902d901d602a96fb005101961e0813a80530f9c02a806500520d9c3a98075013a1b4c1de80550ea60d9c000857d16c203cc0db87ea813b000c01093f9024d01d603283e7000601d402a80290ea602741368709054a03da04ec07500520d9c1a9809d077a00bc08c8379153607d45d890f305e1027603a802906ce0ef401780d9013306940cd833b1541025e2e1960d08be162a032c02907ce000c136806506ce0154aae80972d72049a04bc74d06ce03a411b40898ca2061499b858f28ee112cbb240758afa019402a80290ea61d341b3800107ce000caae808907821ed404b8099013a01d4034807f024e2524548933f2d722c6405f86d3095a3a7c7f28c13234d02763da816b024d025e032802906ce01543a683e70006557404487b50782025c08381532c2d025e03a806904da2474116891081131e5c3ca8085877a0a94122406580aa00a43a98367000215f40a7802102be04c41f383bd16c2000c04297e5005e07ac8da87eb1bc246e4032882c810b0f9c001836716c20ef402a8753000215f4042919303d62c643dc91b501e61ba48dc4085874634b465081c918c100a6044873b292e01543038b4100520f8c10983bd0e5e3b9c2f2954301090226014857d0d560f8c109809701d61ed41e08181124a022402a83e70006571c1f84029813a15f40148b530002028404b873f1f3e051c077834d03a6245c12282430005028604e857d025e028459080d901da09dc0eb40a1813a00a400083e70146156405092832ef1028e02a81312b8e000c0ac817f030204bc36980010bd6167c83c92190cca1c243da83c101ee03ca050c8e119162c6204ec57d00524dfc59e873b25061aa437f8ee7000202747a4823b048902762be937f00aa181c5a9891f1dce15840b7402980520154000857d264a4804a4b809d0c0e4c942c288f52d7203acb98811f026207a421882f7080212d42f0849f24690276014808580aa4c94a4b8607013a0214122409d847a000a042c57d264a525c02a86071682172c0b3816f18f2023cbb083e7045901c66588d0905e63462014c3e70006015403880852e3600a41248c31087e331cb1d866d287902161f3800300e201540c0817f02620214b5c95c711c217ac04296b9026200d4001800104da583c23580e5008e036421896ab093248d2042c03502b2015400085cb0e76525c303858520f101c62df8071253211340c28045006e2472038c0550b7e0214000857d02b200d4098809d23ea183cb4e8a0100e1027683c946715ed0156b6080010afa0f9c001809d00aa0ba4c0982ed12620b9c2ef85e50bd21ce400a800f064e028cb8780f12d720282078cdd30ca2091423784f725e9028e000857d0b96028c2b189070c9501561f38003013a0f94b60857d00aa1cec53380fd07a2557412282a50f29015604e96c10f6a0f0402a409dad8200042be86c9013a4c148968b1907c20d741ab81f4813b5b04000818b01e202f439d809c81e31b24b6080010afa06bc07894eb01fe299c1de80fc81ff1b24b6080010f6a0f0458c88d320aa06e45d381f481e306bc3a7818b02be04bc0c086c907ce000caa496c10afa03c404ec7b50782027406c40f194ce4b2c12480f101fe0dd432092b30f2903feb9b949881e303fc0e080f10a52375a0d7c74f0316056c0bf81810d920f9c00196c1000215f4149823527a6028453392cb0012118c2f786412d3a142434993ea8317057c09781290d920f9caa496c10002242c1de8b610316))))) (q (q (q (ReplayFast.packedGroup 6 0x480c05780010aea426cbe58761123e0cdc91d80a6815f320c2de850f0002480cbe583c305aa1e5448f85a90cc6262431e9273014f52940ef409f805a210491780a6811b39dc7088ea7050a063c1e68a6c811300ac192407187ce000c8028e391fea11f42084031813e089a017d25703f249cc2d5876f261900a603883e700060004014802f023e00c49ee86cf056e1c32018c02f030205fc014807124ae143c2ba812d006202bc6d995c50eba1c84b8f83a30b5500c62ba850f07ce00a40178009000201c40188a67225a08d4055874f2d7a191c297848507724582018c02f030205fc014807124ae1cac01888990ea6627c47085ea80631cac39683e700060222017c02900e20f9c001802f0a1e16f4b9385150e5a00c4b8d875301130ea40554031aa564c341159272805f00a403883e7000600bc384808d0c7e052c3a983e5065606fc34c402f80e200a400083e7000600bc0918711098606ea017c0710d9e006401483c3037e1a646d996168053000403892570da60f9c00180290b9600bc04687910d9e003400c8091013e4b8c9ee81230e2202240f281392f86486c1b2939304a236cc9b8947506824dd42df80dd0062144420883df0ce60b6c930880f0f7605b209cc07100520ef4017408980021b3c92b85cb005e1e4404f92e327ba0064009929d297602241b588ff07f20b9c0aa81f71e4a0a0457340898d9e004ca5d800124ae172c0178791013e4b8c9ee800d0e7604e40fb85cf066e52440444139896a17843d787bc8247000404686cf253a191c3228a5f294a03de0849514811b0f9c001808b94c61c22032c63f0ea65b54c2f40298002545400083e702de00a45ff812300e206fc1e192570006411c38a80bf00ca100c202800d162901966938f611a5205fc0c093dd24e500a61f38071037e0f0c000816f24ae000c287857500ca191c31c8645163200a460f805f01161c540468d7f1b5631846e283b900f50236112945322be2bd2045c0d9011a1352038c3e7045a022c03895492e4e24342ba8935036602ac322863f01ee48da093c0c70086315c63240f781ee031ca8a40f7ac825452038c0710c8a18b404580f72436581400083e70006049c38684c30f7206ec0d684fd2a29049e0388001253a1c0c3474071811603dc90d9605000201c41a983e700060de4384871102a60a9415084c30aca15e40f787b905ba173c0f181bb016205bc5ff85b5024613ac96840f7800201c436983e700060dacb5e870927f20a94150821b00ae1ed4079816f17fe04ec45187e30c6e222c288408b80e20f9c36980030042022c38493f90e220a9494e82a101ee000409c96fb07ce049c3da816f17fe04ec0e2812306460f7c70b8ec11e4e00ac40041398eaa1d3400084c305420a94010872506a60f9c1168003213604f41ed835102721ee42e78057006e11340dd816f17fe02c4091856b02ae1f1c4368d20827b1d5484d874d09860a84010952b06621ee404485ce81ef0f9c001808b27f202aa045c75300e30f9c117800302fa062c03881af0c5a191c322863f0e961d440008b4102d25b542c2808b163200a40d880f7098604f40d641b195ea0d1c3da408b829611c4474811f06924e4416183cd068e022c0da41af80e20f9c001870927f21c4415086b3098607dc10c8b19131a20b2038c75b03160f9c11780030c5a191c322863f00022d0456b875d0ffa01c4ac280f703a6130c3dc813d035a052c7c59390835b05bc60f8bff239202c209ec3e703c60b0a038c3e700e223fc0b78c1f16322ffc09d805f024604f44e480b103c60b0c591418b87ce08bc00182a5053a1c2438686470c7e298c0b4818b0002130c3dc81af035a236a0d7c001005213ac7e9418b87ce08bc00182a50e1218fc0b486390bde000438684c314c61914323862d053a0a8c392871b0f7206bc014818a835f23a40d6c4192bfe3f520c5c16f183e2c645ff805f10ca2c8c0589641011905f61f3822f0006156c2e5855902fa0a9414e83c10e120d3431c863f046620120bec5590ab61524402876116a6181c119834b01d505be84c8a490f461ea4522416d9c4e608c70941699efe15d41d2411996a202b6a898ad7285217ba038d12d25763d5a012d26d2e350026004802501ba0462004c009023e00040388753015a112426640ad80e200243a9811f000202b426640718e7e15e4000875d00e25452056c009088200040d6407181ba009439f816900121904322811f0002377c3a9858511c201c40b684c90a2212140f98527000602b4ab08c5d0cda0804802416d88760432056c273082101c60018449089e125475c8410804b05a400485790842000400192bb06d623fc896807111c2460c7ea8e8f0e965cc482280251b9611248b99561301e48bc056416b826e397401c934a82d31924004415380020d0a004c009023e00042644009830205fc2bc80010006143c0558fb307f6172c39d927b0012252c2f780210a4e48ec20a934b008a06c449a862b30365f4c08c808100061444242841103e619b4606900503fe47820a5d71b2daa3d5a08cc0012a2903febe9892d1b7502ae05583c10aea03fa055c575015603fe39f80ff0eb102ae03280030f6a46e48da80ab0dd643da055c00100ca02ac1a78df314f6068c18140ff815615d400080650006046407f909b01fb1ed48dc91b501fa) (ReplayFast.packedGroup 6 0x6220dac0011b9906ce00090e08363000480e41af8002437a0d6c0011ba1063e0008ece831700047334187800236a20c2c0011c11060e0008ed48303000474e417f8002466a0bec16d06ba0d84409416d92fe52ac23d4169890e54345d841438286007a0aec0010719055e00093b882ab000414341538002054c6928f5882a7054c78982fb1f69054e18893fc80a310742b180510c55052e0009450827b3ab412690a682731dbc3a040278002009a091c001289e43840f38fdc8237000494341178d6e1c32081c02b267103fe000862514c209c207ec001140903d6303823281cf000490b818281b31c04b6c850281a32ec4b248baa815f00041568fda815708e45ea8df917cd02560008023121e0252053c39b01a225f42738b0c814730a45fc40a18002243c1e5409facd22a4a04ac38b2a1502361b7836280f3000447d40758002061a038c95919a2300a02ac001121d00be000825a805300040c1401d806a01d200cd479153100260fe8e2d1ef1001e0818444800710a4858400187ce123c014800702ca00bc00c801d000e00a41f3805500e201e4046809500121c9c00181bf079a33dc17088db0666069406c81a300020c7c4f6400387ce000c87b8ea723723fbc0d282cd0cda0574ba8409595a6068c8df8727147d02360038079005e01c400c801d0052002439381a300020eac4f64079805e01c400c800700521c94004c001001229740d18df30b6600741f3800306f2278c4fa92a5072e367c46190f7237214d444286ef0b81002600085b3003a0f9c1bc87650ef6230c44281a31be64b6c4f380092ab901c602a802f00320074003802907ce0d3c5458071000227bc8ce8ac500f245a456d8a6f058a0e4c87b4079803a00044f7835f01562b3c3a9839722d901c600c801d151600a41a78055000e01c41cb8acf00020eac41289ee80e343dc7f791bf059a0c342f0836522d9015600c801d000e015453c8a8b07220b7c8a1942b2df601c202ac3e7000e006401780011b3a00a4001805529ae01c4b7d80fd0ea611c2038c2af0d3101566ce801d14ba164c2d48185023e4c4c02a87250756087202ac5b3254a230440d81a3114a2782017c019003a2b340d1800113e50096049808880431cfc24d401980020064010811f09910086014800102360066003802907ce006405585bd0aea5ecc28b800107ce000c01295150042037488c90f71cee3ebc77085ff037e024c1178089013e00bc0f2916122060ae42249268804b16f4287802524ae08a43319255037e235c3c49616804b16f42ba97b300020f9c117829f15ae0154b9385150ea656ac0124055826a04b463d9514804316f42ba97b300020f9ca8a8021045e00bc15c861903ba505c39585c915ae0c7a017c5bd0aea5ecc30f85ef1efe14541088009013900861f380030fa606fc8de91b91df61b6c1448b72803316f40008019000e00a41f3800314ba1cecb9d83ab0b4a16a43b797cb253a3a5407f892d030a0024293808d2cda0f7403885010056418488688011e01006600c800700522e440008a2d08ae16f439f85752f96008435e8b41213655e48e790f680430f9c5d88029069e001c001822106f2301454d81792bda2cec87b91b910561b6c46584b68033006401080011459008600c802108ad006600c8021029e0c3a010c5bd0a1e053c1908007005215d401085cb0756297439d973b0e5a1cac2d4818515b61b3c496801327be5a7a010c359029e0c84003802907ce000c05583030f6a43dc8dc916d0db60dac8de8215253a464408383a08033001c00c8001143a28c451585b313ca2f9498f8a330e4a0eaa00cc0010b5e145c50e8a310e4e4c7c23a4007871e00840008007003200bc03c80951456015450e4095804200040178019097211d203cc1b5171e2e145ca8a170ace0b8a017c0210002001c00c801d005e02540d189e0805f08841c7802100020064017831d06f229145108a3d274a0b7cc2488ba805f00741c78001003200bc243805584420de416f8371105222ec9d28510805f0e3c0108019034600a400084b304420de450f8a4105be16cc1b88831105620a4a8a8885107622ec96d835b27ee28d44fe96750eed006601480210002001c21f81b50a4a1eac28840078002008401480792d720eec00c93dd000d00661f3802900f20004010800300320cb401782ff01ea1bb4050402f87ce01e4014836516360cdc19a96b90776172c39f80010042000ca2f87550ea608ec92a85cf049e529429280550dae1bcc371401987ce00a403c8001000600641a094750dda149200cc3e7005201e4b5c83bb0b960004010800305da00c401785930b7e4cd461886cf003236cc292851109d619b4051407980f200040108029023501e61f38009023e0004010802901cd00860538079054a38642e5829d05460f9c11785bd005200042ba873b266a5f2c2d285a90ede247c26080af087e06142ba83e7045a143c01480030042149c49a953f1d2e0f740228b1b1862133c08384ef169102be2ba800107ce08b42de850f030a008409a89351d2e011408b407987ce029c11785bd015615d4bd98ad700525ae414e82a5054608b4287968b00f21ff47bf85ef0c3a02bc6ef88f3067d02be0148c33026a23d203cc75306560d9419b823500f1029e1f380af0156143c2de8c8305aa3c7433183bd1fb2)) (q (ReplayFast.packedGroup 6 0x18e4a298b4d01d60d9cb60814701ea03c41a68129025e3264bbc40eb8c8a003c0758753121a4c8c01440eb8c8a3dfc99180f10449023e33f8c35001e03ec38786450c722d34289815d045a023c1b5825d0ea203d407880eb0691023e28986390afa0a1c87180f501e203ac04740fb8d0a19fc61a800f0dfe544c05e8fb311de02ac143836a815712440518210801f003c0558369005e1c040ae82a70d1d02b648e811c8157003c323821905420572007c6470e12003c0558ec9298a191c2be8b2526f647d439c94450d065212055c00f0c8e1c249ad94c501563ecc056865b02b902ae3238709001e2cfca6280512d8623bc8fa87390a9e54443da83c1003607e40b4400f8c8e1c241b280ab001e1d542a59429010e2d3407d8593103e046695d802881f7191c38480510e1e0d94055800f0a921d54043867f188a03ec27b87b50782006c17e81d11d3103ee32387090e1e0d941b480ab001e15e42ba87550a9650a40438c45169a140c07d815c822f402c0e083151e3d03ee01496392576086c40f829f2d0d02ae61a80878a36052a007c00f06ca01443da83c103f6006a007c3690c8e1c24a30875906ca1c3c0288c451a3a02acb6a80870016003c0a687b50782054c01a87630436545402884f704fe49ac11b80bf1a51021e32387090eb20da405596c30bca5184b6a8d1d188a0d9438780512cd6021c10781cb02ba0a743da815327be006ca8a84f704fe107c93582c101f631842148d28810f0da41b286470436045c2c68ed100524dac2b19763087a13dc0434117847e0366768859d031102ae32387090cfe51842de8fb30bde02b402dc41d0521014639d805b01b2191c3ac876100a25b340a4955c80a301440ae4071834602aa028c05b0e760364323875900a2045c12c97d30e561aa4b7180710475014602d873b01b2191c0288758822f07ec6ac813881b3016c39d80d9022e0dac08c8759027e014699a97e30e12164c3b794612d860144148413f80b61cec06c811706d6581413d946101b2045c1b5960500b61cec08c875904f604fc38086b50b961d142c283370ac605ac34741a983520bec1888f9b1f6e38941d68fba83533c8c17c8f0b1e2a3c641d68e1282d70884984413f83f6306409cc0231b4d04663a9863f027e2d0208bc0d900b61cec08b8a6b0eb21ad459c411781b21d4c08b93350e1216a43b78e7a822f1abc02d873b005e518448f8ccd10a1036602d937f14c61bfc017405b80b6028406c875500aa15f42ba95151e1200a49ee932101b6041c72e811503e5036606c857d0aea1cec9db960502325f6206cc05b00aa052a055c3872c6d027e04f8bda80b7016c17280268117141c5ec8ba917be4c4c5ed405b8116016c05586870b7e045c14040ab8116016c0878579035204e2045c5791e1209dc04586850cfe036438080ab027103663a2857d0a964cd45318cd5132a073c41c408b84da022c2ba857d0d6e1b3c038d3dd0051016e52f805b0eaa05ac342870119a9016e52f85790afa15d42a5873b0eb605ac34286872b961c0433f8745123e26542c985a50b521dbc06c83351ca608a40f983a100e2008c02d8381143905ae38493f904f504e62bc8575040205ac0bf91c3058204e41f6884f07022faa0b5c57d004605a6a85838102d104e65d7838117f903a633f80e88233191c09c8851077a1dc49fc86852d8604620b2c2090219035628985e5122a173a054d3ef02150186b5c806101524cd42d481568153015412780d50f561ec454f80d50f621eacb5c81650f22066c124950b00c216fc2be8241015209944e540d581aa015460340d5869e1ebc14940a39d364c8a042c11102d5018602a806104ce542a03ac5930b520622030c29300460184b5c80750afa60c40b28cc716b6021203ad6b9266a16a42c982a901460a4c61880d500ea5ae4011811f00c2300cb67934917be02a45a240d5ad724cd42d2925902ca008c06a82e5077a0ab60978129019a327420d892485530a4c01180610022331a149c51d0045014639d85cb00a23222133c293049f093c01140a980460f5c054824f84ce0d3a054c02307ae02a4149816505ca331c143824e8527008c3d5851c8153008c1eb851d00c2542a000c0010151016e000805a81e3000407840e9800203a2148c0010551039600080e4831b00040c6428b8002465a134c00104d109ee000827a847f000411f428980020a2a104c00104110a1e0008e5484830004120428380024af2140c00108c909de0008b7a84e7000448c40118002004200dc001003509c6000890284df0004184426b80020f4a132c0010705097e0008e1a84bb000492e41138002044a12dc00123450966000826a84a300046ec424f80021512011c0010045093600087da843f000410f42438002355a11ec00104dd08e600082ca846f00049de423580022ac2118c0011c8108ae00087de84530004132422780025c5a112c001112d08860008c0084270004572421180020b62100c0012b9907f600083ca83f300041e441f5800224ba0f9c00125a507be00092b083d700047bd41e98002412a0f3c0012331078e000918a83bf000474841dd8002461a0ecc0012329075e00090dc839b000477741c9800246820e2c0011de507060008fe2837f000489841bd800233920ddc00119cd06e60009188836f00047ad41898002) (q (ReplayFast.packedGroup 6 0x1fbc04680ed0052002c00a804b009e031c0b8815d006207ba08cc04f001603b40268013195e0462027c00b005203b4025804f009a00541a3814d011a25ec65c87b502e21cecac48136829b03b4026834703f2012c00a800b18f62d840b8834711fe3714866903b03e21ef4af3414992165452083cafd160a2c0457f84a915f50026004816d04dd0026004817d04dd0026591800904e103b608380ec827f601414f80ed81da023209cc61503da502a091c54f115a5cc2090ca270cda28c208ec1a307b1045e21481d681f707e4a834059824601640f440f786ee48d2078c4d7032a03c4522400188aa000402d40f1833a135a070c9e9033a289a050c4ff00b50236046814f2a290236a8a80f101ee028404680e112de267c95b89d481c3545407880e1011a0ac40ce897481e303dc05080e1011a03ec2d980f1022e04744b0896302420b7c1c88b3302e6055a08ec0e1033a03ea08bc0e101e2014407d811b1366159c0ce808d12e2258c6ae8968821f03f4bf840ff805e56dc0ae40fb80a203844b780a1133e03dc0468121134e4f343b48179263e49d42d682cf04b60da413540f781c203dc075c05100c101ce039805a81430384a8a8367014103864d2808d01d6038425389b7136a00a407d951481c30e844d280eb136e0d8c030808d136a16cc39d80e10b7e2594a8a814706ce03fcadc97932d1213b44c785130d7e088c1fb40ff936e26d4475802901f704c496440eb80a20d8a070c363135e03ac26189b501c2131c08789b081d7545407d80eb106a266a07dc363136a047c02880612a2a04c41b9904d136503de04687a330a503d62de8188811b02344dc40f38826016a078c37b070e26aa075c3210741038627780e117cd03a60ab80e78b2a168c2ce85a9005e312c0ae40d58af25d6a05ec03b27ba00bc0ae867f047502be05e80d52646059401d93dd01d202ba06ac5790c8a0d0a05ec03b28be4f74057c23b02b902b603f805a8157159c9a240a784f25e7c36a984a814716340c4409f88aa016a041c08300b5022e0d68ddb06da318a038d39701fd016e038808b033a016c556408b97be022c0388a93013e066c02889ad17c2307c008807b0ece2f646ca808f17aa028c5c58835023e0b04b6340a38e4e16cc97083b50e6a0ca4465827d08ee52da047c5bf02ae13f4b32408b952601c40cd809f135a022c0088b8b17b2023c41a887f023e18dcbf88bde81172f7c03080711526022c5d4408f97ba01840388bd929ce1a34475967100f64e12045c5b3033626b40088bd90e4e4c7a03dc12f0051016e038819d00b501c65dc8c1b17b62aa403d8bdb06fa008c5548179072a01c460e8195146e15f40088c170b6e1c9c98f8b3317320b741b3954d1f3e0fa435584a480e32aa45ed965f17b6022c04789c1072e4ba45cc836700ba16540388c1a811f2f6c0cc8aa881170dec011407b83322702038c18900524bc42d6811f040e305a02ec2412401016e02d8967034a2aa202dcaa900ba2a9c008805a80bb1ebc01482971505016e0d189e680b3048c0d881ff03d500ee043800f801e0144047802f0d0e30d433f868500b2016c2bc84910eb2161402e836b00e200ec3b18a652a2900ee01d822680e31c6c119832f140500ee1cf8b19065e074c19c8c5b0ac6057411682a1015a1c3c21a803a80bb00bc61a805900b6023c33f84910d0a1a1c00780510da6017490c85790eb21614038822704660cc4308923b1a8632cca698c6a80e32c6406a811b0e5d01762bc87592e7a04a4097805f1ae1016e02c802f0d0a19fc61a8687011e003c028805d00b61acc3809513046601c42be9219021a035458c80a71ffa05fc17c914e80e31c040ae82a701ed016e028800f011e00bc3438c3500b20174387805b01163eccb1086d302ba545403898050b9d01c658c807b00e20a2c14181c1030250540e4408b8e3648642be80d51632089c097812912160994156850280b700bc342805d00b230d40078b4d0e5e15d43b080e70b7a51141b581d500b618aa02fc22d02b90176028800f011e00bc3438c3500b21d646aa80bd0afa588402f875b0da607cc196832f22c205b40794059805e1a1434386450c722d3402c85750e5606aa02cc02f0e0a1914343808f001e01443cf80590ea601741b5805f03e60cbc8b0807b00e2097c0ec81c1030209540bf407180e20afa03dcaff16062be457e8af101161364b2d405f963205bc60f80bf00be015425e8de680bb01643a9802f0e0a18e43228687011e003c028810d00f62c640118c1f016201741b182bb070e276a03dc36700f50236aa889d280f707cc17386c9002a176408b831903c21ed41e0807b014d016602c808f005e18e45a68c3521c615f40ae80f1045a04bc5904059805e1c143228687011e003c028810d0142023402c408f805e19fc61a800f011e1c1405187610aea02aa051c08f0e021c143428c350d0e003c0518b4d015e5b0c3aa85bd0f4a3f7ca22815106d6074caf940afa5f20dfc05e40a3811e003c14387051f661c0461a80a304fe5452051c0a30051023e342867f186a1a1c0078051011e03ac35986b90dfe544c90c8fb3015602bc3ac801d005102be7d9863311de1d540578451005238cc0ae82a7063502be0518227015e057458c8023054206a2055c75b11de02aa075c67f186a1a1c007870f0c8a) (ReplayFast.packedGroup 6 0x2ba00dc0c30036068c04240cb819e02ba042c0cb0037006c0614069823e015c034401b8036021207dc56d001234541f68725086618b40ed40f7815e033c07d401b803606940a240d189c2539c43f8637021d02160428a1c80a3014405740cb832e2a02050c0a1015d01a62be86ba80471ae4057401b80462a0400d8a752402008c540801b14ea004454480c3001201a40568155150a5fe49c440238186067401140bd818e03b2011c029025e047c00880c300122ebc065808702762eac0689389124a008c05e814101ed04ee014811f019600445d78265018600242df815702aa04ec0a0c4c3190a2ed209dd38d012a124c34380c907d602bc5d684d301550346014811f018600245da8c85098603440628094819700445d780c3001201a4056815527122eaa00dc01b01962a3a00dc3870035032e0ce80c28037006c06580110109032e0d280c28037030c00d819d151d006e04280c3064204ec0ce80cb00365dcc3da80c300120144057807500521e6408f86c5190a134c54340cb8186067419083c1077a01440618009034a02bc014811f190a139426984df015a2a1c0658a848277030c0ce8a8881f703c407980fa81872a2c06181991761030e0038bb1028204ec510836900fa059c07681f900de030c1de41419762021409ec3650afa01f4593413b832a068c54540cb823a032c04a4137816603cc02d40f780b6554c07b40af815e1474013413581e612ea06ec0dd2bbd049e06e968e821b037428240d381ba034a06bc0dd01ad0236086808c8217042c04640e781ce0232070c0e101190286050808c8103020404640ad815a0232092c4fd01190476278808c823313dc0464105820a023203bc0770119032e065808c80d701ac04640c7818e0232064c0c9011901a6034808c818b031404640c38186023208bc59d0321044e09e81d880a7183402940ab8b5e02aa088c421080504262108408820f1084202405b88b2016a07dc45100b503de229805a81e313cc02d40ef8882016a075c44300b5039e27d805a81c313d402d40db887a016a06cc43700b5033e322805a8103020402d40c18c76016a05fc44900b502f620b805a816715e402d40b18e6a0502057cdeb015d00c61c480308023004404640af953a2b441c3802681532b1454d838700122e240288ace8147192402d407d80fa023204cc4cb2b410256084808c811f091412380ec809b115402d808f012a01346d74095884a10ac6d6408f88aa016c8828db1084e43ea03dc21d28f228f40ca8bf880db08bc0ae40658c8e4e6a030ce311bfe316470f405d854a057202ac009068900eea718199092d008e2bd805a801303ac004802300aa57a460140098076018402e805b0c8a0194823827f09fe19546f8849101020022032c09901190176030805d09b201b4058405d814600ec0308197033605bc046857d002201ecb60921900ba1cfc0a397c30b1a019203dc19702de066c04680110842018403d808f017e5e9c0588bff00460f5c01d813b078a02548d284f725b203f478140a381820a6a01dc03b00c1027688683d502fd02561d8949516ed0216092848680ff4d2c02d406d81d209da027d111085243fa026d0f908524412025cb57023a0382018c023029500760c381170365003e017860b01fd001e0ae800f001200a4003801d2a2a023401794c50cb62b5c01a812902b2438ca4b81010b0a41e467b8c5118ed00760048007005200bca62815d0cb62b5c01a801d00fe01a4120812902b20584a4b82472fea02a200ec009000e00a401794c502ba196c56b822b003a00c42de80d903e900c60048007005200bca62815d0cb6003c0a580af2646044c345400f80c200a40038035001e010c48e81890b7a05740808129012a02f2007c15d0062018408584ff001e00240148007005e082432d8685009604c427c404b80c21c0401a815116da01240fb8995163100c6011808d07ae331c1c08144801f003c011838b070a331a007c0e7031216f40ab8061004600a408f810b09ee130c27f805b071603bc1c28beb1e062fd2004c007050e00a401a815d06d608ac39f801d043e003c0368009048e026c08881152f2652d458782a307b5003e147859d01450026143822b005200d4085806d087a113c0fa808507e60392003c00701da00a40ae809b001e032c06789252a29001e00380ed00ea00a40048129025e058c0ad815d01362c3c123800f05460a9c623808d12f603dc018804b24021cec3da404b8f3a0d443da4031961e095c1768126801f03b40ae8bcb04a10026a8a802101da01d4014815d00124a745878799005e026c05992251892031c49a800f004e01841c39161020d0086078950a800f001c076815d00132ba41094007805e05740038061005200240978135045600840ab85bf0b3a16a4607813f22c203ea010d5a32d86571403c400982ba196c0038119123a055c1314007800e03b40ae809b0012002c026804b195e05c447f400981da057404d80070052249447f951501da043427b8209161e0082003c0ed0fde02340868031009e1fbc046803103ea0434076802902ba026c00389252e720984017865b254e055c99685a9013a1e64b618008800f01843f7808d006207d408684c303f203b4014811f013624940038b0315fe27ec57e872720924a6a027c4f702ba026c01d80da8063)))) (q (q (ReplayFast.packedGroup 6 0x1d9c2be8be70012000c13a80b529720f0c5f8803502960fb400691a51dee349c268400d802a014c006400b8006066c54f811b153200540238881109a21f490f885900062a54270800b14da00240288aa101324b7454b8a77006a4e2403480fa806b15f40af80348017005402d8a9500162a7c0288aa1008e015443f4047802a000c54a84e10012539c08d8a988017016c54f801500b6002ca228a990012000c0688a94801700540018a9509c216c4004804700162a5c34a804908be220ca2d8aa10f0e1dac00d405b8336000a02ac8bd00121d9c33a838b2d4d011e011800a8063000c0a88003006201160cd89e48087038c5c9403782a606b201ac14701e6172406580e5026e1cfc1b388c92b123d4a018c1a50005007e0cf800280270664001c009000e000c04380428007000c00f8031002a012c0038051008e000c00f838700260d9401a80a101d601140fa801b00d6535c01b4045802a012c00f8003070e004c01a80a10052047c028807b27122e24aeb80a8806b0054003836500a200d40a481f5015e0532009c1fd003d000e043801300060082009c029000e004c0378020803f006c01786670012011400f950b00b6014402a405b8ed20e04b5388bb118620a4442805b13ca285c0bc96da80b7005494d819709862a542118034808b021c00380438052000c009806e8007001c03e808d01d602840768029025204bc0f28009124a023c1238091008a017c00197872906010a00fc01f000e011c981401f81d2534400a801f152a03a4146401f80a2016c00f802880b7028401ac145000d007e061808d023e03a402d85c9018600d4003836500d6247403a826502164b8c062801f022a01e401787250cce0024010807b0ad24e249b78767180903a609e800680b7002402d8bf1152e03a40cb8a29002220d4bc28bee81d30504a87405b8186002407480cb0166016c07a8d23028228ca07ac4c70b62117c350888328b64d743c683b7153d016e22f80091536301460183b701761a84b5d88cf10ba12ac206805b01df020400340e98012131420780e910b221f42118a9b180a300c3b390e68187002406180a101de2a6c6028c0305322fc2077c0a101860024211887d10b203a454b8007027a543a074d353271602ec12940e7802a289c0cb8a9481cb02cc07b40df802a30b201bc3c1006d03660cd81a113c902be0b380ae81af1b4c09340d58da634c2054c0a9015d033e369810c80cb0194057400f8da6003a063c6d301fd01c6369807081831b4cbeb40bf8da658ea04ac6d3254d022e36995b4810b1b4cad1406d8da636ea02fc701015d012635b80ae808f191c05740458e0a02ba01cc6dd23090056013801500360e0401d4003a14e000c6d1401581d2001c01c8045000e0054077821a808b055c2ce85a300ea16fc1344043a20636dc2149114806f05640f14015800e00e401b815d001200540138b2f0f6a010c1e08fef0ea60c4c8df4043842e0a748b683051fdd00e60358288802b00bc31e86051912021c01b802f0c0a00540ae823d023a049474a92fe806f16fc04381570b4616742d48268802f5df41c08a9e802b001c04681490511002e075800b0012443c38780ae8017002400580eb010a005401b801722c203ac042800b002a00dc0368ad702ba08b406a800903ca02fca33850f007217bc31c804302323b440a1861a808704b405740398bca09dc47e401780da057411680d503ca03ac30f829f0bde025402380bf28ce007c00b812b0e5614b201bc01501d6021406a80090016079403694530816101c28780c1019e00dc56b85ef0e5600e40578555025a118a01cc1e518aa036402f8122806f514c004916100150056004800b01d600dc0b191608017037c02282b301d6002c04282b9000e086410d8287006e0404a9b801501c9002e075808501be011415982b9045a002c063802f005200e449a957d28ce0424073400b801603ac05f82430036028c09d400b805e037c022801b056608b415c80eb010a010c08894670212002c34380390aba187405788fd2aba1e742748b2f01161ed44c890ec8087037c02282b9056608b42de818d0312046c0fa801502ca010c06b400b8222042499e800b01a50116022816b01d6021401b9467081600240b0404582d600dc2de805f00da005400f8049008a03ac04280f50b3a19f20b5c15d01d60a8c04a40df81d6037c0b1c03702ba0a7c04a40df81d60214a9b815d053e058c1fe8047012b037c04a416381d60214a9b805f000e072c49a892501c902163068609010903c618283131dd103ae017816301d603c4246860d01fd03ae0b180ea82a327bc0cc8a2c81df04fc0ae40eb81d603bc0a8815c81df058c07780eb02d3086c0034107891616f4083416782221a1401741658b4e05ec155400d801a09120b1c02f0c1a1234203818d022100360838111001a1772072c0e500510586b6b910f015d04b669e8cf70dca351a00ac015025a0ff206bc0d701d90526035808c81af052406b415f81e202ba06cc75f01b2158a0adc1e5000d05660da842903b9055616382d107022dd20a9cc6305f2360a0a8cb0f01d905363da83c103be077423c81b881cf039c04640e5807203920a5c4dd09ce2f9a0a2c08101190506056920082770dec1c08b0282333b4400b410f822a057c0f740c3823202ba042c6d90e16) (q (ReplayFast.packedGroup 6 0x46c000842f0012006c0138c0300061a445c84003ad82000c01740278016000401a80090036066c2b380992d222a7a000c00f00161e0c004801b0ed6009451888570236300c5fe85b10086159c46380010e6a48045ca4025829e008e00780208017003c011800b001e037a005c00f033a002a00ec02f0162022c3029704802f005c04a40198e4e017c02194e7190a21fc08f8780801f009c1c0801a800b005401c4003810a5b0a000c02f000e000c11a821502ba00048ea4003820a001c01481e5010201f403b806b023e24740c481070b7a000c002800f00320fb4073400f815601ea002c05717f201546f683ed27624d8400091031dfa044c23087fb214d000e0578099032e025c6014001815200742fc800303fe00040128069001e060400e8305015200742fc800303fe0004012804700563ac4075800480570c4c00e4005815200742fc800303fe0004012831105f238747468e831d5604540d3971f0fe63a9440783c7050a0b4a000c003003a01bc000802d020a00140e2800f06263c12002c02d000200740198001005a0414001801d03fe17e405481850056022404880050d9e09d41508139031d00ce007800700ee01ac082831105f20c4c0788ec31dca2474087402d81da18b4003821b027e4892000c65b0c5a00cc016801d008e18b401e8001001e00dc189820c807b196c02d4033803a011c00380770066040400e8047007a003c0f38317036e045418081be807b0c4417c8313001e453408a8f6c8067073400783131dfd007600e80ef003a001c035807d0cb6016c00180691fea012c1f681f500f50076001806f0c5a007401980eb038603b49cb81688067007432d80471b0610a402d8ff0803b196c316801d005b016c04f401d800602a431680eb01c2014400e806d1b1a00cc6b18d811a9e35cc0168cd3253d00ce034862d2d2e3b3466487c90f96497c93f929f00c100760378ff31b0e3b2c71a802d0416227a001c0470c5a000c7d280eb1f4600746bb842901c20144076401d8006011c7d280eb1f46324c077800700fa01ac03b891d00ea0994971804b07da01ea001c15b0152000c0238e6d003a35440828e0301d639ac0198007034e1fc492f803d041e38ec0208139038e09d414a8321077a39a201ec18b060a399200ec0a90006011c73680eb1cd610a410280e118d200fc01e8e3b161e380a001c65b0c5a0124001805b0099000e02485f9015218b4075801d009e0244001404f8bf218b45a780890b9e524c18882f9062635bc6d28db5022a1a92001c62d01520124075802b000a024c033810300b21fdc76c8dad0f9e018c003821b00e2000c02740678cb618b410285cf1aca0a7c11d40598126001431680a90bf20124075801d00b210a400783131b69016605480e118d23594028c007161e086a00ec24d030e00740eb83af0111012600785f90152011c3168049012602240f2803103da080c056827106d602cc028831305f240a419790c680a306ec0de81af00b2036c1254049808e01240c18105035d0126023804906263b7a024c1050626442a023c05100ce011c017865b00b6440a023c0510092130c023807f0142274476e85f31ce101fe2fb8425016a011c02880491ce1011e21285f700a2011c05480b500fe39ca05ac0f908f200b43e6407fa53a019c0288e770be63b8202dc60d00b500e605a80eb01e601fa001c039000502e60aa8002802b005406b8002816f000c00a80d4816b000c00a80ce801f000c00a800e8097005402540b18006005406340af802a048400140a7814e000a038c071000502a600a80c10005029637d800281431a740014099802a2f4c0014097802a02fc00140959aba000a047c015012a000a045c003002a022a042c015010a000a046c6f9000501e696d800280db01b4001406f8dc2000a034c6f30005019e378800280cb1b54001405f8cda000a02dc015252e000a02ac01517cd014e26d800280a31bd400140498dd2000a023c6df0005010e26f8002806b138c00140318c5e000a011c01517d5007e34d800280270b14001400d8dfa000a005c015156d000e001800b0342003400581930005003600f800b8062002c00181a50062002c001800d0e4a55240cc8ac50e4e2b32006c0150062002c0018051001a0d9c0098acd15662b3c1c385b91006230c435802300ca08e452b4023802a01445678acd0ece2acc005800900064db453780b9157a046c01a8b4b1589004e018801300150036028800b0006066400a8acd15662b3c1778a78801700540048003001624a45f389271536171c0288c03180a16e43b3800d2b762e449bc87351196233446788d10c6e22f442e811b17f2142c02183290e4e0af40118673169611dc1f7847301ca21cc5f8817702ea02dcad693ff0a66147c05882fb0a19010e00a800900a230146019379119622f408d8bf90c6e2f9c2dc83eb00471c9c15e8521060e0bec897400d802a051c1b3873f001a16f4098923d0266194421c400d802a002c0288c0518061d9c5f385b91536000c5fc850b003605e4af6800d16e2008c01a8bf1016e019c04b87e9213d008e00a801b17f2300c5f3800302960fb402380af00462fc406e8042808f002400180a527cd008e28585b9001212740118b3708ba0ab441a400d802a002c54d8051003657b40bc8bf90e7e0d9c0a38c051806) (ReplayFast.packedGroup 4 0x14020800f007a002c454800d006200ec09e8022800300bc000400fa88a003a000c0290086021413a91f300360ef4000402f806e0082016c037007d008601680450012001403c887f0046046c0058032800b0014010815c800b001c076800501010086017809b0042196c047800700a2020403980d2801f003caea400b84e6002a000c2310001013ebcf800a809b4f1c005404b83fa0002024c42d0015011e1f6800a808b16c40054043801e2e8a020c053001500fe0078c36807b003c620403b801e2c5a01cc00f1489004e0098000806f06740004035801e2df2019c00f159100b60078acc800b020c0024021801e005c01d80e0802f005c00ec00f0075005e007801d002e002c00080530012027200ec0c5019200a449280208033003cc408020802f099409a40158192106a002c001034a06640cf89ee800301d4000800514ba017499a4005800a0006000800f18150016002800f1805001600b857d0e76001c014812f000a01f408b8018800b005c0038369000a04f400e4005800e006c002824301720f3a002c0150146001200bc017032e003c51840178016006c54f89e50ade005a015c00b0176023200cc00b0012066c01d801901b2515c54c40278052249403e80bc8007002c07e80a6800300940018a2d004a000c02280008007))) (q (ReplayFast.packedGroup 2 0x1a5403280150092249420680c510bd00260028029023e00440108037007a013443488ab0012010405280190095002e014811f0042001400b8023006e004401f803d003e013a000c021006e00040108013001200ac002803f002e03ac007803d008e43f2000c02100260024015802d002e03ac01780010012) (q (ReplayFast.packedGroup 1 0x401a801d023600f4001803f010e001a001c0030009001e0668027000d000600e80230022001400580b70052047c13280010042010401b803d0012) (ReplayFast.packedGroup 0 0x12802f0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34441 : (runProg 6 (evenMask 217) (s34441,get4 s34441 0) p34441).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h70 h78 h79 h81 h82 h88 h90 h93 h96 h112 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34441 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7482 u82 82) u128 128),(R u1 Z3 1)⟩,⟨Z1003,(R Z4956 u96 96),Z1003,Z1003⟩,⟨Z1775,(R (R Z5779 u96 96) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z6887 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z186,Z3760,Z7580,Z186⟩,⟨Z1154,(R (R (R Z5258 u79 79) u93 93) u96 96),Z1154,Z1154⟩,⟨Z1965,Z6148,Z1965,Z1965⟩,⟨Z2770,(R Z6989 u70 70),Z2770,Z2770⟩⟩,⟨⟨Z372,(R (R Z4248 u79 79) u126 126),(R Z7671 u88 88),Z372⟩,⟨(R u26 Z1316 26),(R Z5378 u96 96),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2096 u112 112),Z6512,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2869,(R Z7162 u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z716 78),(R Z4794 u112 112),Z7764,(R u78 Z716 78)⟩,⟨(R u26 Z1526 26),(R Z5582 u126 126),(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u45 Z2300 45),(R Z6786 u82 82),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3184,(R Z7406 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7505 u88 88),Z35⟩,⟨Z1042,(R (R Z5007 u93 93) u112 112),Z1042,Z1042⟩,⟨Z1837,(R Z5818 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2612 113),(R (R Z6933 u70 70) u82 82),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3817,Z7610,(R u65 Z239 65)⟩,⟨Z1187,(R (R Z5276 u79 79) u96 96),Z1187,Z1187⟩,⟨Z2012,(R Z6320 u82 82),Z2012,Z2012⟩,⟨Z2807,(R Z7010 u70 70),Z2807,Z2807⟩⟩,⟨⟨(R u26 Z469 26),(R Z4560 u96 96),Z7688,(R u26 Z469 26)⟩,⟨Z1360,(R Z5421 u96 96),Z1360,Z1360⟩,⟨Z2180,(R Z6597 u128 128),Z2180,Z2180⟩,⟨(R u113 Z2937 113),Z7202,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z795 16),(R Z4847 u126 126),(R Z7795 u128 128),(R u16 Z795 16)⟩,⟨Z1581,(R Z5698 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2323 109),Z6815,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3267,(R (R Z7426 u82 82) u88 88),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z7526,(R u1 Z100 1)⟩,⟨Z1097,(R Z5045 u126 126),Z1097,Z1097⟩,⟨Z1875,(R (R Z5855 u112 112) u126 126),Z1875,Z1875⟩,⟨(R u124 Z2668 124),(R Z6950 u70 70),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z324,Z3876,(R Z7637 u88 88),Z324⟩,⟨Z1208,(R (R Z5296 u79 79) u126 126),Z1208,Z1208⟩,⟨Z2048,Z6382,Z2048,Z2048⟩,⟨Z2831,Z7045,Z2831,Z2831⟩⟩,⟨⟨(R u43 Z532 43),(R Z4696 u112 112),Z7710,(R u43 Z532 43)⟩,⟨Z1399,(R Z5472 u96 96),Z1399,Z1399⟩,⟨(R u43 Z2223 43),Z6684,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),Z7239,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z957,(R Z4871 u112 112),Z7821,Z957⟩,⟨(R (R (R Z1621 u79 79) u93 93) u96 96),(R Z5731 u93 93),(R (R (R Z1621 u79 79) u93 93) u96 96),(R (R (R Z1621 u79 79) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6838 u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,(R Z7442 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z162,Z3688,(R Z7556 u128 128),Z162⟩,⟨Z1113,(R (R Z5212 u79 79) u96 96),Z1113,Z1113⟩,⟨(R u45 Z1898 45),Z6000,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R (R Z6970 u70 70) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4092,(R Z7655 u88 88),(R u16 Z355 16)⟩,⟨(R u26 Z1257 26),Z5333,(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2064,(R Z6450 u88 88),Z2064,Z2064⟩,⟨Z2847,(R (R Z7117 u88 88) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z606,(R Z4772 u79 79),Z7736,Z606⟩,⟨(R u26 Z1427 26),(R Z5521 u93 93),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u107 Z2240 107),(R (R Z6730 u70 70) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7265,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z986 u81 81),(R Z4925 u79 79),(R Z7845 u128 128),(R Z986 u81 81)⟩,⟨Z1647,(R Z5760 u96 96),Z1647,Z1647⟩,⟨(R u113 Z2509 113),(R Z6862 u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3415,(R Z7459 u82 82),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R (R Z7487 u82 82) u128 128),(R u1 Z18 1)⟩,⟨Z1007,(R Z4968 u93 93),Z1007,Z1007⟩,⟨Z1781,(R Z5785 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z6892 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z190,Z3767,Z7586,Z190⟩,⟨Z1158,(R (R Z5262 u79 79) u93 93),Z1158,Z1158⟩,⟨Z1975,(R Z6232 u128 128),Z1975,Z1975⟩,⟨Z2779,(R Z6995 u70 70),Z2779,Z2779⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4340,(R Z7675 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1320 26),(R Z5385 u112 112),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R Z2101 u112 112),(R Z6530 u128 128),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7189 u82 82),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4805,Z7770,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1534,(R Z5662 u93 93),Z1534,Z1534⟩,⟨(R u45 Z2311 45),(R Z6791 u82 82),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3234,(R Z7413 u82 82),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R Z7510 u88 88),(R u1 Z40 1)⟩,⟨Z1065,(R Z5014 u96 96),Z1065,Z1065⟩,⟨Z1853,(R Z5823 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2617 113),(R (R Z6937 u70 70) u82 82),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3827,Z7618,(R Z269 u14 14)⟩,⟨Z1191,(R (R Z5280 u79 79) u112 112),Z1191,Z1191⟩,⟨Z2021,(R Z6332 u82 82),Z2021,Z2021⟩,⟨Z2815,(R Z7019 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4571 u96 96) u112 112),Z7693,(R u78 Z486 78)⟩,⟨Z1383,(R Z5449 u112 112),Z1383,Z1383⟩,⟨Z2202,Z6604,Z2202,Z2202⟩,⟨(R u26 Z2966 26),Z7216,(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4855 u93 93),Z7800,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1585,(R (R Z5708 u93 93) u96 96),Z1585,Z1585⟩,⟨(R u109 Z2327 109),(R Z6820 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3274,(R (R Z7430 u82 82) u88 88),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3652,Z7533,(R u65 Z118 65)⟩,⟨Z1101,(R Z5056 u126 126),Z1101,Z1101⟩,⟨Z1879,(R (R Z5864 u112 112) u126 126),Z1879,Z1879⟩,⟨(R u124 Z2674 124),(R Z6956 u70 70),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z333,Z3881,(R (R Z7642 u88 88) u128 128),Z333⟩,⟨Z1212,(R (R Z5301 u79 79) u126 126),Z1212,Z1212⟩,⟨Z2052,Z6406,Z2052,Z2052⟩,⟨Z2835,(R Z7073 u82 82),Z2835,Z2835⟩⟩,⟨⟨(R u107 Z554 107),(R Z4708 u112 112),Z7718,(R u107 Z554 107)⟩,⟨Z1408,(R Z5479 u126 126),Z1408,Z1408⟩,⟨(R u107 Z2227 107),(R Z6710 u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),Z7246,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z967,Z4879,(R Z7829 u128 128),Z967⟩,⟨(R u16 Z1628 16),(R (R Z5738 u93 93) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6843,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3351,(R Z7446 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z172,Z3712,Z7564,Z172⟩,⟨(R (R (R Z1142 u70 70) u82 82) u88 88),(R Z5223 u79 79),(R (R (R Z1142 u70 70) u82 82) u88 88),(R (R (R Z1142 u70 70) u82 82) u88 88)⟩,⟨(R u109 Z1930 109),Z6012,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2736,(R (R Z6974 u70 70) u88 88),Z2736,Z2736⟩⟩,⟨⟨Z359,Z4120,(R (R Z7659 u88 88) u128 128),Z359⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),Z5339,(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2068,(R Z6464 u88 88),Z2068,Z2068⟩,⟨Z2852,Z7135,Z2852,Z2852⟩⟩,⟨⟨(R Z613 u80 80),(R Z4776 u79 79),Z7745,(R Z613 u80 80)⟩,⟨(R u124 Z1459 124),(R (R Z5537 u93 93) u112 112),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2244 43),Z6742,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3115 45),Z7272,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z991,(R Z4929 u79 79),(R Z7850 u128 128),Z991⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5764 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2515 113),(R Z6868 u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R Z7463 u82 82),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,Z7492,(R u65 Z23 65)⟩,⟨Z1024,(R Z4977 u126 126),Z1024,Z1024⟩,⟨(R u43 Z1802 43),Z5792,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,(R (R Z6900 u70 70) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z194,Z3794,Z7591,Z194⟩,⟨Z1163,(R (R Z5267 u79 79) u93 93),Z1163,Z1163⟩,⟨Z1986,(R (R Z6302 u82 82) u88 88),Z1986,Z1986⟩,⟨(R Z2785 u126 126),(R Z7001 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4384 u96 96),(R Z7679 u88 88),(R u65 Z434 65)⟩,⟨(R u26 Z1324 26),Z5402,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6548,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7193 u82 82),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z750,(R Z4821 u112 112),Z7776,Z750⟩,⟨Z1573,(R (R Z5667 u96 96) u112 112),Z1573,Z1573⟩,⟨(R u109 Z2315 109),Z6797,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3252,(R Z7417 u82 82),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,Z7515,(R u1 Z44 1)⟩,⟨Z1078,(R (R Z5019 u96 96) u126 126),Z1078,Z1078⟩,⟨Z1862,(R Z5833 u126 126),Z1862,Z1862⟩,⟨(R Z2650 u60 60),(R (R Z6941 u70 70) u82 82),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z273 u14 14),Z3837,(R Z7626 u128 128),(R Z273 u14 14)⟩,⟨(R Z1195 u88 88),(R Z5286 u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2029,(R (R Z6346 u82 82) u128 128),Z2029,Z2029⟩,⟨Z2819,(R Z7025 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z498 78),(R Z4588 u96 96),Z7699,(R u78 Z498 78)⟩,⟨Z1389,(R (R Z5462 u93 93) u126 126),Z1389,Z1389⟩,⟨Z2206,Z6620,Z2206,Z2206⟩,⟨Z2999,Z7225,Z2999,Z2999⟩⟩,⟨⟨(R u26 Z897 26),(R Z4861 u96 96),Z7808,(R u26 Z897 26)⟩,⟨Z1589,(R (R (R Z5712 u93 93) u96 96) u112 112),Z1589,Z1589⟩,⟨(R u45 Z2331 45),(R Z6824 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3284,(R Z7434 u82 82),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,Z7539,(R u65 Z128 65)⟩,⟨Z1105,(R (R Z5197 u79 79) u93 93),Z1105,Z1105⟩,⟨Z1884,Z5960,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z6960 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z347 u79 79),Z3885,(R Z7646 u88 88),(R Z347 u79 79)⟩,⟨Z1221,(R (R Z5308 u79 79) u126 126),Z1221,Z1221⟩,⟨Z2056,Z6422,Z2056,Z2056⟩,⟨Z2839,Z7098,Z2839,Z2839⟩⟩,⟨⟨(R u16 Z576 16),Z4739,Z7724,(R u16 Z576 16)⟩,⟨Z1412,(R Z5489 u112 112),Z1412,Z1412⟩,⟨(R u107 Z2232 107),(R (R Z6719 u70 70) u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z3092 124),Z7251,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z972,(R Z4894 u112 112),Z7834,Z972⟩,⟨(R u16 Z1635 16),(R (R Z5748 u93 93) u126 126),(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u49 Z2490 49),Z6850,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3372,(R Z7450 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z176,Z3722,(R Z7569 u88 88),Z176⟩,⟨(R (R Z1146 u70 70) u82 82),(R (R Z5233 u79 79) u126 126),(R (R Z1146 u70 70) u82 82),(R (R Z1146 u70 70) u82 82)⟩,⟨Z1943,(R Z6070 u70 70),Z1943,Z1943⟩,⟨Z2750,(R (R Z6978 u70 70) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u16 Z364 16),(R (R Z4212 u79 79) u93 93),(R Z7663 u88 88),(R u16 Z364 16)⟩,⟨(R u26 Z1308 26),(R (R Z5363 u93 93) u96 96),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2079,(R Z6474 u88 88),Z2079,Z2079⟩,⟨Z2857,Z7140,Z2857,Z2857⟩⟩,⟨⟨(R Z617 u80 80),(R Z4780 u79 79),Z7749,(R Z617 u80 80)⟩,⟨Z1487,(R (R Z5546 u96 96) u112 112),Z1487,Z1487⟩,⟨(R u43 Z2251 43),Z6758,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),Z7288,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z995,(R Z4933 u79 79),Z995,Z995⟩,⟨Z1754,(R (R Z5769 u96 96) u112 112),Z1754,Z1754⟩,⟨Z2522,Z6872,Z2522,Z2522⟩,⟨Z3488,(R Z7468 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R Z7501 u88 88),(R u65 Z28 65)⟩,⟨(R (R Z1037 u82 82) u88 88),(R Z4997 u112 112),(R (R Z1037 u82 82) u88 88),(R (R Z1037 u82 82) u88 88)⟩,⟨(R u107 Z1827 107),(R Z5807 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),(R Z6910 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3810,Z7601,(R u65 Z231 65)⟩,⟨Z1167,(R (R Z5271 u79 79) u96 96),Z1167,Z1167⟩,⟨(R Z1994 u70 70),(R Z6312 u82 82),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2796,(R Z7005 u70 70),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4516 u93 93) u96 96),(R (R Z7684 u88 88) u128 128),(R u65 Z446 65)⟩,⟨(R u26 Z1328 26),(R Z5411 u112 112),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨Z2175,(R Z6566 u128 128),Z2175,Z2175⟩,⟨(R u113 Z2924 113),(R Z7197 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u16 Z785 16),(R Z4838 u93 93),Z7785,(R u16 Z785 16)⟩,⟨Z1577,(R Z5675 u112 112),Z1577,Z1577⟩,⟨(R u109 Z2319 109),(R Z6805 u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3261 u128 128),(R (R Z7422 u82 82) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,(R Z7521 u128 128),(R u65 Z70 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z5031 u112 112),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1867,(R Z5846 u112 112),Z1867,Z1867⟩,⟨(R u124 Z2659 124),(R (R (R Z6945 u70 70) u82 82) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z310,Z3868,(R Z7633 u88 88),Z310⟩,⟨(R Z1199 u88 88),(R Z5291 u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2043,Z6364,Z2043,Z2043⟩,⟨Z2823,(R (R Z7033 u70 70) u128 128),Z2823,Z2823⟩⟩,⟨⟨Z512,Z4636,Z7706,Z512⟩,⟨Z1394,(R Z5467 u96 96),Z1394,Z1394⟩,⟨(R u43 Z2216 43),Z6656,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7233 u88 88),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z941,(R (R Z4866 u96 96) u126 126),(R Z7814 u128 128),Z941⟩,⟨Z1596,(R (R Z5720 u93 93) u112 112),Z1596,Z1596⟩,⟨(R u45 Z2337 45),Z6830,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z7438 u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z7547,Z158⟩,⟨Z1109,(R Z5204 u79 79),Z1109,Z1109⟩,⟨Z1888,Z5978,Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z6965 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z351 u79 79),(R Z4032 u112 112),(R (R Z7651 u88 88) u128 128),(R Z351 u79 79)⟩,⟨Z1225,(R Z5322 u112 112),Z1225,Z1225⟩,⟨Z2060,Z6438,Z2060,Z2060⟩,⟨Z2843,(R Z7111 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z593,(R Z4749 u126 126),(R Z7731 u128 128),Z593⟩,⟨(R u26 Z1416 26),(R (R Z5501 u112 112) u126 126),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u107 Z2236 107),(R Z6723 u70 70),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7257,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z982,Z4900,(R Z7839 u128 128),Z982⟩,⟨(R u16 Z1642 16),(R Z5755 u96 96),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2505 49),Z6856,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3380,(R Z7454 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z180,Z3739,(R Z7574 u88 88),Z180⟩,⟨Z1150,(R (R Z5253 u79 79) u112 112),Z1150,Z1150⟩,⟨Z1956,Z6118,Z1956,Z1956⟩,⟨Z2758,(R Z6982 u70 70),Z2758,Z2758⟩⟩,⟨⟨(R u16 Z368 16),(R Z4228 u79 79),(R Z7667 u88 88),(R u16 Z368 16)⟩,⟨(R u26 Z1312 26),(R Z5374 u96 96),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2087,Z6494,Z2087,Z2087⟩,⟨Z2864,Z7147,Z2864,Z2864⟩⟩,⟨⟨(R u45 Z634 45),(R Z4789 u96 96),Z7757,(R u45 Z634 45)⟩,⟨Z1519,(R Z5572 u112 112),Z1519,Z1519⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6782 u82 82),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3180,(R Z7401 u82 82),Z3180,Z3180⟩⟩,⟨⟨Z999,Z4940,Z999,Z999⟩,⟨Z1770,(R (R Z5774 u96 96) u112 112),Z1770,Z1770⟩,⟨(R u49 Z2526 49),(R Z6880 u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R Z7476 u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,(R Z7484 u82 82),(R u1 Z4 1)⟩,⟨Z1004,(R Z4961 u112 112),Z1004,Z1004⟩,⟨Z1778,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R Z6889 u70 70) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,Z3761,Z7581,Z187⟩,⟨Z1155,(R (R Z5259 u79 79) u93 93),Z1155,Z1155⟩,⟨Z1966,Z6160,Z1966,Z1966⟩,⟨Z2772,(R Z6990 u70 70),Z2772,Z2772⟩⟩,⟨⟨(R u16 Z373 16),(R Z4252 u79 79),(R (R Z7672 u88 88) u128 128),(R u16 Z373 16)⟩,⟨(R u26 Z1317 26),(R (R Z5380 u96 96) u126 126),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2097 u112 112),Z6514,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2872,(R Z7169 u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4797 u126 126),(R Z7765 u128 128),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1528,(R Z5586 u126 126),Z1528,Z1528⟩,⟨(R u45 Z2301 45),(R Z6787 u82 82),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R (R Z7410 u82 82) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R Z7506 u88 88),(R u1 Z36 1)⟩,⟨Z1044,(R (R Z5010 u93 93) u126 126),Z1044,Z1044⟩,⟨Z1844,Z5819,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R (R (R Z6934 u70 70) u82 82) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3818,(R Z7611 u128 128),(R Z244 u70 70)⟩,⟨Z1188,(R Z5277 u79 79),Z1188,Z1188⟩,⟨Z2017,(R Z6326 u82 82),Z2017,Z2017⟩,⟨Z2809,(R Z7011 u70 70),Z2809,Z2809⟩⟩,⟨⟨(R u26 Z475 26),(R Z4564 u96 96),Z7689,(R u26 Z475 26)⟩,⟨Z1371,(R Z5426 u112 112),Z1371,Z1371⟩,⟨Z2197,(R Z6598 u128 128),Z2197,Z2197⟩,⟨Z2942,Z7204,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z796 16),Z4848,(R Z7796 u128 128),(R u16 Z796 16)⟩,⟨Z1582,(R (R Z5700 u112 112) u126 126),Z1582,Z1582⟩,⟨(R u109 Z2324 109),(R Z6817 u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3268,(R (R Z7427 u82 82) u88 88),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,Z7529,(R u65 Z115 65)⟩,⟨Z1098,(R Z5047 u112 112),Z1098,Z1098⟩,⟨Z1876,(R Z5856 u112 112),Z1876,Z1876⟩,⟨(R u124 Z2669 124),(R Z6952 u70 70),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z329,Z3878,(R Z7638 u88 88),Z329⟩,⟨Z1209,(R Z5297 u79 79),Z1209,Z1209⟩,⟨Z2049,Z6384,Z2049,Z2049⟩,⟨Z2832,Z7051,Z2832,Z2832⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4701 u112 112) u126 126),(R Z7711 u128 128),(R u107 Z542 107)⟩,⟨Z1403,Z5473,Z1403,Z1403⟩,⟨(R u43 Z2224 43),(R Z6688 u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),Z7240,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z958,Z4872,(R Z7822 u128 128),Z958⟩,⟨(R (R (R Z1622 u79 79) u93 93) u96 96),(R (R Z5733 u93 93) u112 112),(R (R (R Z1622 u79 79) u93 93) u96 96),(R (R (R Z1622 u79 79) u93 93) u96 96)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6839,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3328,(R (R Z7443 u82 82) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z164,Z3707,Z7558,Z164⟩,⟨Z1114,(R Z5216 u79 79),Z1114,Z1114⟩,⟨(R u109 Z1918 109),Z6006,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z6971 u70 70) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z356,(R Z4104 u112 112),(R Z7656 u88 88),Z356⟩,⟨(R u26 Z1258 26),(R Z5335 u112 112),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2065,(R Z6456 u88 88),Z2065,Z2065⟩,⟨Z2849,Z7118,Z2849,Z2849⟩⟩,⟨⟨Z607,(R (R Z4773 u79 79) u93 93),Z7739,Z607⟩,⟨Z1447,(R Z5522 u96 96),Z1447,Z1447⟩,⟨(R u107 Z2241 107),(R Z6733 u82 82),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u124 Z3104 124) u128 128),Z7266,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4926 u79 79) u93 93),Z7846,(R Z988 u81 81)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5761 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z6863,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3433,(R (R Z7460 u82 82) u128 128),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R Z7488 u82 82) u128 128),(R u65 Z19 65)⟩,⟨Z1008,(R Z4969 u96 96),Z1008,Z1008⟩,⟨Z1782,(R (R Z5788 u96 96) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6893 u70 70),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z191,Z3773,(R Z7587 u128 128),Z191⟩,⟨Z1159,(R (R (R Z5263 u79 79) u93 93) u112 112),Z1159,Z1159⟩,⟨Z1980,(R Z6296 u82 82),Z1980,Z1980⟩,⟨(R Z2781 u126 126),(R Z6996 u70 70),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4352 u112 112),(R Z7676 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1321 26),Z5386,(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6532 u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2889 u88 88),(R (R Z7190 u82 82) u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4808 u112 112),Z7771,(R u78 (R Z722 u70 70) 78)⟩,⟨(R u26 Z1537 26),(R Z5663 u96 96),(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u45 Z2312 45),(R (R Z6792 u82 82) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3235,(R Z7414 u82 82),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R Z7511 u88 88) u128 128),(R u1 Z41 1)⟩,⟨Z1067,(R Z5015 u96 96),Z1067,Z1067⟩,⟨Z1856,(R Z5828 u112 112),Z1856,Z1856⟩,⟨Z2626,(R (R Z6938 u70 70) u82 82),Z2626,Z2626⟩⟩,⟨⟨Z270,Z3829,(R Z7622 u128 128),Z270⟩,⟨Z1192,(R Z5281 u79 79),Z1192,Z1192⟩,⟨Z2022,(R Z6338 u82 82),Z2022,Z2022⟩,⟨Z2816,(R Z7020 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z489,(R (R Z4572 u96 96) u112 112),Z7695,Z489⟩,⟨Z1385,(R Z5452 u126 126),Z1385,Z1385⟩,⟨Z2203,Z6610,Z2203,Z2203⟩,⟨(R u124 Z2975 124),Z7219,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4857 u93 93) u126 126),(R Z7802 u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1586,(R (R Z5709 u93 93) u96 96),Z1586,Z1586⟩,⟨(R u109 Z2328 109),(R Z6821 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3278,(R (R Z7431 u82 82) u88 88),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3653,Z7534,(R u65 Z125 65)⟩,⟨Z1102,(R Z5193 u79 79),Z1102,Z1102⟩,⟨Z1880,(R Z5865 u112 112),Z1880,Z1880⟩,⟨Z2677,(R Z6957 u70 70),Z2677,Z2677⟩⟩,⟨⟨Z336,Z3882,(R Z7643 u88 88),Z336⟩,⟨Z1218,(R (R Z5303 u79 79) u112 112),Z1218,Z1218⟩,⟨Z2053,Z6410,Z2053,Z2053⟩,⟨Z2836,(R Z7079 u82 82),Z2836,Z2836⟩⟩,⟨⟨(R u107 Z558 107),(R Z4716 u126 126),Z7720,(R u107 Z558 107)⟩,⟨Z1409,Z5481,Z1409,Z1409⟩,⟨(R u107 Z2228 107),(R Z6712 u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3080 124),(R Z7247 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z968,(R Z4884 u112 112),(R Z7831 u128 128),Z968⟩,⟨(R u16 Z1631 16),(R (R Z5743 u93 93) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6847 u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3352,(R Z7447 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z173,Z3713,(R Z7566 u128 128),Z173⟩,⟨(R (R Z1143 u82 82) u88 88),(R (R Z5224 u79 79) u93 93),(R (R Z1143 u82 82) u88 88),(R (R Z1143 u82 82) u88 88)⟩,⟨(R u109 Z1931 109),(R Z6028 u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2745,(R (R Z6975 u70 70) u88 88),Z2745,Z2745⟩⟩,⟨⟨Z360,(R Z4196 u79 79),(R Z7660 u88 88),Z360⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5353 u96 96),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2069,(R Z6466 u88 88),Z2069,Z2069⟩,⟨Z2853,(R Z7136 u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z614 u80 80),(R Z4777 u79 79),Z7746,(R Z614 u80 80)⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z5541 u93 93),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u43 Z2246 43),(R Z6747 u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u45 Z3121 45),Z7278,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z992,(R Z4930 u79 79),(R Z7851 u128 128),Z992⟩,⟨Z1731,(R (R Z5766 u96 96) u126 126),Z1731,Z1731⟩,⟨(R u113 Z2516 113),Z6869,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3464,(R Z7465 u82 82),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3550,Z7496,(R u65 Z24 65)⟩,⟨Z1025,Z4978,Z1025,Z1025⟩,⟨(R u107 Z1815 107),(R Z5797 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),(R (R Z6902 u70 70) u82 82),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,Z7592,(R u1 Z195 1)⟩,⟨Z1164,(R (R Z5268 u79 79) u96 96),Z1164,Z1164⟩,⟨(R Z1991 u70 70),(R (R Z6304 u82 82) u88 88),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2786 u126 126),(R Z7002 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4404 u112 112),(R Z7680 u88 88),(R u65 Z437 65)⟩,⟨(R u26 Z1325 26),(R Z5403 u112 112),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6552,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2893,(R Z7194 u82 82),Z2893,Z2893⟩⟩,⟨⟨(R u16 Z782 16),Z4822,Z7777,(R u16 Z782 16)⟩,⟨Z1574,(R Z5668 u96 96),Z1574,Z1574⟩,⟨(R u109 Z2316 109),Z6798,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3255,(R Z7418 u82 82),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,Z7516,(R u1 Z45 1)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z5020 u96 96),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1863,(R Z5837 u126 126),Z1863,Z1863⟩,⟨Z2651,(R (R Z6942 u70 70) u82 82),Z2651,Z2651⟩⟩,⟨⟨Z300,Z3854,Z7630,Z300⟩,⟨(R Z1196 u88 88),(R (R Z5287 u79 79) u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2032,(R (R Z6348 u82 82) u128 128),Z2032,Z2032⟩,⟨Z2820,(R (R Z7026 u70 70) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z500,Z4592,Z7700,Z500⟩,⟨Z1390,(R Z5464 u96 96),Z1390,Z1390⟩,⟨(R u43 Z2212 43),(R Z6626 u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3015 43),(R Z7227 u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u26 Z898 26),(R Z4862 u96 96),Z7809,(R u26 Z898 26)⟩,⟨Z1590,(R (R Z5713 u93 93) u96 96),Z1590,Z1590⟩,⟨(R u45 Z2332 45),(R Z6826 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3290 u60 60),(R Z7435 u82 82),(R Z3290 u60 60),(R Z3290 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,Z7541,(R u65 Z130 65)⟩,⟨Z1106,(R (R Z5198 u79 79) u96 96),Z1106,Z1106⟩,⟨Z1885,(R Z5970 u82 82),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z6961 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z348 u79 79),Z3890,(R Z7647 u88 88),(R Z348 u79 79)⟩,⟨Z1222,(R Z5309 u79 79),Z1222,Z1222⟩,⟨Z2057,Z6426,Z2057,Z2057⟩,⟨Z2840,Z7102,Z2840,Z2840⟩⟩,⟨⟨(R u16 Z577 16),(R Z4740 u93 93),Z7725,(R u16 Z577 16)⟩,⟨Z1413,(R Z5492 u126 126),Z1413,Z1413⟩,⟨(R u107 Z2233 107),(R Z6720 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 Z3093 124),Z7253,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z979,(R (R Z4896 u112 112) u126 126),Z7835,Z979⟩,⟨(R u16 Z1637 16),(R Z5749 u93 93),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2491 49),Z6851,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3373,(R Z7451 u82 82),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z177,Z3733,(R Z7570 u88 88),Z177⟩,⟨(R (R (R Z1147 u70 70) u82 82) u88 88),(R Z5234 u79 79),(R (R (R Z1147 u70 70) u82 82) u88 88),(R (R (R Z1147 u70 70) u82 82) u88 88)⟩,⟨Z1949,(R Z6072 u70 70),Z1949,Z1949⟩,⟨Z2751,(R (R Z6979 u70 70) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z365,(R (R Z4216 u79 79) u96 96),(R Z7664 u88 88),Z365⟩,⟨(R u26 Z1309 26),(R (R Z5368 u93 93) u112 112),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2081,(R Z6476 u88 88),Z2081,Z2081⟩,⟨Z2858,Z7142,Z2858,Z2858⟩⟩,⟨⟨Z618,(R (R Z4782 u79 79) u126 126),(R Z7753 u128 128),Z618⟩,⟨Z1488,(R Z5547 u96 96),Z1488,Z1488⟩,⟨(R u107 Z2270 107),(R Z6779 u82 82),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3153 u93 93) u126 126),(R Z7292 u128 128),(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨Z996,(R (R Z4935 u79 79) u126 126),Z996,Z996⟩,⟨Z1756,(R Z5770 u96 96),Z1756,Z1756⟩,⟨(R u49 Z2523 49),(R Z6873 u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R Z7471 u82 82),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3566,(R Z7502 u88 88),(R u65 Z30 65)⟩,⟨(R (R Z1038 u82 82) u88 88),(R Z5000 u126 126),(R (R Z1038 u82 82) u88 88),(R (R Z1038 u82 82) u88 88)⟩,⟨(R u107 Z1828 107),(R (R Z5809 u112 112) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),(R Z6911 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,Z7602,(R u65 Z232 65)⟩,⟨Z1168,(R (R (R Z5272 u79 79) u96 96) u112 112),Z1168,Z1168⟩,⟨(R Z1995 u70 70),(R Z6314 u82 82),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2797,(R Z7007 u70 70),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4533 u93 93) u112 112),(R Z7685 u88 88),(R u65 Z449 65)⟩,⟨(R u26 Z1329 26),(R Z5413 u126 126),(R u26 Z1329 26),(R u26 Z1329 26)⟩,⟨Z2176,(R Z6568 u128 128),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7198 u82 82),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z786 16),(R Z4839 u96 96),(R Z7786 u128 128),(R u16 Z786 16)⟩,⟨Z1578,(R Z5682 u112 112),Z1578,Z1578⟩,⟨(R u109 Z2320 109),(R Z6806 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3262 u128 128),(R (R Z7423 u82 82) u88 88),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3615,Z7523,(R (R Z87 u70 70) u82 82)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z5037 u112 112),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1869,(R Z5848 u126 126),Z1869,Z1869⟩,⟨(R u124 Z2662 124),(R (R Z6947 u70 70) u88 88),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z320,Z3873,(R Z7634 u88 88),Z320⟩,⟨Z1204,(R Z5292 u79 79),Z1204,Z1204⟩,⟨Z2044,Z6368,Z2044,Z2044⟩,⟨Z2827,(R (R Z7035 u70 70) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z519 43),(R Z4644 u126 126),Z7707,(R u43 Z519 43)⟩,⟨Z1395,(R (R Z5468 u96 96) u112 112),Z1395,Z1395⟩,⟨(R u43 Z2217 43),Z6666,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7236 u88 88),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z944,(R Z4867 u96 96),Z7815,Z944⟩,⟨Z1616,(R (R Z5723 u93 93) u126 126),Z1616,Z1616⟩,⟨(R u109 Z2360 109),Z6833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3320,(R Z7439 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z7550,Z159⟩,⟨Z1110,(R (R Z5206 u79 79) u126 126),Z1110,Z1110⟩,⟨Z1889,(R Z5984 u88 88),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z6966 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z352 u79 79),(R Z4056 u79 79),(R Z7652 u88 88),(R Z352 u79 79)⟩,⟨Z1227,Z5328,Z1227,Z1227⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨Z2844,(R Z7112 u88 88),Z2844,Z2844⟩⟩,⟨⟨Z594,(R Z4768 u79 79),(R Z7732 u128 128),Z594⟩,⟨Z1418,(R Z5502 u112 112),Z1418,Z1418⟩,⟨(R u107 Z2237 107),(R Z6724 u70 70),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R u124 Z3100 124) u128 128),Z7259,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z983 u81 81),(R Z4903 u126 126),(R Z7841 u128 128),(R Z983 u81 81)⟩,⟨Z1643,(R (R Z5756 u96 96) u112 112),Z1643,Z1643⟩,⟨(R u113 Z2506 113),Z6857,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3382,(R Z7455 u82 82),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z181,Z3756,(R Z7576 u88 88),Z181⟩,⟨Z1151,(R Z5254 u79 79),Z1151,Z1151⟩,⟨Z1959,(R Z6124 u88 88),Z1959,Z1959⟩,⟨Z2760,(R Z6984 u70 70),Z2760,Z2760⟩⟩,⟨⟨Z369,(R Z4232 u79 79),(R Z7668 u88 88),Z369⟩,⟨(R u26 Z1313 26),(R Z5375 u96 96),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2088,Z6502,Z2088,Z2088⟩,⟨Z2865,(R Z7151 u128 128),Z2865,Z2865⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4790,(R Z7758 u128 128),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1520 26),(R Z5577 u112 112),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2277 107),(R Z6783 u82 82),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3181,(R Z7402 u82 82),Z3181,Z3181⟩⟩,⟨⟨Z1000,(R Z4942 u96 96),Z1000,Z1000⟩,⟨Z1771,(R Z5775 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2527 49),(R Z6882 u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R Z7477 u82 82),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3519,(R (R Z7485 u82 82) u128 128),(R u1 Z8 1)⟩,⟨Z1005,(R Z4964 u126 126),Z1005,Z1005⟩,⟨Z1779,(R (R Z5782 u96 96) u112 112),Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z6890 u70 70),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z188,Z3762,Z7582,Z188⟩,⟨Z1156,(R (R Z5260 u79 79) u93 93),Z1156,Z1156⟩,⟨Z1969,Z6182,Z1969,Z1969⟩,⟨Z2773,(R (R Z6991 u70 70) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z386,(R Z4296 u112 112),(R Z7673 u88 88),Z386⟩,⟨(R u26 Z1318 26),(R Z5381 u96 96),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R Z2099 u112 112),Z6516,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2878,Z7170,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4798,(R Z7768 u128 128),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u26 Z1530 26),(R (R Z5653 u93 93) u96 96),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 Z2309 45),(R Z6788 u82 82),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3220,(R (R Z7411 u82 82) u88 88),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R Z7507 u88 88),(R u1 Z38 1)⟩,⟨Z1063,(R Z5012 u96 96),Z1063,Z1063⟩,⟨Z1849,(R Z5821 u126 126),Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R (R Z6935 u70 70) u82 82),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z263,Z3823,Z7613,Z263⟩,⟨Z1189,(R Z5278 u79 79),Z1189,Z1189⟩,⟨Z2018,(R Z6328 u82 82),Z2018,Z2018⟩,⟨Z2811,(R Z7014 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R u26 Z479 26),(R Z4568 u96 96),Z7691,(R u26 Z479 26)⟩,⟨Z1381,(R Z5429 u126 126),Z1381,Z1381⟩,⟨Z2200,(R Z6600 u128 128),Z2200,Z2200⟩,⟨Z2946,Z7205,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z797 16),(R (R Z4849 u93 93) u96 96),Z7797,(R u16 Z797 16)⟩,⟨Z1583,(R Z5701 u112 112),Z1583,Z1583⟩,⟨(R u109 Z2325 109),(R Z6818 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3272,(R (R Z7428 u82 82) u88 88),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3639,(R Z7530 u128 128),(R u65 Z116 65)⟩,⟨Z1099,(R (R Z5049 u112 112) u126 126),Z1099,Z1099⟩,⟨Z1877,(R Z5858 u126 126),Z1877,Z1877⟩,⟨(R u124 Z2671 124),(R Z6953 u70 70),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z330,Z3879,(R Z7640 u88 88),Z330⟩,⟨Z1210,(R (R Z5298 u79 79) u112 112),Z1210,Z1210⟩,⟨Z2050,(R Z6400 u128 128),Z2050,Z2050⟩,⟨Z2833,(R Z7071 u82 82),Z2833,Z2833⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4703 u112 112) u126 126),Z7713,(R u107 Z547 107)⟩,⟨Z1404,Z5474,Z1404,Z1404⟩,⟨(R u43 Z2225 43),(R Z6700 u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),Z7242,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z959,Z4876,Z7825,Z959⟩,⟨(R (R Z1623 u79 79) u96 96),(R Z5734 u93 93),(R (R Z1623 u79 79) u96 96),(R (R Z1623 u79 79) u96 96)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6840,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3337,(R Z7444 u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z166,Z3708,Z7559,Z166⟩,⟨Z1115,(R (R Z5217 u79 79) u112 112),Z1115,Z1115⟩,⟨(R u109 Z1924 109),Z6008,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R (R Z6972 u70 70) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z357,Z4108,(R Z7657 u88 88),Z357⟩,⟨(R u26 Z1260 26),Z5336,(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2066,(R Z6458 u88 88),Z2066,Z2066⟩,⟨Z2850,Z7126,Z2850,Z2850⟩⟩,⟨⟨Z611,(R (R Z4774 u79 79) u96 96),(R Z7740 u128 128),Z611⟩,⟨(R u124 Z1448 124),(R Z5527 u112 112),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2242,(R Z6736 u88 88),Z2242,Z2242⟩,⟨Z3105,Z7270,Z3105,Z3105⟩⟩,⟨⟨Z989,(R (R Z4927 u79 79) u96 96),(R Z7847 u128 128),Z989⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5762 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2512 113),Z6864,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3439,(R Z7461 u82 82),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7489 u88 88),(R u65 Z20 65)⟩,⟨Z1009,Z4973,Z1009,Z1009⟩,⟨Z1784,Z5789,Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R Z6895 u70 70),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z192,Z3774,Z7589,Z192⟩,⟨Z1160,(R (R Z5264 u79 79) u93 93),Z1160,Z1160⟩,⟨Z1981,(R Z6298 u82 82),Z1981,Z1981⟩,⟨(R Z2782 u126 126),(R Z6999 u70 70),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4356,(R (R Z7677 u88 88) u128 128),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1322 26),(R Z5392 u112 112),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6538,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7191 u82 82),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),Z4814,Z7774,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R Z5664 u96 96),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126),(R (R (R (R Z1567 u90 90) u93 93) u96 96) u126 126)⟩,⟨(R u109 Z2313 109),(R Z6794 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3236,(R Z7415 u82 82),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,Z7512,(R u1 Z42 1)⟩,⟨Z1071,(R (R Z5016 u96 96) u112 112),Z1071,Z1071⟩,⟨Z1858,(R (R Z5830 u112 112) u126 126),Z1858,Z1858⟩,⟨Z2628,(R (R Z6939 u70 70) u82 82),Z2628,Z2628⟩⟩,⟨⟨(R Z271 u14 14),Z3830,Z7624,(R Z271 u14 14)⟩,⟨Z1193,(R (R Z5283 u79 79) u126 126),Z1193,Z1193⟩,⟨Z2025,(R Z6340 u82 82),Z2025,Z2025⟩,⟨Z2817,(R (R Z7021 u70 70) u128 128),Z2817,Z2817⟩⟩,⟨⟨(R u78 Z492 78),(R Z4576 u96 96),(R Z7696 u128 128),(R u78 Z492 78)⟩,⟨Z1387,(R (R Z5454 u93 93) u96 96),Z1387,Z1387⟩,⟨Z2204,Z6612,Z2204,Z2204⟩,⟨(R u124 Z2986 124),Z7220,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4859 u96 96),Z7806,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1587,(R (R Z5710 u93 93) u96 96),Z1587,Z1587⟩,⟨Z2329,(R Z6822 u88 88),Z2329,Z2329⟩,⟨Z3279,(R (R Z7432 u82 82) u88 88),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,Z7536,(R u65 Z126 65)⟩,⟨Z1103,(R Z5194 u79 79),Z1103,Z1103⟩,⟨Z1881,(R (R Z5868 u112 112) u126 126),Z1881,Z1881⟩,⟨(R u49 Z2682 49),(R (R Z6958 u70 70) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z342,Z3883,(R Z7644 u88 88),Z342⟩,⟨Z1219,(R (R (R Z5305 u79 79) u112 112) u126 126),Z1219,Z1219⟩,⟨Z2054,Z6418,Z2054,Z2054⟩,⟨Z2837,(R (R Z7081 u82 82) u128 128),Z2837,Z2837⟩⟩,⟨⟨(R Z559 u79 79),(R Z4732 u126 126),Z7721,(R Z559 u79 79)⟩,⟨Z1410,(R Z5483 u112 112),Z1410,Z1410⟩,⟨(R u107 Z2229 107),(R Z6713 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z3082 124),Z7248,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z969,Z4885,(R Z7832 u128 128),Z969⟩,⟨(R u16 Z1633 16),(R (R (R Z5745 u93 93) u112 112) u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u16 Z2455 16),Z6848,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3353,(R Z7448 u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z174,Z3715,(R Z7567 u88 88),Z174⟩,⟨(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R Z5225 u79 79) u96 96),(R (R (R Z1144 u70 70) u82 82) u88 88),(R (R (R Z1144 u70 70) u82 82) u88 88)⟩,⟨(R u109 Z1936 109),(R (R Z6042 u70 70) u82 82),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2748,(R (R Z6976 u70 70) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u16 Z361 16),(R Z4200 u79 79),(R Z7661 u88 88),(R u16 Z361 16)⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),(R Z5358 u112 112),(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2076,(R Z6468 u88 88),Z2076,Z2076⟩,⟨Z2855,Z7138,Z2855,Z2855⟩⟩,⟨⟨Z615,(R Z4778 u79 79),(R Z7747 u128 128),Z615⟩,⟨Z1467,(R Z5542 u96 96),Z1467,Z1467⟩,⟨(R u43 Z2247 43),Z6751,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3125 45),Z7281,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z993,(R Z4931 u79 79),(R Z7852 u128 128),Z993⟩,⟨Z1742,(R Z5767 u96 96),Z1742,Z1742⟩,⟨(R u113 Z2518 113),Z6870,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7466 u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,Z7499,(R u65 Z25 65)⟩,⟨Z1035,(R Z4991 u93 93),Z1035,Z1035⟩,⟨(R u107 Z1818 107),Z5798,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),(R Z6904 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,Z7595,(R u1 Z200 1)⟩,⟨Z1165,(R (R Z5269 u79 79) u96 96),Z1165,Z1165⟩,⟨(R Z1992 u70 70),(R Z6306 u82 82),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2787,(R Z7003 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),(R Z4476 u96 96),(R (R Z7681 u88 88) u128 128),(R u65 Z440 65)⟩,⟨(R u26 Z1326 26),(R Z5408 u112 112),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6560,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2916,(R Z7195 u82 82),Z2916,Z2916⟩⟩,⟨⟨(R u16 Z783 16),(R Z4824 u126 126),(R Z7781 u128 128),(R u16 Z783 16)⟩,⟨Z1575,(R (R Z5670 u96 96) u126 126),Z1575,Z1575⟩,⟨(R u109 Z2317 109),Z6800,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3258 u128 128),(R Z7419 u82 82),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3606,Z7517,(R u65 Z63 65)⟩,⟨(R (R Z1090 u81 81) u93 93),Z5023,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1864,(R Z5843 u112 112),Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R (R Z6943 u70 70) u82 82),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z308,Z3861,(R Z7631 u128 128),Z308⟩,⟨(R Z1197 u88 88),(R Z5288 u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2038,Z6350,Z2038,Z2038⟩,⟨Z2821,(R Z7029 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R Z4604 u112 112),Z7703,(R u78 Z503 78)⟩,⟨Z1391,(R Z5465 u96 96),Z1391,Z1391⟩,⟨(R u43 Z2213 43),(R Z6628 u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),(R Z7228 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z906,(R (R Z4863 u96 96) u112 112),(R Z7811 u128 128),Z906⟩,⟨Z1591,(R (R (R Z5715 u93 93) u96 96) u126 126),Z1591,Z1591⟩,⟨(R u45 Z2334 45),(R Z6827 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3317,(R Z7436 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3675,Z7544,Z139⟩,⟨Z1107,(R Z5202 u79 79),Z1107,Z1107⟩,⟨Z1886,(R Z5972 u82 82),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z6962 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z349,(R Z3984 u79 79),(R Z7649 u88 88),Z349⟩,⟨Z1223,(R (R Z5312 u79 79) u126 126),Z1223,Z1223⟩,⟨Z2058,Z6430,Z2058,Z2058⟩,⟨Z2841,(R Z7109 u88 88),Z2841,Z2841⟩⟩,⟨⟨(R u16 Z582 16),(R Z4741 u96 96),Z7728,(R u16 Z582 16)⟩,⟨(R u26 Z1414 26),(R Z5494 u112 112),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u107 Z2234 107),(R Z6721 u70 70),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 Z3094 124),Z7255,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z980,(R Z4897 u112 112),(R Z7836 u128 128),Z980⟩,⟨(R u16 Z1639 16),(R Z5753 u96 96),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2493 49),Z6854,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3375,(R (R Z7452 u82 82) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z178,Z3735,(R Z7571 u88 88),Z178⟩,⟨Z1148,(R (R Z5247 u79 79) u93 93),Z1148,Z1148⟩,⟨Z1950,(R Z6076 u70 70),Z1950,Z1950⟩,⟨Z2754,(R (R Z6980 u70 70) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z366,(R Z4220 u79 79),(R Z7665 u88 88),Z366⟩,⟨(R u26 Z1310 26),(R Z5372 u93 93),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2082,(R Z6484 u88 88),Z2082,Z2082⟩,⟨Z2859,(R Z7144 u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u45 Z631 45),(R Z4783 u79 79),Z7754,(R u45 Z631 45)⟩,⟨Z1489,(R (R Z5549 u96 96) u126 126),Z1489,Z1489⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6780 u82 82),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3169,(R (R Z7399 u82 82) u88 88),Z3169,Z3169⟩⟩,⟨⟨Z997,(R Z4936 u79 79),Z997,Z997⟩,⟨Z1768,(R (R Z5772 u96 96) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2524 49),Z6876,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R (R Z7473 u82 82) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3569,(R Z7503 u88 88),(R u65 Z32 65)⟩,⟨(R Z1040 u88 88),(R (R Z5002 u93 93) u96 96),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u107 Z1830 107),(R Z5810 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),(R Z6915 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3814,(R Z7604 u128 128),(R u65 Z233 65)⟩,⟨Z1185,(R (R Z5273 u79 79) u96 96),Z1185,Z1185⟩,⟨Z1996,(R Z6316 u82 82),Z1996,Z1996⟩,⟨Z2801,(R (R Z7008 u70 70) u128 128),Z2801,Z2801⟩⟩,⟨⟨Z455,(R (R Z4536 u93 93) u112 112),(R (R Z7686 u88 88) u128 128),Z455⟩,⟨(R u26 Z1330 26),Z5414,(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2177,Z6582,Z2177,Z2177⟩,⟨(R u113 Z2930 113),(R Z7200 u82 82),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u16 Z787 16),Z4842,(R Z7790 u128 128),(R u16 Z787 16)⟩,⟨Z1579,(R Z5688 u112 112),Z1579,Z1579⟩,⟨(R u109 Z2321 109),Z6810,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z7424 u82 82) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z7524,(R u1 Z89 1)⟩,⟨Z1095,(R Z5042 u112 112),Z1095,Z1095⟩,⟨Z1870,Z5849,Z1870,Z1870⟩,⟨(R u124 Z2663 124),(R Z6948 u70 70),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z322,Z3874,(R Z7635 u88 88),Z322⟩,⟨Z1206,(R (R Z5293 u79 79) u112 112),Z1206,Z1206⟩,⟨Z2046,Z6372,Z2046,Z2046⟩,⟨Z2828,(R (R Z7036 u70 70) u128 128),Z2828,Z2828⟩⟩,⟨⟨(R u43 Z522 43),(R Z4656 u112 112),Z7708,(R u43 Z522 43)⟩,⟨Z1397,(R Z5469 u96 96),Z1397,Z1397⟩,⟨(R u43 Z2218 43),(R Z6672 u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7237 u88 88) u128 128),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z945,Z4868,(R Z7816 u128 128),Z945⟩,⟨(R (R (R Z1619 u79 79) u93 93) u96 96),(R Z5725 u93 93),(R (R (R Z1619 u79 79) u93 93) u96 96),(R (R (R Z1619 u79 79) u93 93) u96 96)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6834,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3321,(R Z7440 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z160,Z3684,Z7552,Z160⟩,⟨Z1111,(R Z5207 u79 79),Z1111,Z1111⟩,⟨Z1890,Z5992,Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6967 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,(R Z4080 u93 93),(R Z7653 u88 88),Z353⟩,⟨Z1254,(R Z5329 u93 93),Z1254,Z1254⟩,⟨Z2062,(R Z6446 u128 128),Z2062,Z2062⟩,⟨Z2845,(R Z7114 u88 88),Z2845,Z2845⟩⟩,⟨⟨Z599,(R Z4769 u79 79),Z7733,Z599⟩,⟨(R u26 Z1424 26),(R Z5504 u126 126),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u107 Z2238 107),(R Z6725 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7263,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z984 u81 81),(R Z4921 u79 79),(R Z7842 u128 128),(R Z984 u81 81)⟩,⟨(R u16 Z1644 16),(R Z5757 u96 96),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2507 113),Z6858,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3384,(R Z7456 u82 82),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z184,Z3758,(R (R Z7577 u88 88) u128 128),Z184⟩,⟨Z1152,(R (R Z5256 u79 79) u126 126),Z1152,Z1152⟩,⟨Z1962,Z6140,Z1962,Z1962⟩,⟨Z2763,(R Z6986 u70 70),Z2763,Z2763⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4236 u79 79) u112 112),(R Z7669 u88 88),(R u16 Z370 16)⟩,⟨(R u26 Z1314 26),(R Z5376 u96 96),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2091,Z6504,Z2091,Z2091⟩,⟨Z2866,(R Z7157 u128 128),Z2866,Z2866⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4791,Z7760,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1523,(R (R Z5579 u112 112) u126 126),Z1523,Z1523⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6784 u82 82),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3182,(R Z7403 u82 82),Z3182,Z3182⟩⟩,⟨⟨Z1001,Z4946,Z1001,Z1001⟩,⟨Z1772,(R (R Z5777 u96 96) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2528 49),(R Z6883 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R (R Z7478 u82 82) u128 128),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3521,(R Z7486 u82 82),(R u1 Z12 1)⟩,⟨Z1006,Z4967,Z1006,Z1006⟩,⟨Z1780,(R (R Z5784 u96 96) u126 126),Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z6891 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z189,Z3763,Z7583,Z189⟩,⟨Z1157,(R (R Z5261 u79 79) u93 93),Z1157,Z1157⟩,⟨Z1972,Z6204,Z1972,Z1972⟩,⟨Z2776,(R Z6993 u70 70),Z2776,Z2776⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4332 u96 96),(R Z7674 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1319 26),Z5382,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R Z2100 u112 112),Z6526,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2887 u128 128),(R Z7188 u82 82),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4803 u96 96),Z7769,(R (R u78 Z720 78) u80 80)⟩,⟨(R u26 Z1532 26),(R (R Z5658 u93 93) u112 112),(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u45 Z2310 45),(R Z6790 u82 82),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3232,(R Z7412 u82 82),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7509 u88 88),(R u1 Z39 1)⟩,⟨Z1064,(R Z5013 u96 96),Z1064,Z1064⟩,⟨Z1850,Z5822,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R Z6936 u70 70) u82 82),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3825,(R Z7617 u128 128),(R Z268 u14 14)⟩,⟨Z1190,(R Z5279 u79 79),Z1190,Z1190⟩,⟨Z2020,(R Z6330 u82 82),Z2020,Z2020⟩,⟨Z2812,(R (R Z7015 u70 70) u128 128),Z2812,Z2812⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4569 u96 96) u112 112),Z7692,(R Z481 u14 14)⟩,⟨Z1382,(R Z5444 u96 96),Z1382,Z1382⟩,⟨Z2201,Z6602,Z2201,Z2201⟩,⟨(R u26 Z2965 26),Z7207,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4854 u93 93) u112 112),Z7798,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1584,(R Z5707 u126 126),Z1584,Z1584⟩,⟨(R u109 Z2326 109),(R Z6819 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3273,(R (R Z7429 u82 82) u88 88),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3641,Z7532,(R u65 Z117 65)⟩,⟨Z1100,(R Z5050 u112 112),Z1100,Z1100⟩,⟨Z1878,(R Z5862 u126 126),Z1878,Z1878⟩,⟨(R u124 Z2672 124),(R Z6954 u70 70),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z332,Z3880,(R Z7641 u88 88),Z332⟩,⟨Z1211,(R Z5299 u79 79),Z1211,Z1211⟩,⟨Z2051,(R Z6402 u88 88),Z2051,Z2051⟩,⟨Z2834,(R Z7072 u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4704 u112 112) u126 126),(R Z7717 u128 128),(R u107 Z548 107)⟩,⟨Z1407,(R Z5476 u112 112),Z1407,Z1407⟩,⟨(R u107 Z2226 107),(R Z6708 u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3044 107),Z7244,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z960,(R Z4878 u112 112),(R Z7826 u128 128),Z960⟩,⟨Z1627,(R Z5737 u93 93),Z1627,Z1627⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6842,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,(R Z7445 u82 82),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z167,Z3710,(R Z7560 u128 128),Z167⟩,⟨Z1130,(R (R Z5220 u79 79) u126 126),Z1130,Z1130⟩,⟨(R u109 Z1925 109),Z6010,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2734,(R (R Z6973 u70 70) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z358 16),(R Z4116 u126 126),(R Z7658 u88 88),(R u16 Z358 16)⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),(R Z5338 u126 126),(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2067,(R Z6460 u88 88),Z2067,Z2067⟩,⟨Z2851,Z7131,Z2851,Z2851⟩⟩,⟨⟨(R Z612 u80 80),(R Z4775 u79 79),Z7741,(R Z612 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5532 u93 93) u96 96),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2243 43),Z6739,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3108 45),(R Z7271 u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z990,(R Z4928 u79 79),(R Z7848 u128 128),Z990⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5763 u96 96) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2513 113),Z6867,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3460,(R Z7462 u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,Z7490,(R u65 Z21 65)⟩,⟨Z1023,(R Z4974 u112 112),Z1023,Z1023⟩,⟨(R u43 Z1789 43),(R Z5791 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6898 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z193,Z3793,Z7590,Z193⟩,⟨Z1161,(R (R (R Z5266 u79 79) u93 93) u126 126),Z1161,Z1161⟩,⟨Z1983,(R Z6300 u82 82),Z1983,Z1983⟩,⟨(R Z2784 u126 126),(R (R Z7000 u70 70) u128 128),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z406,(R Z4364 u126 126),(R Z7678 u88 88),Z406⟩,⟨(R u26 Z1323 26),Z5399,(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6540,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7192 u82 82),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4816 u96 96),(R Z7775 u128 128),(R u16 Z732 16)⟩,⟨Z1572,(R Z5666 u96 96),Z1572,Z1572⟩,⟨(R u109 Z2314 109),Z6796,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R Z7416 u82 82),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,Z7514,(R u1 Z43 1)⟩,⟨Z1072,(R Z5017 u96 96),Z1072,Z1072⟩,⟨Z1859,(R Z5831 u112 112),Z1859,Z1859⟩,⟨Z2647,(R (R Z6940 u70 70) u82 82),Z2647,Z2647⟩⟩,⟨⟨(R Z272 u14 14),Z3831,Z7625,(R Z272 u14 14)⟩,⟨Z1194,(R Z5285 u79 79),Z1194,Z1194⟩,⟨Z2028,(R Z6342 u82 82),Z2028,Z2028⟩,⟨Z2818,(R Z7022 u70 70),Z2818,Z2818⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4584 u96 96) u126 126),Z7697,(R u78 Z496 78)⟩,⟨Z1388,(R (R Z5459 u93 93) u112 112),Z1388,Z1388⟩,⟨Z2205,Z6616,Z2205,Z2205⟩,⟨(R (R Z2997 u90 90) u126 126),Z7222,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R u26 Z894 26),(R Z4860 u96 96),(R Z7807 u128 128),(R u26 Z894 26)⟩,⟨Z1588,(R (R Z5711 u93 93) u96 96),Z1588,Z1588⟩,⟨(R u45 Z2330 45),(R Z6823 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3280,(R (R (R Z7433 u82 82) u88 88) u128 128),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R Z7538 u128 128),(R u65 Z127 65)⟩,⟨Z1104,(R Z5196 u79 79),Z1104,Z1104⟩,⟨Z1882,(R Z5871 u126 126),Z1882,Z1882⟩,⟨(R u49 Z2686 49),(R (R Z6959 u70 70) u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z345,Z3884,(R Z7645 u88 88),Z345⟩,⟨Z1220,(R (R Z5306 u79 79) u112 112),Z1220,Z1220⟩,⟨Z2055,Z6420,Z2055,Z2055⟩,⟨Z2838,Z7086,Z2838,Z2838⟩⟩,⟨⟨Z565,(R Z4734 u79 79),(R Z7722 u128 128),Z565⟩,⟨Z1411,Z5484,Z1411,Z1411⟩,⟨(R u107 Z2230 107),(R (R Z6716 u70 70) u82 82),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3087 124),Z7249,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z971,(R Z4889 u112 112),Z7833,Z971⟩,⟨Z1634,(R (R Z5746 u93 93) u112 112),Z1634,Z1634⟩,⟨Z2456,Z6849,Z2456,Z2456⟩,⟨Z3357,(R Z7449 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z175,Z3719,(R Z7568 u88 88),Z175⟩,⟨(R (R Z1145 u70 70) u88 88),(R (R Z5230 u79 79) u112 112),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z1939,(R Z6050 u70 70),Z1939,Z1939⟩,⟨Z2749,(R (R Z6977 u70 70) u88 88),Z2749,Z2749⟩⟩,⟨⟨Z363,(R Z4208 u79 79),(R Z7662 u88 88),Z363⟩,⟨(R (R Z1306 u81 81) u93 93),Z5362,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2078,(R Z6472 u88 88),Z2078,Z2078⟩,⟨Z2856,Z7139,Z2856,Z2856⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4779 u79 79) u112 112),Z7748,(R Z616 u80 80)⟩,⟨Z1477,(R Z5543 u96 96),Z1477,Z1477⟩,⟨(R u43 Z2249 43),(R Z6752 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),(R Z7282 u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z994,(R (R Z4932 u79 79) u112 112),Z994,Z994⟩,⟨Z1749,(R Z5768 u96 96),Z1749,Z1749⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6871,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3467,(R (R Z7467 u82 82) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R Z7500 u128 128),(R u65 Z27 65)⟩,⟨(R (R Z1036 u82 82) u88 88),(R Z4992 u96 96),(R (R Z1036 u82 82) u88 88),(R (R Z1036 u82 82) u88 88)⟩,⟨(R u107 Z1819 107),(R Z5802 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6909 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R Z7596 u128 128),(R u1 Z206 1)⟩,⟨Z1166,(R (R Z5270 u79 79) u96 96),Z1166,Z1166⟩,⟨(R Z1993 u70 70),(R Z6310 u82 82),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2795,(R Z7004 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z443 65),(R Z4496 u112 112),(R Z7682 u88 88),(R u65 Z443 65)⟩,⟨(R u26 Z1327 26),(R (R Z5410 u112 112) u126 126),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2155,Z6562,Z2155,Z2155⟩,⟨(R u113 Z2921 113),(R Z7196 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u16 Z784 16),Z4825,Z7782,(R u16 Z784 16)⟩,⟨Z1576,(R Z5671 u96 96),Z1576,Z1576⟩,⟨(R u109 Z2318 109),Z6801,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3260 u128 128),(R Z7421 u82 82),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,Z7519,(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),(R Z5024 u112 112),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1866,(R (R Z5845 u112 112) u126 126),Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R (R Z6944 u70 70) u82 82),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z309,Z3866,(R Z7632 u128 128),Z309⟩,⟨(R Z1198 u88 88),(R (R Z5290 u79 79) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,(R Z6356 u88 88),Z2041,Z2041⟩,⟨Z2822,(R (R Z7030 u70 70) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z509 u90 90),(R Z4632 u112 112),(R Z7704 u128 128),(R Z509 u90 90)⟩,⟨Z1392,(R Z5466 u96 96),Z1392,Z1392⟩,⟨(R u43 Z2214 43),(R Z6652 u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3019 43),(R Z7232 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z936,(R Z4864 u96 96),Z7812,Z936⟩,⟨Z1592,(R (R Z5716 u93 93) u96 96),Z1592,Z1592⟩,⟨(R u45 Z2335 45),(R (R Z6828 u88 88) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3318,(R Z7437 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3677,(R Z7545 u128 128),Z141⟩,⟨Z1108,(R (R Z5203 u79 79) u112 112),Z1108,Z1108⟩,⟨Z1887,Z5976,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z6964 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z350 u79 79),(R Z4012 u96 96),(R Z7650 u88 88),(R Z350 u79 79)⟩,⟨Z1224,(R Z5317 u96 96),Z1224,Z1224⟩,⟨Z2059,Z6434,Z2059,Z2059⟩,⟨Z2842,(R Z7110 u88 88),Z2842,Z2842⟩⟩,⟨⟨Z589,(R Z4746 u112 112),Z7730,Z589⟩,⟨(R u26 Z1415 26),(R Z5499 u112 112),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u107 Z2235 107),(R Z6722 u70 70),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3098 124),(R Z7256 u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z981,(R Z4899 u126 126),Z7837,Z981⟩,⟨(R u16 Z1641 16),(R Z5754 u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2495 49),(R Z6855 u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3378,(R Z7453 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z179,Z3738,(R Z7573 u88 88),Z179⟩,⟨Z1149,(R (R Z5248 u79 79) u96 96),Z1149,Z1149⟩,⟨Z1955,(R (R Z6100 u70 70) u128 128),Z1955,Z1955⟩,⟨Z2757,(R (R (R Z6981 u70 70) u88 88) u128 128),Z2757,Z2757⟩⟩,⟨⟨(R u16 Z367 16),(R Z4224 u79 79),(R (R Z7666 u88 88) u128 128),(R u16 Z367 16)⟩,⟨(R u26 Z1311 26),(R Z5373 u96 96),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2085,(R (R Z6492 u88 88) u128 128),Z2085,Z2085⟩,⟨Z2860,Z7145,Z2860,Z2860⟩⟩,⟨⟨(R u45 Z633 45),Z4785,Z7756,(R u45 Z633 45)⟩,⟨Z1490,(R Z5550 u96 96),Z1490,Z1490⟩,⟨(R u107 Z2272 107),(R (R Z6781 u82 82) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3179,(R Z7400 u82 82),Z3179,Z3179⟩⟩,⟨⟨Z998,Z4938,Z998,Z998⟩,⟨Z1769,(R Z5773 u96 96),Z1769,Z1769⟩,⟨(R u49 Z2525 49),(R Z6877 u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R Z7474 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3570,(R Z7504 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z1041 u82 82) u88 88),(R Z5006 u93 93),(R (R Z1041 u82 82) u88 88),(R (R Z1041 u82 82) u88 88)⟩,⟨Z1833,(R Z5816 u126 126),Z1833,Z1833⟩,⟨(R u113 Z2605 113),(R (R Z6932 u70 70) u82 82),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3816,Z7607,(R u65 Z237 65)⟩,⟨Z1186,(R (R (R Z5275 u79 79) u96 96) u126 126),Z1186,Z1186⟩,⟨Z2006,(R Z6318 u82 82),Z2006,Z2006⟩,⟨Z2804,(R Z7009 u70 70),Z2804,Z2804⟩⟩,⟨⟨Z459,(R Z4556 u96 96),(R (R Z7687 u88 88) u128 128),Z459⟩,⟨(R u26 Z1333 26),(R Z5417 u126 126),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨Z2178,Z6584,Z2178,Z2178⟩,⟨(R u113 Z2934 113),(R (R Z7201 u82 82) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z794 16),(R Z4844 u112 112),(R Z7793 u128 128),(R u16 Z794 16)⟩,⟨Z1580,(R Z5693 u112 112),Z1580,Z1580⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3266,(R (R Z7425 u82 82) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,Z7525,(R u1 Z91 1)⟩,⟨Z1096,Z5043,Z1096,Z1096⟩,⟨Z1873,(R Z5853 u112 112),Z1873,Z1873⟩,⟨(R u124 Z2665 124),(R Z6949 u70 70),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z323,Z3875,(R Z7636 u88 88),Z323⟩,⟨Z1207,(R Z5294 u79 79),Z1207,Z1207⟩,⟨Z2047,Z6376,Z2047,Z2047⟩,⟨Z2830,Z7043,Z2830,Z2830⟩⟩,⟨⟨(R u43 Z531 43),(R Z4676 u112 112),Z7709,(R u43 Z531 43)⟩,⟨Z1398,(R (R Z5471 u96 96) u126 126),Z1398,Z1398⟩,⟨(R u43 Z2222 43),Z6682,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7238,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z953,Z4869,(R Z7817 u128 128),Z953⟩,⟨(R (R Z1620 u93 93) u96 96),(R (R Z5727 u93 93) u112 112),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6837,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3322,(R Z7441 u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z161,Z3686,Z7555,Z161⟩,⟨Z1112,(R (R Z5211 u79 79) u93 93),Z1112,Z1112⟩,⟨(R u45 Z1892 45),Z5996,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z6969 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,(R Z4084 u96 96),(R Z7654 u88 88),Z354⟩,⟨(R u26 Z1255 26),(R Z5330 u96 96),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2063,(R Z6448 u128 128),Z2063,Z2063⟩,⟨Z2846,(R Z7116 u88 88),Z2846,Z2846⟩⟩,⟨⟨Z605,(R Z4770 u79 79),Z7734,Z605⟩,⟨(R u26 Z1425 26),(R Z5508 u126 126),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u107 Z2239 107),(R Z6729 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3102 124),(R Z7264 u128 128),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z985 u81 81),(R Z4922 u79 79),Z7843,(R Z985 u81 81)⟩,⟨(R u16 Z1645 16),(R (R Z5759 u96 96) u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2508 113),Z6860,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3388,(R Z7457 u82 82),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z185,Z3759,Z7578,Z185⟩,⟨Z1153,(R Z5257 u79 79),Z1153,Z1153⟩,⟨Z1964,Z6144,Z1964,Z1964⟩,⟨Z2764,(R Z6987 u70 70),Z2764,Z2764⟩⟩,⟨⟨(R u16 Z371 16),(R Z4240 u79 79),(R Z7670 u88 88),(R u16 Z371 16)⟩,⟨(R u26 Z1315 26),(R (R Z5377 u96 96) u112 112),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2094,Z6510,Z2094,Z2094⟩,⟨Z2867,Z7161,Z2867,Z2867⟩⟩,⟨⟨(R u78 Z703 78),Z4792,Z7761,(R u78 Z703 78)⟩,⟨(R u26 Z1524 26),(R Z5580 u112 112),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 Z2299 45),(R Z6785 u82 82),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3183,(R Z7405 u82 82),Z3183,Z3183⟩⟩,⟨⟨Z1002,(R Z4947 u112 112),Z1002,Z1002⟩,⟨Z1774,(R Z5778 u96 96),Z1774,Z1774⟩,⟨(R u49 Z2529 49),(R (R Z6886 u70 70) u82 82),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R Z7480 u82 82),Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34441 ok34441)
