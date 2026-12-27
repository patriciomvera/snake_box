import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s23667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597516) (lf 57349) (lf 57349)) (node (lf 8633913990596238000266) (lf 102265185058846) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 9076798002143725928598) (lf 103365905481776) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 17114833147)) (node (node (lf 1006739467) (lf 711647907975233552) (lf 1006739467) (lf 1006739467)) (node (lf 12685041829) (lf 12482773050) (lf 12685041829) (lf 12685041829)) (node (lf 876647) (lf 130854635290686) (lf 876647) (lf 876647)) (lf 3408153)) (node (node (lf 79724190736521) (lf 139646432673816) (lf 79724190736521) (lf 79724190736521)) (node (lf 117111478853765) (lf 1135009369001230394) (lf 117111478853765) (lf 117111478853765)) (lf 1925227) (lf 3539285)) (node (node (lf 12550627475) (lf 11543085084) (lf 12550627475) (lf 12550627475)) (node (lf 1712209) (lf 846754804398145544) (lf 1712209) (lf 1712209)) (lf 62129856913457) (lf 13087408144))) (node (node (node (lf 1597587) (lf 17046683715) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1080950779504230430) (lf 130304007577771) (lf 130304007577771)) (node (lf 1007643) (lf 16375873652) (lf 1007643) (lf 1007643)) (lf 1139548161054703836)) (node (node (lf 24740957921293) (lf 9371657637358869921808) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819259559) (lf 16912449600) (lf 12819259559) (lf 12819259559)) (lf 7315726437) (lf 3178789)) (node (node (lf 97317584773257) (lf 1638424) (lf 97317584773257) (lf 97317584773257)) (node (lf 119311039013061) (lf 1008922871206674496) (lf 119311039013061) (lf 119311039013061)) (lf 1941613) (lf 3260771)) (node (node (lf 105014166282383) (lf 16107044892) (lf 105014166282383) (lf 105014166282383)) (node (lf 132506252353743) (lf 104462731952136) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856689) (lf 123156241842200))) (node (node (node (lf 10000375941) (lf 139651063988288) (lf 10000375941) (lf 10000375941)) (node (lf 1450033) (lf 16912449576) (lf 1450033) (lf 1450033)) (node (lf 6241820749) (lf 96768163708966) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 94567463469188) (lf 131951059927056) (lf 94567463469188) (lf 94567463469188)) (node (lf 9224227823600260169882) (lf 116562057658446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16443547845) (lf 3244337)) (node (node (lf 46731190509573) (lf 113254932676632) (lf 46731190509573) (lf 46731190509573)) (node (lf 5302231115) (lf 1080987069293920352) (lf 5302231115) (lf 5302231115)) (lf 132507057823917) (lf 3408241)) (node (node (lf 1368227) (lf 131948912050204) (lf 1368227) (lf 1368227)) (node (lf 1990867) (lf 8707601870102859120652) (lf 1990867) (lf 1990867)) (lf 66528306045013) (lf 116559171977244))) (node (node (node (lf 13356032135) (lf 1080987068958376032) (lf 13356032135) (lf 13356032135)) (node (lf 11879678096) (lf 1144046255204073512) (lf 11879678096) (lf 11879678096)) (node (lf 2089183) (lf 114361021104176) (lf 2089183) (lf 2089183)) (lf 3244301)) (node (node (lf 927828394321764486) (lf 1080973871396290576) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 175926223028272) (lf 16912449656) (lf 175926223028272) (lf 175926223028272)) (lf 15503777959) (lf 3178821)) (node (node (lf 1237127) (lf 1144046255204073496) (lf 1237127) (lf 1237127)) (node (lf 100344827939107644646129676) (lf 14161313828) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140203907735783) (lf 3391869)) (node (node (lf 57727649128487) (lf 139646433067036) (lf 57727649128487) (lf 57727649128487)) (node (lf 974931) (lf 130851279847436) (lf 974931) (lf 974931)) (lf 17114783987) (lf 86869471944734)))) (node (node (node (node (lf 1106053) (lf 16107044899) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 116558836432926) (lf 26941055131661) (lf 26941055131661)) (node (lf 8120967257) (lf 11812470832) (lf 8120967257) (lf 8120967257)) (lf 17114816755)) (node (node (lf 9597722763) (lf 837748699420655632) (lf 9597722763) (lf 9597722763)) (node (lf 1351829) (lf 123157785346106) (lf 1351829) (lf 1351829)) (node (lf 1925349) (lf 8781713142954398154832) (lf 1925349) (lf 1925349)) (lf 3375389)) (node (node (lf 88520417992841) (lf 109961766223896) (lf 88520417992841) (lf 88520417992841)) (node (lf 1026937276495052932) (lf 13422755904) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7449960491) (lf 3490139)) (node (node (lf 10478164980977407000588) (lf 927836086473162780) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 62128917192783) (lf 846766899026231304) (lf 62128917192783) (lf 62128917192783)) (lf 62129722499121) (lf 1135014318145765392))) (node (node (node (lf 2483101701) (lf 954870335869190202) (lf 2483101701) (lf 2483101701)) (node (lf 103915728511141) (lf 1008893186003435550) (lf 103915728511141) (lf 103915728511141)) (node (lf 1810587) (lf 91270471270436) (lf 1810587) (lf 1810587)) (lf 9335178535360133824700)) (node (node (lf 80999653353768227677749252) (lf 79169937801232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11585104751532957909018) (lf 15034024032) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7315693637) (lf 3326245)) (node (node (lf 6493974569610265067656) (lf 15033171992) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 119310502109321) (lf 1080987063388209216) (lf 119310502109321) (lf 119310502109321)) (lf 68727060930637) (lf 3211625)) (node (node (lf 8191210140627843072142) (lf 102258876825628) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 123709085524113) (lf 6493893502061884063756) (lf 123709085524113) (lf 123709085524113)) (lf 1085498367919587504) (lf 138551552344088))) (node (node (node (lf 13221666949) (lf 131954818703472) (lf 13221666949) (lf 13221666949)) (node (lf 62126769446957) (lf 1144016568389681192) (lf 62126769446957) (lf 62126769446957)) (node (lf 6241755165) (lf 846773498377797674) (lf 6241755165) (lf 6241755165)) (lf 3293443)) (node (node (lf 43432789811215) (lf 837748699823554576) (lf 43432789811215) (lf 43432789811215)) (node (lf 16980091053) (lf 123159530176596) (lf 16980091053) (lf 16980091053)) (lf 1892455) (lf 3277107)) (node (node (lf 14295408773) (lf 138546787123224) (lf 14295408773) (lf 14295408773)) (node (lf 1053955576127045770) (lf 1008922872817385556) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1080994218402152620) (lf 3228021)) (node (node (lf 88255274378863047984037892) (lf 13422395420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 102762974726248130400632900) (lf 8707628891700623392780) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443662549) (lf 13087211548))) (node (node (node (lf 13745036271621) (lf 1144037463741677664) (lf 13745036271621) (lf 13745036271621)) (node (lf 131953275011216) (lf 11543347244) (lf 131953275011216) (lf 131953275011216)) (node (lf 1585320401457348696) (lf 8781713125362212110384) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211535)) (node (node (lf 26939175854093) (lf 1080943083460100112) (lf 26939175854093) (lf 26939175854093)) (node (lf 175926223028272) (lf 102259682181178) (lf 175926223028272) (lf 175926223028272)) (lf 66528037642281) (lf 3342661)) (node (node (lf 1261056275853246472) (lf 86865713807388) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 100948774286038799349235726) (lf 1540179) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140203773452495) (lf 3506557)) (node (node (lf 57727112224777) (lf 1144030862041055260) (lf 57727112224777) (lf 57727112224777)) (node (lf 974871) (lf 96766553096206) (lf 974871) (lf 974871)) (lf 2023655) (lf 1144021518340046878)))) (node (node (node (node (lf 1597573) (lf 1335416) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 138549069316126) (lf 59926403964941) (lf 59926403964941)) (node (lf 14564368585) (lf 1540256) (lf 14564368585) (lf 14564368585)) (lf 16846250171)) (node (node (lf 11476787339) (lf 927820693310242832) (lf 11476787339) (lf 11476787339)) (node (lf 16443023509) (lf 139650460008506) (lf 16443023509) (lf 16443023509)) (lf 1925351) (lf 3490077)) (node (node (lf 114909770817679) (lf 1144001175226662936) (lf 114909770817679) (lf 114909770817679)) (node (lf 15503843527) (lf 123151745384512) (lf 15503843527) (lf 15503843527)) (lf 16846266603) (lf 3408225)) (node (node (lf 1302559) (lf 1144008871808172060) (lf 1302559) (lf 1302559)) (node (lf 53331750395921) (lf 846767998537875464) (lf 53331750395921) (lf 53331750395921)) (lf 13577312605488510795824) (lf 107212987154456))) (node (node (node (lf 4630618117) (lf 1135014320964337722) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577741) (lf 12482723880) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663131) (lf 846773497975144484) (lf 1663131) (lf 1663131)) (lf 14093884496544902398014)) (node (node (lf 81000834017453136196747268) (lf 6862963493724590800912) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 105016045559963) (lf 17047289982) (lf 105016045559963) (lf 105016045559963)) (lf 6778560549) (lf 3326247)) (node (node (lf 12013707411) (lf 17046683672) (lf 12013707411) (lf 12013707411)) (node (lf 128107132035209) (lf 1144046255204073536) (lf 128107132035209) (lf 128107132035209)) (lf 68726792233005) (lf 3178861)) (node (node (lf 15033704606) (lf 1008908577555300380) (lf 15033704606) (lf 15033704606)) (node (lf 1008921229322158224) (lf 81373255860236) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 1085497268139327664) (lf 1335324))) (node (node (node (lf 1006706695) (lf 131954482479180) (lf 1006706695) (lf 1006706695)) (node (lf 62125695639569) (lf 139646432968744) (lf 62125695639569) (lf 62125695639569)) (node (lf 16980353237) (lf 12617859114) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 113809185431691) (lf 9371783738148436525072) (lf 113809185431691) (lf 113809185431691)) (node (lf 69823350956091) (lf 139652204838996) (lf 69823350956091) (lf 69823350956091)) (lf 16040927463) (lf 3350935)) (node (node (lf 2080579607) (lf 139646433067032) (lf 2080579607) (lf 2080579607)) (node (lf 59928551710733) (lf 116011094343692) (lf 59928551710733) (lf 59928551710733)) (lf 1957999) (lf 3408249)) (node (node (lf 15369347237) (lf 13422755868) (lf 15369347237) (lf 15369347237)) (node (lf 9003002018649834406084) (lf 96766418878476) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443547861) (lf 10603487262))) (node (node (node (lf 9740061028098951421956) (lf 139651063988344) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11289920815357025861650) (lf 131952938975276) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709622460577) (lf 12617924658) (lf 123709622460577) (lf 123709622460577)) (lf 3375377)) (node (node (lf 44533509398543) (lf 102258473926680) (lf 44533509398543) (lf 44533509398543)) (node (lf 614467) (lf 102262634971194) (lf 614467) (lf 614467)) (lf 132506789404873) (lf 3359055)) (node (node (lf 1946378251) (lf 1144001175226662940) (lf 1946378251) (lf 1946378251)) (node (lf 131405666967695) (lf 1099000917376532542) (lf 131405666967695) (lf 131405666967695)) (lf 1144046262788374734) (lf 3408255)) (node (node (lf 10994736873683535806474) (lf 1144046255204073500) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2023641) (lf 10738630676) (lf 2023641) (lf 2023641)) (lf 1693419988264484952) (lf 107213927055404)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 8855274911780210950174) (lf 59926403915789) (lf 59926403915789)) (node (lf 761883) (lf 1071984265401319528) (lf 761883) (lf 761883)) (lf 1711436586065690716)) (node (node (lf 7453250302387237781643) (lf 1143993478645252112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564823) (lf 14227767360) (lf 1564823) (lf 1564823)) (lf 1925315) (lf 3440927)) (node (node (lf 114908697043081) (lf 1008900880973791256) (lf 114908697043081) (lf 114908697043081)) (node (lf 128106595147973) (lf 139646433067072) (lf 128106595147973) (lf 128106595147973)) (lf 16040943819) (lf 3514795)) (node (node (lf 10551960982613777367054) (lf 622620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12396716473473078755344) (lf 8560081958509419560968) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 132507192074449) (lf 107214866432024))) (node (node (node (lf 9463472261) (lf 123156241842240) (lf 9463472261) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 14227767336) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6510321749) (lf 1044938478649671716) (lf 6510321749) (lf 6510321749)) (lf 1148555360443547838)) (node (node (lf 774698310208405636) (lf 13422952464) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224227824150620029098) (lf 16107044940) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 15638241445) (lf 3309867)) (node (node (lf 46731190509587) (lf 1080966172666970136) (lf 46731190509587) (lf 46731190509587)) (node (lf 8560226109437932765320) (lf 113263120072780) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 139104396091627) (lf 3342701)) (node (node (lf 319523) (lf 13422297116) (lf 319523) (lf 319523)) (node (lf 696403) (lf 10738565132) (lf 696403) (lf 696403)) (lf 68727597867123) (lf 13423108124))) (node (node (node (lf 10134560903) (lf 1080980471888609364) (lf 10134560903) (lf 10134560903)) (node (lf 11216124826914660876304) (lf 1080987063388209192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1040479) (lf 107763951239216) (lf 1040479) (lf 1040479)) (lf 3293449)) (node (node (lf 711647915559436422) (lf 1080943082922835984) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 17114325179) (lf 139653010145376) (lf 17114325179) (lf 17114325179)) (lf 16577847527) (lf 3473729)) (node (node (lf 10671546515) (lf 1080987063388209176) (lf 10671546515) (lf 10671546515)) (node (lf 59928551661581) (lf 1310803) (lf 59928551661581) (lf 59928551661581)) (lf 13503584177088541573222) (lf 3539321)) (node (node (lf 26940786663461) (lf 116553870311452) (lf 26940786663461) (lf 26940786663461)) (node (lf 9003002017000365523092) (lf 107761535320076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523817079) (lf 109962102816798))) (node (node (node (lf 109960357789828) (lf 79169937670160) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550824083) (lf 837764093791649836) (lf 12550824083) (lf 12550824083)) (node (lf 1013431976714698912) (lf 15570796648) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3178773)) (node (node (lf 44533509398537) (lf 116553869918232) (lf 44533509398537) (lf 44533509398537)) (node (lf 1613893) (lf 1008908577555447866) (lf 1613893) (lf 1613893)) (lf 1080992019110461640) (lf 3375445)) (node (node (lf 3959676955) (lf 5100601372) (lf 3959676955) (lf 3959676955)) (node (lf 8191291231262545068174) (lf 5239505895649074839560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946281) (lf 3539327)) (node (node (lf 129205167038635) (lf 86869471985694) (lf 129205167038635) (lf 129205167038635)) (node (lf 1827015) (lf 134150351650836) (lf 1827015) (lf 1827015)) (lf 8389615723) (lf 1335360))))) (node (node (node (node (node (lf 90117) (lf 13826023502) (lf 90117) (lf 90117)) (node (lf 1053944578863022218) (lf 10603724830) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6510288981) (lf 1044931881311469616) (lf 6510288981) (lf 6510288981)) (lf 16980599027)) (node (node (lf 2885787659) (lf 79167521783824) (lf 2885787659) (lf 2885787659)) (node (lf 1548453) (lf 13423296570) (lf 1548453) (lf 1548453)) (node (lf 942187) (lf 130855037943876) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 88520417992845) (lf 10603446296) (lf 88520417992845) (lf 88520417992845)) (node (lf 1026937276696404162) (lf 113263120072768) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 7449976939) (lf 3424599)) (node (node (lf 12550627467) (lf 837764092583575580) (lf 12550627467) (lf 12550627467)) (node (lf 53331750412365) (lf 81372987424776) (lf 53331750412365) (lf 53331750412365)) (lf 62129856716849) (lf 107212047908880))) (node (node (node (lf 7158066364012550996100) (lf 17047249022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1134993975837982750) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584825608356753915930) (lf 6494001601647080685604) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1139548161054703804)) (node (node (lf 42333143965709) (lf 9664004112) (lf 42333143965709) (lf 42333143965709)) (node (lf 1107989973884518550) (lf 17046683712) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7047258181) (lf 3195173)) (node (node (lf 114909770817673) (lf 622616) (lf 114909770817673) (lf 114909770817673)) (node (lf 128107132035269) (lf 1080980466318344256) (lf 128107132035269) (lf 128107132035269)) (lf 68727060930667) (lf 3309923)) (node (node (lf 8191075032088930599054) (lf 983068) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 123709085573265) (lf 107761266884616) (lf 123709085573265) (lf 123709085573265)) (lf 132507057660081) (lf 123158389325848))) (node (node (node (lf 11074117765) (lf 13422395427) (lf 11074117765) (lf 11074117765)) (node (lf 35737416605737) (lf 17046683688) (lf 35737416605737) (lf 35737416605737)) (node (lf 8389369941) (lf 1044938478783889446) (lf 8389369941) (lf 8389369941)) (lf 3227907)) (node (node (lf 94567664820356) (lf 9664659472) (lf 94567664820356) (lf 94567664820356)) (node (lf 12685107373) (lf 123159127523406) (lf 12685107373) (lf 12685107373)) (lf 16443547813) (lf 3309873)) (node (node (lf 10182981044251920580612) (lf 116553870213144) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5167996939) (lf 1144046255204073548) (lf 5167996939) (lf 5167996939)) (lf 139104396091565) (lf 3457393)) (node (node (lf 1400995) (lf 8053587996) (lf 1400995) (lf 1400995)) (node (lf 1728659) (lf 90169349013516) (lf 1728659) (lf 1728659)) (lf 13724936101522781798484) (lf 116561319460892))) (node (node (node (lf 1122313) (lf 123158389522528) (lf 1122313) (lf 1122313)) (node (lf 16107577516) (lf 102266124582956) (lf 16107577516) (lf 16107577516)) (node (lf 1826975) (lf 8707908134668730171440) (lf 1826975) (lf 1826975)) (lf 3293453)) (node (node (lf 927828394254614662) (lf 1144024266179592208) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 175926223028272) (lf 17046683768) (lf 175926223028272) (lf 175926223028272)) (lf 1908841) (lf 3195205)) (node (node (lf 1261021641035644936) (lf 138546787581976) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1695823) (lf 14966620196) (lf 1695823) (lf 1695823)) (lf 132507192058063) (lf 3416479)) (node (node (lf 57727112241161) (lf 1080977167783411740) (lf 57727112241161) (lf 57727112241161)) (node (lf 679959) (lf 134149814779916) (lf 679959) (lf 679959)) (lf 2023667) (lf 86869472206878)))) (node (node (node (node (lf 1138821) (lf 16107044931) (lf 1138821) (lf 1138821)) (node (lf 59926672416811) (lf 123155906297886) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510288921) (lf 11946688562) (lf 6510288921) (lf 6510288921)) (lf 17114816747)) (node (node (lf 10403029131) (lf 79169132396560) (lf 10403029131) (lf 10403029131)) (node (lf 2007205) (lf 131953878499386) (lf 2007205) (lf 2007205)) (node (lf 1990885) (lf 8781713156148537688168) (lf 1990885) (lf 1990885)) (lf 3391773)) (node (node (lf 97316511015049) (lf 954849988058529816) (lf 97316511015049) (lf 97316511015049)) (node (lf 13893181639) (lf 138551887888448) (lf 13893181639) (lf 13893181639)) (lf 8255266859) (lf 3539291)) (node (node (lf 1279072873654468628) (lf 954857684640038940) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 53331750412305) (lf 8560027915313891016712) (lf 53331750412305) (lf 53331750412305)) (lf 62129454063665) (lf 1144021517400522768))) (node (node (node (lf 4630585349) (lf 1008908577555300387) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 1080950780041494558) (lf 97318390243469) (lf 97318390243469)) (node (lf 2056403) (lf 6494019616045590200356) (lf 2056403) (lf 2056403)) (lf 1139544861982818492)) (node (node (lf 81000833945388945089052676) (lf 1080943082922639376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11585104751532957843482) (lf 16107765872) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 7315693605) (lf 3162407)) (node (node (lf 7674566190327676371080) (lf 16107044888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 128106595131529) (lf 1144037459110920256) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930605) (lf 3228009)) (node (node (lf 8191210140077751713934) (lf 109963645501468) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 132505178546321) (lf 846754804666581004) (lf 132505178546321) (lf 132505178546321)) (lf 8892402629997261095088) (lf 139651063988248))) (node (node (node (lf 13221798021) (lf 139651400097918) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672337) (lf 5100797992) (lf 62125695672337) (lf 62125695672337)) (node (lf 8389369885) (lf 8707655929791062081578) (lf 8389369885) (lf 8389369885)) (lf 3318163)) (node (node (lf 9961376916589078724614) (lf 900822189719633936) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 138551150198956) (lf 131955623329876) (lf 138551150198956) (lf 138551150198956)) (lf 7449944167) (lf 3309875)) (node (node (lf 116558232961156) (lf 139646432968728) (lf 116558232961156) (lf 116558232961156)) (node (lf 44535388921925) (lf 9298239993616737894484) (lf 44535388921925) (lf 44535388921925)) (lf 1135039063399415980) (lf 3309941)) (node (node (lf 10773348921001831055364) (lf 113263120072732) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 102762089264516544363790356) (lf 846773496364531724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461525) (lf 138551552344092))) (node (node (node (lf 22541666230281) (lf 131954482544752) (lf 22541666230281) (lf 22541666230281)) (node (lf 1466419) (lf 113261241024556) (lf 1466419) (lf 1466419)) (node (lf 1585320401457348688) (lf 129754184122416) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244303)) (node (node (lf 44531361898509) (lf 9372026932528314974224) (lf 44531361898509) (lf 44531361898509)) (node (lf 21475369008) (lf 954865381221597242) (lf 21475369008) (lf 21475369008)) (lf 13282196226605860044900) (lf 3391821)) (node (node (lf 1269787) (lf 109961766223900) (lf 1269787) (lf 1269787)) (node (lf 100949364644900102929465358) (lf 1728700) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 9372026984762366017742) (lf 3539325)) (node (node (lf 57727649128457) (lf 1144037459110920220) (lf 57727649128457) (lf 57727649128457)) (node (lf 103367511432038938879508502) (lf 12617629710) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 13872496543863466164312) (lf 131948912074792)))) (node (node (node (node (lf 1138823) (lf 983107) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101272265) (lf 12751994942) (lf 15101272265) (lf 15101272265)) (lf 2072701)) (node (node (lf 13624270987) (lf 1080943082922541072) (lf 13624270987) (lf 13624270987)) (node (lf 1098981675118133396) (lf 1638464) (lf 1098981675118133396) (lf 1098981675118133396)) (lf 1990887) (lf 3522845)) (node (node (lf 114910844559503) (lf 327704) (lf 114910844559503) (lf 114910844559503)) (node (lf 13893165191) (lf 131948912148544) (lf 13893165191) (lf 13893165191)) (lf 15906726091) (lf 3440993)) (node (node (lf 10551960965571011592206) (lf 12482723868) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 62127843418129) (lf 8560036922513145774088) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241) (lf 286744))) (node (node (node (lf 2483200005) (lf 1144021520219095098) (lf 2483200005) (lf 2483200005)) (node (lf 130303739076749) (lf 524328) (lf 130303739076749) (lf 130303739076749)) (node (lf 2056347) (lf 8560081973902582349860) (lf 2056347) (lf 2056347)) (lf 14093884496544365527102)) (node (node (lf 81000834017453136398098436) (lf 9371720687753653223440) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 103916399583387) (lf 13825065036) (lf 103916399583387) (lf 103916399583387)) (lf 15906709733) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 102258876825624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 128107668906121) (lf 138546787582016) (lf 128107668906121) (lf 128107668906121)) (lf 110016824881924623630630988) (lf 3195245)) (node (node (lf 123156108132496) (lf 1080966172666970140) (lf 123156108132496) (lf 123156108132496)) (node (lf 1080978823360086160) (lf 103364831576076) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 7852679219) (lf 1597468))) (node (node (node (lf 2617319431) (lf 13087211596) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446929) (lf 131954818023464) (lf 62126769446929) (lf 62126769446929)) (node (lf 138553499295956) (lf 1062952877964492848) (lf 138553499295956) (lf 138553499295956)) (lf 3178761)) (node (node (lf 87420906365063) (lf 109960826978320) (lf 87420906365063) (lf 87420906365063)) (node (lf 69823350956063) (lf 131956428636256) (lf 69823350956063) (lf 69823350956063)) (lf 16577798375) (lf 3375425)) (node (node (lf 1677910023) (lf 1144027563506122776) (lf 1677910023) (lf 1677910023)) (node (lf 59928820162629) (lf 1062926485121818636) (lf 59928820162629) (lf 59928820162629)) (lf 69826572574823) (lf 3424633)) (node (node (lf 1026915284114751620) (lf 138551887888412) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8117540287063797563540) (lf 97865930522636) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513980628) (lf 10940039198))) (node (node (node (lf 79174032212100) (lf 1144052856904466556) (lf 79174032212100) (lf 79174032212100)) (node (lf 1532083) (lf 11543707692) (lf 1532083) (lf 1532083)) (node (lf 1013431976714764496) (lf 12752224318) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408145)) (node (node (lf 26939175837705) (lf 4295196696) (lf 26939175837705) (lf 26939175837705)) (node (lf 1614019) (lf 1144016568389730362) (lf 1614019) (lf 1614019)) (lf 132506789388489) (lf 3457359)) (node (node (lf 3959660571) (lf 327708) (lf 3959660571) (lf 3959660571)) (node (lf 131405532717199) (lf 14966833214) (lf 131405532717199) (lf 131405532717199)) (lf 1144046262788341966) (lf 3441023)) (node (node (lf 90068884532266470469812234) (lf 138546787581980) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1777815) (lf 96766955749396) (lf 1777815) (lf 1777815)) (lf 1693419988130267224) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 16913031292) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 109961766502430) (lf 97318390292645) (lf 97318390292645)) (node (lf 679963) (lf 15570567272) (lf 679963) (lf 679963)) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 86871082516496) (lf 1155085) (lf 1155085)) (node (lf 2023615) (lf 15033172032) (lf 2023615) (lf 2023615)) (lf 1925283) (lf 3473695)) (node (node (lf 97317584773261) (lf 1144008871808172056) (lf 97317584773261) (lf 97317584773261)) (node (lf 110514274869385) (lf 1080977167783411776) (lf 110514274869385) (lf 110514274869385)) (lf 16040943787) (lf 3539297)) (node (node (lf 88521357615247) (lf 13825064988) (lf 88521357615247) (lf 88521357615247)) (node (lf 123709085573321) (lf 96766150443016) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417) (lf 13423370264))) (node (node (node (lf 10000343173) (lf 123158389325888) (lf 10000343173) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 15033172008) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510321741) (lf 1062952877159186468) (lf 6510321741) (lf 6510321741)) (lf 1148555359906676926)) (node (node (lf 79174300680324) (lf 9664299024) (lf 79174300680324) (lf 79174300680324)) (node (lf 9224227824150620029082) (lf 983116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16443613413) (lf 3326251)) (node (node (lf 15944596496389) (lf 1144016568389681176) (lf 15944596496389) (lf 15944596496389)) (node (lf 8560262138234951729288) (lf 131954818023500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507057873069) (lf 3162479)) (node (node (lf 352291) (lf 5100797980) (lf 352291) (lf 352291)) (node (lf 680003) (lf 6272631652368769122316) (lf 680003) (lf 680003)) (lf 66528306159701) (lf 13423370268))) (node (node (node (lf 11208302727) (lf 116561319755860) (lf 11208302727) (lf 11208302727)) (node (lf 11216124835161333661712) (lf 1135030259721961512) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 778271) (lf 8560226095687728234544) (lf 778271) (lf 778271)) (lf 3326217)) (node (node (lf 7600770206283894702214) (lf 1143993478645547024) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 140200551866527) (lf 16107110512) (lf 140200551866527) (lf 140200551866527)) (lf 16040911047) (lf 3506497)) (node (node (lf 1237139) (lf 123153356161048) (lf 1237139) (lf 1237139)) (node (lf 100344827939109294114947140) (lf 1826976) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503521126143666995278) (lf 3187075)) (node (node (lf 22542605918217) (lf 131948912148508) (lf 22542605918217) (lf 22542605918217)) (node (lf 974937) (lf 8707800028486463782924) (lf 974937) (lf 974937)) (lf 8121147495) (lf 954870333990141982))) (node (node (node (lf 109960827576454) (lf 1008885487810838544) (lf 109960827576454) (lf 109960827576454)) (node (lf 16308986035) (lf 1144008871808434220) (lf 16308986035) (lf 16308986035)) (node (lf 1013431976446263456) (lf 15839232108) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3227925)) (node (node (lf 10035244958226898321416) (lf 123151744991256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11953940561512599404548) (lf 9371873833230728282170) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 128108541542600) (lf 3391829)) (node (node (lf 10671579283) (lf 113254932480028) (lf 10671579283) (lf 10671579283)) (node (lf 8781650092566125297806) (lf 6493884492663606050824) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 62129856946257) (lf 107212047581200)) (node (node (lf 837764100167843978) (lf 1144001175226744862) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 2023623) (lf 855774099891798052) (lf 2023623) (lf 2023623)) (lf 8389615675) (lf 1597504))))) (node (node (node (node (node (lf 90119) (lf 14228676692) (lf 90119) (lf 90119)) (node (lf 1417261) (lf 13423067166) (lf 1417261) (lf 1417261)) (node (lf 8120901717) (lf 1062946279820984368) (lf 8120901717) (lf 8120901717)) (lf 16980599019)) (node (node (lf 5033271307) (lf 774698303697944592) (lf 5033271307) (lf 5033271307)) (node (lf 1548437) (lf 12482871354) (lf 1548437) (lf 1548437)) (node (lf 106994141370981130044981282) (lf 8707908152260916215888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490073)) (node (node (lf 97316511015053) (lf 837756396002066456) (lf 97316511015053) (lf 97316511015053)) (node (lf 954873085387358340) (lf 123158724870208) (lf 954873085387358340) (lf 954873085387358340)) (lf 7315742795) (lf 3359067)) (node (node (lf 837756402512576650) (lf 109962705862684) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 62127843434573) (lf 6125057697579801018376) (lf 62127843434573) (lf 62127843434573)) (lf 62129722695761) (lf 1008913528579162128))) (node (node (node (lf 872488965) (lf 109963645501475) (lf 872488965) (lf 872488965)) (node (lf 130303739125925) (lf 1080973872335814686) (lf 130303739125925) (lf 130303739125925)) (node (lf 1810635) (lf 846768000416923684) (lf 1810635) (lf 1810635)) (lf 1139548161054572732)) (node (node (lf 42334217707533) (lf 837748699420753936) (lf 42334217707533) (lf 42334217707533)) (node (lf 1531963) (lf 1638476) (lf 1531963) (lf 1531963)) (lf 7047258149) (lf 3227941)) (node (node (lf 114910844559497) (lf 13825064984) (lf 114910844559497) (lf 114910844559497)) (node (lf 114912455598217) (lf 1135023662652096576) (lf 114912455598217) (lf 114912455598217)) (lf 68726792478765) (lf 3342691)) (node (node (lf 8191210140627843104918) (lf 16912449564) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 132505178595473) (lf 114358336749576) (lf 132505178595473) (lf 132505178595473)) (lf 132506789224625) (lf 131954482479128))) (node (node (node (lf 13221601413) (lf 116561655914580) (lf 13221601413) (lf 13221601413)) (node (lf 26941055115281) (lf 102258876825640) (lf 26941055115281) (lf 26941055115281)) (node (lf 6241820701) (lf 12617826342) (lf 6241820701) (lf 6241820701)) (lf 3252619)) (node (node (lf 1171471) (lf 138548129792016) (lf 1171471) (lf 1171471)) (node (lf 16980091067) (lf 13825409102) (lf 16980091067) (lf 16980091067)) (lf 15369543845) (lf 3162419)) (node (node (lf 10182981046450943836164) (lf 131948912050200) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15772278987) (lf 8265096221399022469198) (lf 15772278987) (lf 15772278987)) (lf 139104127590573) (lf 3482023)) (node (node (lf 1466531) (lf 138546787123228) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 6494019602851450667020) (lf 1744981) (lf 1744981)) (lf 139104664576213) (lf 123158389325852))) (node (node (node (lf 13745036271623) (lf 1135030264486920288) (lf 13745036271623) (lf 13745036271623)) (node (lf 131953275011216) (lf 11543248940) (lf 131953275011216) (lf 131953275011216)) (node (lf 1843297) (lf 8781695110963702595632) (lf 1843297) (lf 1843297)) (lf 3326221)) (node (node (lf 1187857) (lf 79172890886160) (lf 1187857) (lf 1187857)) (node (lf 21475369022) (lf 139654889193596) (lf 21475369022) (lf 21475369022)) (lf 66528037642343) (lf 3227973)) (node (node (lf 1261056275853262868) (lf 1144052852273938456) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 61028331806735) (lf 116011094638640) (lf 61028331806735) (lf 61028331806735)) (lf 140203907735759) (lf 3441021)) (node (node (lf 26940786647049) (lf 113257751363612) (lf 26940786647049) (lf 26940786647049)) (node (lf 974919) (lf 10738581518) (lf 974919) (lf 974919)) (lf 17114783975) (lf 107212987891742)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (node (lf 24741897609229) (lf 131951999451166) (lf 24741897609229) (lf 24741897609229)) (node (lf 8120901657) (lf 129754989854828) (lf 8120901657) (lf 8120901657)) (lf 17114816699)) (node (node (lf 11476770955) (lf 109960826683408) (lf 11476770955) (lf 11476770955)) (node (lf 2007189) (lf 12483231802) (lf 2007189) (lf 2007189)) (node (lf 1876163) (lf 134156257230956) (lf 1876163) (lf 1876163)) (lf 3440925)) (node (node (lf 114908697059465) (lf 1008893184392282136) (lf 114908697059465) (lf 114908697059465)) (node (lf 15503794375) (lf 139651399532608) (lf 15503794375) (lf 15503794375)) (lf 7181262891) (lf 3318163)) (node (node (lf 1279072873654468620) (lf 1080958476085461020) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 62127843434513) (lf 90169080578056) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510992464) (lf 13086457880))) (node (node (node (lf 1409392645) (lf 1008913531397734458) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577765) (lf 1134993975838441502) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728667) (lf 846770199440212004) (lf 1728667) (lf 1728667)) (lf 2089087)) (node (node (lf 81000834017446539126980612) (lf 79172890591248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11585104749883086422042) (lf 1638520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 7852564549) (lf 3211559)) (node (node (lf 7674638247921714299016) (lf 983064) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 128107668971721) (lf 131949449314368) (lf 128107668971721) (lf 128107668971721)) (lf 62129722466349) (lf 3309929)) (node (node (lf 123705863954577) (lf 102259682131996) (lf 123705863954577) (lf 123705863954577)) (node (lf 132506252353681) (lf 7674485122781442850828) (lf 132506252353681) (lf 132506252353681)) (lf 1085498367919390896) (lf 107212987154460))) (node (node (node (lf 7231862348606289805445) (lf 116561319460940) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 35737416572945) (lf 123151745286184) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101305045) (lf 96768432144426) (lf 15101305045) (lf 15101305045)) (lf 3326211)) (node (node (lf 9961593089371192508422) (lf 837748700628860944) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1564735) (lf 14228062292) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3326259)) (node (node (lf 1237015) (lf 123158724870168) (lf 1237015) (lf 1237015)) (node (lf 44535388921869) (lf 14161084424) (lf 44535388921869) (lf 44535388921869)) (lf 1135037413930598572) (lf 3252619)) (node (node (lf 10773348923200854310916) (lf 116561655005212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 102762974726248130400632852) (lf 7674638245168773726220) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980549861) (lf 139646432731164))) (node (node (node (lf 9740061023700435124228) (lf 1144046259834699888) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1378133375235407890) (lf 116559775957036) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 1585320401457315920) (lf 130853695766576) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293455)) (node (node (lf 26939175854089) (lf 94560953008152) (lf 26939175854089) (lf 26939175854089)) (node (lf 565315) (lf 1008908577555349562) (lf 565315) (lf 565315)) (lf 108807751488355205487820840) (lf 3457357)) (node (node (lf 2080612379) (lf 86866519113756) (lf 2080612379) (lf 2080612379)) (node (lf 100949364644900102929432590) (lf 1540191) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1144046262788374758) (lf 3359103)) (node (node (lf 1400875) (lf 131949449314332) (lf 1400875) (lf 1400875)) (node (lf 1777875) (lf 114358739402766) (lf 1777875) (lf 1777875)) (lf 1693419988264583272) (lf 11543085091)))) (node (node (node (node (lf 1204359) (lf 1597560) (lf 1204359) (lf 1204359)) (node (lf 59926672416805) (lf 837756396404949022) (lf 59926672416805) (lf 59926672416805)) (node (lf 761931) (lf 13959954512) (lf 761931) (lf 761931)) (lf 1711436586065756268)) (node (node (lf 11476885643) (lf 79172890492944) (lf 11476885643) (lf 11476885643)) (node (lf 1466535) (lf 622656) (lf 1466535) (lf 1466535)) (lf 1892547) (lf 3359007)) (node (node (lf 88520417976457) (lf 138546786926616) (lf 88520417976457) (lf 88520417976457)) (node (lf 8486430125394151096454) (lf 8053686336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15906726059) (lf 3473761)) (node (node (lf 10551960982613777399830) (lf 524316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 62128917192721) (lf 91268592222216) (lf 62128917192721) (lf 62128917192721)) (lf 132507192107217) (lf 548888))) (node (node (node (lf 4630683653) (lf 13423370304) (lf 4630683653) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 1638440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9224371956932425629850) (lf 8707655926492527198244) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14093884494345342271550)) (node (node (lf 95117487743115) (lf 102264245534736) (lf 95117487743115) (lf 95117487743115)) (node (lf 138001394393259) (lf 14227767372) (lf 138001394393259) (lf 138001394393259)) (lf 16443580645) (lf 3195179)) (node (node (lf 1220629) (lf 109963645501464) (lf 1220629) (lf 1220629)) (node (lf 8560262142083443769540) (lf 139646433427520) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 110016382146554406048989228) (lf 3244397)) (node (node (lf 15033704592) (lf 1135009369000722460) (lf 15033704592) (lf 15033704592)) (node (lf 1080987069898670224) (lf 855771899526365196) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 9224480056519836713138) (lf 107214866432028))) (node (node (node (lf 2617368583) (lf 138551552344140) (lf 2617368583) (lf 2617368583)) (node (lf 11215908654132547092496) (lf 131948912148520) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 794719) (lf 12617908272) (lf 794719) (lf 794719)) (lf 3211529)) (node (node (lf 113810124972175) (lf 79169937997840) (lf 113810124972175) (lf 113810124972175)) (node (lf 69823216705567) (lf 15033368672) (lf 69823216705567) (lf 69823216705567)) (lf 15638257863) (lf 3408193)) (node (node (lf 2080563219) (lf 1008922871206674456) (lf 2080563219) (lf 2080563219)) (node (lf 44535388872717) (lf 1004407180440879124) (lf 44535388872717) (lf 44535388872717)) (lf 69826572574799) (lf 3449251)) (node (node (lf 10847144904496058220550) (lf 139651399532572) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 9003002018649834406036) (lf 1062952875548573708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2023543) (lf 10603749406))) (node (node (node (lf 900799099506311300) (lf 79166716444688) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466515) (lf 138550008840236) (lf 1466515) (lf 1466515)) (node (lf 8302034753247350751392) (lf 13154877508) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3457297)) (node (node (lf 44531361882121) (lf 13422002200) (lf 44531361882121) (lf 44531361882121)) (node (lf 1630403) (lf 1008916280176803898) (lf 1630403) (lf 1630403)) (lf 1080992019110461640) (lf 3211601)) (node (node (lf 2080595987) (lf 102258474024988) (lf 2080595987) (lf 2080595987)) (node (lf 131405532684431) (lf 15570985064) (lf 131405532684431) (lf 131405532684431)) (lf 1144045712696983758) (lf 3473791)) (node (node (lf 10994736881380117200906) (lf 1144052852273938460) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1728711) (lf 12617678868) (lf 1728711) (lf 1728711)) (lf 2056315) (lf 12483584058)))) (node (node (node (node (lf 1597579) (lf 17046683683) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 86866519392286) (lf 103915728511147) (lf 103915728511147)) (node (lf 1007691) (lf 1071986464424575084) (lf 1007691) (lf 1007691)) (lf 1711436585663037532)) (node (node (lf 15944059559947) (lf 711647910256951312) (lf 15944059559947) (lf 15944059559947)) (node (lf 1368215) (lf 16107044928) (lf 1368215) (lf 1368215)) (lf 1990851) (lf 3490079)) (node (node (lf 114909770817677) (lf 12482723864) (lf 114909770817677) (lf 114909770817677)) (node (lf 114912455614601) (lf 113257751363648) (lf 114912455614601) (lf 114912455614601)) (lf 16846250155) (lf 3162467)) (node (node (lf 105014166282395) (lf 14227767324) (lf 105014166282395) (lf 105014166282395)) (node (lf 132505178595529) (lf 1044938476770623496) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809) (lf 13086851096))) (node (node (node (lf 11074084997) (lf 131954482479168) (lf 11074084997) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 16107044904) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8389402717) (lf 12617809956) (lf 8389402717) (lf 8389402717)) (lf 1148553160883421374)) (node (node (lf 774698310208405636) (lf 116557896908816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224227824150619963546) (lf 16912449612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15906676933) (lf 3178801)) (node (node (lf 46731190542357) (lf 13422297112) (lf 46731190542357) (lf 46731190542357)) (node (lf 8560262142083443769480) (lf 1080977173689270350) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 139104127639725) (lf 3342703)) (node (node (lf 417827) (lf 113254932676636) (lf 417827) (lf 417827)) (node (lf 1745107) (lf 6493992581253686394892) (lf 1745107) (lf 1745107)) (lf 68727597867109) (lf 5100560412))) (node (node (node (lf 11208351879) (lf 1135023667417153620) (lf 11208351879) (lf 11208351879)) (node (lf 91882494649641645356941328) (lf 131949449314344) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1843423) (lf 8707800048277673082928) (lf 1843423) (lf 1843423)) (lf 3178765)) (node (node (lf 927820697673220230) (lf 109960827076624) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 17114325151) (lf 138554572243056) (lf 17114325151) (lf 17114325151)) (lf 16040911015) (lf 3522881)) (node (node (lf 10671546503) (lf 1144037459110920216) (lf 10671546503) (lf 10671546503)) (node (lf 100344237589254090412032012) (lf 116011094540324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203907735787) (lf 3219847)) (node (node (lf 57727112241189) (lf 8053686300) (lf 57727112241189) (lf 57727112241189)) (node (lf 729111) (lf 114358605185036) (lf 729111) (lf 729111)) (lf 8523800691) (lf 1008913529518686238))) (node (node (node (lf 109960827576452) (lf 1080943082922508304) (lf 109960827576452) (lf 109960827576452)) (node (lf 1548467) (lf 9371954890327439704108) (lf 1548467) (lf 1548467)) (node (lf 843877) (lf 15973449838) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 10035389073414974177288) (lf 131948911755288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11953940565910645915652) (lf 8855446063959214129210) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131957033582792) (lf 3424597)) (node (node (lf 10671579275) (lf 138546786926620) (lf 10671579275) (lf 10671579275)) (node (lf 8781650092566125265038) (lf 846753704886501384) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 62129856946225) (lf 107212047613968)) (node (node (lf 1053944578930204834) (lf 94568603549726) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1630359) (lf 11007164452) (lf 1630359) (lf 1630359)) (lf 8523833451) (lf 1638595))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 15033983072) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 10603823134) (lf 26941055131685) (lf 26941055131685)) (node (lf 5973385241) (lf 1071953479075741744) (lf 5973385241) (lf 5973385241)) (lf 16980598971)) (node (node (lf 2885804043) (lf 9663905808) (lf 2885804043) (lf 2885804043)) (node (lf 2007229) (lf 116560715481146) (lf 2007229) (lf 2007229)) (node (lf 1892581) (lf 8781695128555888640080) (lf 1892581) (lf 1892581)) (lf 3522841)) (node (node (lf 114908697059469) (lf 86865713807384) (lf 114908697059469) (lf 114908697059469)) (node (lf 1026930679425286276) (lf 131954818023488) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7315742763) (lf 3391835)) (node (node (lf 1279038238836817932) (lf 94563100622876) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 44535523155985) (lf 6493992579054663139336) (lf 44535523155985) (lf 44535523155985)) (lf 62129722695729) (lf 1080971122617221136))) (node (node (node (lf 1409359877) (lf 109964250529850) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 1144024267119116318) (lf 130303739125901) (lf 130303739125901)) (node (lf 2056413) (lf 8560036937906308562980) (lf 2056413) (lf 2056413)) (lf 1139548160517701820)) (node (node (lf 42334217805837) (lf 79169132494864) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576115755) (lf 14228717652) (lf 34638576115755) (lf 34638576115755)) (lf 7852630117) (lf 3309861)) (node (node (lf 114910844690577) (lf 14227767320) (lf 114910844690577) (lf 114910844690577)) (node (lf 128107668906181) (lf 1144030862041055296) (lf 128107668906181) (lf 128107668906181)) (lf 68727060930661) (lf 3178857)) (node (node (lf 8191210140627843104910) (lf 17046683676) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 132506252353737) (lf 134149546344456) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536) (lf 13087211544))) (node (node (node (lf 11074183301) (lf 131954818441328) (lf 11074183301) (lf 11074183301)) (node (lf 35737416605713) (lf 102262634922024) (lf 35737416605713) (lf 35737416605713)) (node (lf 8389369933) (lf 104464745218086) (lf 8389369933) (lf 8389369933)) (lf 3285391)) (node (node (lf 17043571204107) (lf 139647641436176) (lf 17043571204107) (lf 17043571204107)) (node (lf 139100906021037) (lf 138552290541646) (lf 139100906021037) (lf 139100906021037)) (lf 9003074085041038983332) (lf 3227955)) (node (node (lf 14295408787) (lf 8053587992) (lf 14295408787) (lf 14295408787)) (node (lf 13893197963) (lf 9371900865823608832078) (lf 13893197963) (lf 13893197963)) (lf 1135039063399416036) (lf 3506545)) (node (node (lf 10773096719422698307588) (lf 139646432968732) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 64327135043605) (lf 846770197829599244) (lf 64327135043605) (lf 64327135043605)) (lf 16980549875) (lf 131954482479132))) (node (node (node (lf 22541666164743) (lf 1144037459110920259) (lf 22541666164743) (lf 22541666164743)) (node (lf 16107577488) (lf 13423181868) (lf 16107577488) (lf 16107577488)) (node (lf 12986944728738600517712) (lf 127555160834096) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383)) (node (node (lf 9346855575561) (lf 9371954874934276915216) (lf 9346855575561) (lf 9346855575561)) (node (lf 175926223028272) (lf 109963645550650) (lf 175926223028272) (lf 175926223028272)) (lf 66528037642341) (lf 3293509)) (node (node (lf 1261056275853262856) (lf 10603446300) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 100949364644900102929465414) (lf 1004407182454145074) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485263) (lf 3473789)) (node (node (lf 57727649128485) (lf 1144027563506122780) (lf 57727649128485) (lf 57727649128485)) (node (lf 581655) (lf 7674638246268285353998) (lf 581655) (lf 581655)) (lf 2089207) (lf 1144001175226703902)))) (node (node (node (node (lf 1335429) (lf 983075) (lf 1335429) (lf 1335429)) (node (lf 59926403964965) (lf 10604183582) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101272277) (lf 134153036365940) (lf 15101272277) (lf 15101272277)) (lf 16846315707)) (node (node (lf 13624254603) (lf 79169937702928) (lf 13624254603) (lf 13624254603)) (node (lf 12684927125) (lf 138550948364346) (lf 12684927125) (lf 12684927125)) (node (lf 1876131) (lf 134156391448686) (lf 1876131) (lf 1876131)) (lf 3473693)) (node (node (lf 97317584773263) (lf 1080950779503951896) (lf 97317584773263) (lf 97317584773263)) (node (lf 13490512007) (lf 116553870311488) (lf 13490512007) (lf 13490512007)) (lf 16040960235) (lf 3375457)) (node (node (lf 1279072873654419468) (lf 94566053412892) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 62128917192781) (lf 6494001586253917896712) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992432) (lf 89620801110040))) (node (node (node (lf 2483134469) (lf 1080971125435793466) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511117) (lf 11543085096) (lf 103915728511117) (lf 103915728511117)) (node (lf 2056395) (lf 8707628904894762926116) (lf 2056395) (lf 2056395)) (lf 14093884496544902529118)) (node (node (lf 81000834017453136398098442) (lf 94567664025616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 105016045559979) (lf 16913072252) (lf 105016045559979) (lf 105016045559979)) (lf 7852564517) (lf 3227943)) (node (node (lf 3422724115) (lf 16912449560) (lf 3422724115) (lf 3422724115)) (node (lf 119311039013001) (lf 1135039055815114816) (lf 119311039013001) (lf 119311039013001)) (lf 68726792429613) (lf 3342697)) (node (node (lf 10805821584) (lf 927843783054671900) (lf 10805821584) (lf 10805821584)) (node (lf 1080987069898670280) (lf 78074720927756) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367650955440) (lf 107213926793244))) (node (node (node (lf 1105927) (lf 123158389325900) (lf 1105927) (lf 1105927)) (node (lf 62126769446953) (lf 131948912050216) (lf 62126769446953) (lf 62126769446953)) (node (lf 16980386013) (lf 1062952877561839658) (lf 16980386013) (lf 16980386013)) (lf 3350935)) (node (node (lf 87420906365067) (lf 837748703581650960) (lf 87420906365067) (lf 87420906365067)) (node (lf 35738356244511) (lf 138552693194836) (lf 35738356244511) (lf 35738356244511)) (lf 7449927719) (lf 3359035)) (node (node (lf 1677910035) (lf 139651399532568) (lf 1677910035) (lf 1677910035)) (node (lf 42336231399437) (lf 14966390792) (lf 42336231399437) (lf 42336231399437)) (lf 1135039063399366828) (lf 3375481)) (node (node (lf 11611185285) (lf 131954818023452) (lf 11611185285) (lf 11611185285)) (node (lf 134704738771141) (lf 8707655913298387664908) (lf 134704738771141) (lf 134704738771141)) (lf 16980549845) (lf 139651063988252))) (node (node (node (lf 9740061028098951421958) (lf 138551552344184) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1378164161560985618) (lf 123156845821996) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 123709890896033) (lf 134152230699056) (lf 123709890896033) (lf 123709890896033)) (lf 3326223)) (node (node (lf 44531361898505) (lf 229400) (lf 44531361898505) (lf 44531361898505)) (node (lf 581699) (lf 1080966172667019322) (lf 581699) (lf 581699)) (lf 13282160193960349040680) (lf 3490125)) (node (node (lf 1946378259) (lf 1134993975837704220) (lf 1946378259) (lf 1946378259)) (node (lf 114912858267791) (lf 1827004) (lf 114912858267791) (lf 114912858267791)) (lf 1080995317913796814) (lf 3383707)) (node (node (lf 10994520700901422022666) (lf 1135039055815114780) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1777863) (lf 1071944682177413140) (lf 1777863) (lf 1777863)) (lf 1693419988264583256) (lf 11543273516)))) (node (node (node (node (lf 1597575) (lf 16912449571) (lf 1597575) (lf 1597575)) (node (lf 59926672416781) (lf 900822190659158046) (lf 59926672416781) (lf 59926672416781)) (node (lf 1007709) (lf 1062977066146562152) (lf 1007709) (lf 1007709)) (lf 1711436586065756252)) (node (node (lf 13624500363) (lf 1134986279256293392) (lf 13624500363) (lf 13624500363)) (node (lf 1564839) (lf 13825065024) (lf 1564839) (lf 1564839)) (lf 1990891) (lf 3408159)) (node (node (lf 97316510998665) (lf 11543085080) (lf 97316510998665) (lf 97316510998665)) (node (lf 114912455614661) (lf 138546787221568) (lf 114912455614661) (lf 114912455614661)) (lf 16846282987) (lf 3490145)) (node (node (lf 10551960982613777399822) (lf 1638428) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12396716465226540220432) (lf 846773496096096264) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 132507192107185) (lf 1597464))) (node (node (node (lf 4630814725) (lf 13086851136) (lf 4630814725) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 622632) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1810525) (lf 96768029491236) (lf 1810525) (lf 1810525)) (lf 1148555360443678942)) (node (node (lf 95117487743109) (lf 9664200720) (lf 95117487743109) (lf 95117487743109)) (node (lf 7010609527555859234970) (lf 15033172044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 15638241477) (lf 3244331)) (node (node (lf 15944596496403) (lf 1008908577555300376) (lf 15944596496403) (lf 15944596496403)) (node (lf 7969930299079227113608) (lf 1144052852273938496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 110016824881924623227781164) (lf 3309933)) (node (node (lf 303139) (lf 1144016568389681180) (lf 303139) (lf 303139)) (node (lf 1080987069898621072) (lf 1062937482385784844) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 2007157) (lf 13086752796))) (node (node (node (lf 9597689991) (lf 1008922877850550356) (lf 9597689991) (lf 9597689991)) (node (lf 11216124835161333661736) (lf 1135023662652096552) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 778319) (lf 104465416306736) (lf 778319) (lf 778319)) (lf 3227913)) (node (node (lf 113810124955783) (lf 927820693310537744) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819325087) (lf 138553498501216) (lf 12819325087) (lf 12819325087)) (lf 15638257831) (lf 3440961)) (node (node (lf 2080563207) (lf 116556286296088) (lf 2080563207) (lf 2080563207)) (node (lf 59928820162573) (lf 114359947386960) (lf 59928820162573) (lf 59928820162573)) (lf 110621361578709332567834702) (lf 3506553)) (node (node (lf 126455045701766) (lf 113254932774940) (lf 126455045701766) (lf 126455045701766)) (node (lf 9002984002601856041108) (lf 12617613324) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147507) (lf 13087522846))) (node (node (node (lf 900799099506311300) (lf 9663873040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1990835) (lf 139649520484396) (lf 1990835) (lf 1990835)) (node (lf 1013431976714764448) (lf 13960183888) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3490065)) (node (node (lf 44533509398541) (lf 5100503064) (lf 44533509398541) (lf 44533509398541)) (node (lf 1663171) (lf 1144024268998164538) (lf 1663171) (lf 1663171)) (lf 131957033582820) (lf 3244369)) (node (node (lf 2080595979) (lf 13422100508) (lf 2080595979) (lf 2080595979)) (node (lf 8781650092566125297862) (lf 15571083368) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385) (lf 3506559)) (node (node (lf 102815948431499) (lf 10603528222) (lf 102815948431499) (lf 102815948431499)) (node (lf 2023635) (lf 130851816718356) (lf 2023635) (lf 2023635)) (lf 8523849851) (lf 13087752250)))) (node (node (node (node (lf 1335443) (lf 17046986878) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 927828389891932190) (lf 97318390292621) (lf 97318390292621)) (node (lf 614427) (lf 15839002732) (lf 614427) (lf 614427)) (lf 139104664527069)) (node (node (lf 15944059559941) (lf 900806796556615696) (lf 15944059559941) (lf 15944059559941)) (node (lf 2023591) (lf 983104) (lf 2023591) (lf 2023591)) (lf 8929278100447367282850) (lf 3522847)) (node (node (lf 114910844559501) (lf 524312) (lf 114910844559501) (lf 114910844559501)) (node (lf 128106595147913) (lf 1144027563506122816) (lf 128106595147913) (lf 128106595147913)) (lf 15772246187) (lf 3228003)) (node (node (lf 88521357582479) (lf 15033171996) (lf 88521357582479) (lf 88521357582479)) (node (lf 114912858284177) (lf 12617580552) (lf 114912858284177) (lf 114912858284177)) (lf 132507057856721) (lf 116561319460888))) (node (node (node (lf 13221568645) (lf 139648916504640) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 983080) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6510321693) (lf 8560081975002093977638) (lf 6510321693) (lf 6510321693)) (lf 9408965512754617893054)) (node (node (lf 94567664820362) (lf 123154966773776) (lf 94567664820362) (lf 94567664820362)) (node (lf 9224218816401005428890) (lf 17046683724) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 15906676901) (lf 3211569)) (node (node (lf 46730922074117) (lf 5100797976) (lf 46730922074117) (lf 46730922074117)) (node (lf 8560262142083443753096) (lf 1008922878186094676) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104396091621) (lf 3375473)) (node (node (lf 1351843) (lf 116553870213148) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 846766899294666764) (lf 1728707) (lf 1728707)) (lf 68727597867093) (lf 13086851100))) (node (node (node (lf 13355835527) (lf 1144030866671910996) (lf 13355835527) (lf 13355835527)) (node (lf 132503030833297) (lf 1135039055815114792) (lf 132503030833297) (lf 132503030833297)) (node (lf 1827023) (lf 8781587024572645507120) (lf 1827023) (lf 1827023)) (lf 3195149)) (node (node (lf 927828394321764490) (lf 927851484065415184) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 139650796044446) (lf 139654083887216) (lf 139650796044446) (lf 139650796044446)) (lf 16577781927) (lf 3547567)) (node (node (lf 1302679) (lf 1135039055815114776) (lf 1302679) (lf 1302679)) (node (lf 100344827939109294114947084) (lf 1004407181514620964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192090831) (lf 3375485)) (node (node (lf 26940786663433) (lf 138546787221532) (lf 26940786663433) (lf 26940786663433)) (node (lf 680007) (lf 129751768203276) (lf 680007) (lf 680007)) (lf 8523800679) (lf 1080971123556745246))) (node (node (node (lf 1138699) (lf 1143993478645219344) (lf 1138699) (lf 1138699)) (node (lf 1466533) (lf 9372026947921477763116) (lf 1466533) (lf 1466533)) (node (lf 876645) (lf 16376103028) (lf 876645) (lf 876645)) (lf 3375385)) (node (node (lf 10035389090457605750796) (lf 138546786828312) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 125908377215173) (lf 9371954898024021098554) (lf 125908377215173) (lf 125908377215173)) (lf 131957033566408) (lf 3490133)) (node (node (lf 12550660251) (lf 139646432772124) (lf 12550660251) (lf 12550660251)) (node (lf 8781650092016033906830) (lf 6493893499862860808200) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856913489) (lf 10939924496)) (node (node (lf 1053936882281627786) (lf 774706005379743774) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 2023575) (lf 11409817642) (lf 2023575) (lf 2023575)) (lf 8523833403) (lf 1335372))))))
set_option maxRecDepth 524288 in
private def p23667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34f6167815105ca34f46ac4de99ab61b526f3c5ff196f0b54651c45919451a0e22480a30d0632dc0c44de5881a112c1dc813d0b7e0f346e1cdc30bdd358622c8d609b9f0ee409e8dce828f05240a380229bc7118c0af817f0355378622886289bbf028c0c44dab88aa10f42fb8daa9bbb1a543b68195084218c26edc7630ea1376634887190ed1375e222813d02a21bea651cca3032937562f38db188c236c26e9c42708520aea6e8c3b91b9f16fc1e64d6588c63592694c2d91a513736225840d0b7e35fa6e5c5d905a235826e4c69d0329371e1b880de9a7734ec1734dc581d20b9a6e1ccbb0ea137062ec8d569a971154204843d1a9536fe3a885ee9b7b17842f2849e9b7735b41744db988ba0e9c20984728dbb1b7c36e4db78eea1bce3a286f29b6b04f42df86fa9b67107c0c64db18c0218e2683c5cf1a0d36be09e81649b5b102421f84689b5718c46b484689b530eb423c4c9b88c60b6c64d4da7878210d26d2c4d709f135461d2837c9a6b062c69a8d509ac710fc6b14d818da61b6c3b787190d2a1c5c6c081949a170ef4685469f9ac6054438d81950dbe1a7a6d1c4330c49368621f840b1ac605946cfc7131b3b1d543414c8d8a52323269fcd3f0329366e3b187610c3134ee69d876c8e931d343a44d8d88b210fc6c64d759aea1a526ccc3710add35ae3058609093d006600c80c08d3b1a746b582e69b2f03541bc43d5877a0f526cac09b0319364e1de83d09b231c6438b4d8f8a1e164c68e4d8d881635bc2344d8b82e6062a6c4c18b1b0f1a2c3404d3782da054469b81949b0b32940b2407d82a2356203dc07b001201f26c1c44f0c4933ee26884b319f536061ee84689aff04f46a7c3b91a9d35f613982b69af717ec30b4d7984e60aea6bbc55d0ac2127a6b9c4591ae535d63b7870e9aa311646a84d7388d21c3c3b78d518d2a1db46a84d538896354a37dc40707721bea6b8cc971adf0b946b6c7171ad71c6436d4d698e1e359e3b7876c9acb0b5c0af8c9a9aa70b4c6a94d63881611a26b0c6310eda1dbc6afc6d305c93576185833c9ab71d8c3b04d5988b60b3c0bc81948dfb1d5437e4d5788b217dc69c86311aab1d843b187708df70f340b286fb0ec61a026a9c4590bee34e43b087630d2e1dc46a8c19507d218c26a7c3cd0dfa1d546a6c68d0315352e30b8469196732cc3b04d498b6e185a6a3c7190d39351665a818a8d171d8c3454d43889e11da6a0c7170e321d5a69fc2e51a7b1a5469dc76f0da534e62fb86169a6f062c34a8d358ede1a222a7c45d0a9d072601b81c89a6710340b34d31868e32aa697c08d16751aae03686ab0eb6194a696c4e109be1002695c51b0ad934a63068d278bce18e2692c49b0922016c0eb4d238eae1a1638c86848173023405c4d218d0e1a8268fc4b309ed332625b8cc909f5347625985489a371454046822704011ce639c86a2818712ec31240bf817e002c0614d198a2a07f268bc5a10966345626b84f69a2714246864d1189ae33ca668c3ef07e23342687c4d10ad9343604381f09a1711341ea4d09812207fa683c4510c49325664a80c09a0b33943504d0380120362373c70d0dcd3406187802299ff020407480a899fb10442004cfb8b2613e2395c74d0e5506060c181810045197e3ae865e8c831904003467b8cf61d343304cf988220f52362c6790d0f1d6c36246518ca21a1a3a5c5c3028a192c3a5462b8d8e1d3435b46238c46109c315430985e60c2267bc4d109ed33d639c873284a3094451946b38d661d6c3704cf380ba075a39cc75d0d7d193e32787388e4b1d6c35546af8e6214d2322c6450d5d0dd6242864f0e490c5617a805f06ea136c18a4cf18a8e144e2888513086933be12b8ced8d561d6c35e4ceb810608240f746ad8d5a1ad63ae86b499c706fc67581d3090e12246714ceb8012002c0eb849103fd33a628a81fe8d9304bc13646478c8e1b22673cce50cb919f6179804b098a0c1a325c64b0cf933963ad86b299c7075c00981fe99c31cdc331c70d0cc5337e33086e58e9a1b9266ec1bf009613140e94cdb8e6a1a963a686a4967b12ac01981cc8e3f191438f84849677146c0ff454f889a103c23a454b8a9612242a74b39837601540ea48e18ede1a52070c4bd0c41037e06f801301c1237e59c88dd11c20e1446f4b3996722cec1c38b3c96730e4c1c68b3899b3014c26681d499af127c2b1854899ab024428a820299a717642f882e90ea61d5436b4cd188ba11c431b842f06ed13fe22e8413075211d227ec4ff090e13f2667c2531255333622e83bd081e10025c5c1e103b22e2a656c45f1959332e046821f0171332619383190801331e28d856e998b14740ff4cc3857e3306308860f093d0cfe64e81ab02fb05f40114339867e0fbc19c4cbf8a32145c21a4cbd8e2232ee3b186fa813305f404c4cb98dfa32de3aa868c996b1a2c659c7630e2132c61a0835c995f104c22e839b195610942394cad86160df2655c30b08ba0e6c1bc4ca98c1a18ea653c6070c5115ce28d82028ae315cc2488570994b1a543b7867e994718c434e87190eed32860b982a88573147c21a42b7857210cc15b4c9f899614242ad4c9d82b205ec0d5454584a60e4c05180fe8a7b14f42a2849e993705fc0d24c99881a17ba64bc455080610e42344c958116023c21a4c93836e0722648c0410175) (q (ReplayFast.packedGroup 6 0xda2747c41f03253a3616686389d17143c2a44e8985ba06926e1cdc3079936de022830686cf0d9c6db862e9d0f022405e4e85873a3972741c5e705ba18fa740c35f1cff1bb43474e7d8bee39d62ec8e749cf70b6c379c60d0c711a6e379869a9cf3059473bc3e90bdd39d62aa862e81fb031407e433b89c60cea739c4490d161bac0c483c3883e0d7213bc5e304ee0f0a738c41d0c5d39be210863098cf103c6334e6d868a157c1bb4e6b8ee2356c6a84e6984e6378c15d82b70c223422733c503094213bc29a87210e513996379836a9cc717dc730c5d90c5d056e0bf81aa8267056c0994e5f81222cea65fc5d90c610dce65f83730691397618583789cb70d642c84dab8bb236aa72cc03f0609395e17c83c89cab02240604b8b82c22e2a698c0d11a6132f621c85bf192e32f41e44e53887e11a40b6870f11c2064a728cd6908d1393e65d871108d139360ac80229c971764724c5f70c6109d62948590826709d40994dbf880e16fc22183cd0df632ec1f48dbe8e73324c39c825c9c8f107c1b44e4582b204ca707c6010c7536b632487069b43179c31c4d81896e0c1a6bfcd9d0e3a10347078dae9aa3112c6bd4679854a0b2a320c6410cf134e6387846c9a6f180431b4d1986820d9a686cd9307aa0524183404980920c1a321c0ad0c861982675c30b0669336601d803f07a5335e09a83d698cf11342394b8b82b6008a59ec50f19ad1dbe22a8da08ec7116c69b475d888a35fa3adc4551b010cfe231833e8eab093c633475388be35420e4c4b103911d362258d388e8b11546d6473d8386346239dc1b91a191cce0ef8b8a8d9306f4364472f83c63362391c1bb19d51c660db8b3c832f116c0cb446d88aa11b2137c1bd04dd09c60de827084db06f413641d5837207520f8c1bb03e107be0dd81ee83e706ec0f941f5837607d217dc2ed05f50bf617682fc839b06dc0e6436988ae0da21e6c3b907990f261dc83c888d71154235463188b218c20c9c45b0325066622d81988c671164319462f88b218ba1b6c45706d90d9e22b836686d7115c1b541cb836e072a0e3c1b7038d1c1638c87048cef1c6433b46918e321a42321c74d0c85195e3a686568dc71d7437146a38eba1a8a390c75d0e651bb63a286ec8ceb1d1433a43eb8eaa0faa38ec7550ea519363b1864c8dd71d8c37547038ede1c0a367c76f0d9d1b46368873c8e1b1b4439746e98da21ba2336c70d0cd9196638686588e131d6c38446418eb61902385c75b0e75199e3ad8666890b1c8424247098e3a1212383c7230909108e38584228e0b1c2421147038e0a108a326c70708450fae38183ea800f193400346438c86001a6a1c5d9196f17fc0bc8cb6832b116c0ca446788aa119a31ac4590c690f4622883d09a5f11846a14d138376344a684c1c31a1133ce0e08cf299ab070c6974cc583863352654c1c3198916d62308ca88ae7070c2b9430385e60c0a1e1c3c10b6904ce1e1813283a706fc0e941fb838607ea23cc45d08f111de22e847688eb117423a447388ba11ca0ebc1c103ad0f661de83d887a70ef41e943d7877a0f5a1a4c2f706910c161798304860f0bcc183437988be0de223dc45d08f5080e0e1820283fb070c0fe4201838608020ffc1c303fd0dee22f837a86ef117c1bb437d88be0df21bfc45f06fd18fe230863e8c6f118431b463b88c218ea0d4c4630351068e23181a2834b118c0d241a788c6069a31cc4610c7118f6230863c9bc70b5c6f14d1b8386346a688c1c11a21338e10d8ce2993b118c64e41ab88c606aa721c30d080139062a58529183d0f461de85cb07a138fe2e585c51aed38f63008d268a7314e46de4e3b89c60cd271cc44b1b1538de3b486ef8e321bba71ac6ff0ed113e625c84f89ac711546b14e33819e034c0114dcf881a112c6e7446988aa11a2718c5fb1a9538be3b086169a47348c2f84e2d88b605440ca4e2b888a04f46c54df588aa37d234ac2cf1a7e0f7434a4e298c0a180c24f4e27885210cc3144d9f9b3e058a710c53f1c4138966f882e08dbf1c6c6c586938dbe1a4a711c445027a058c6c38d8a9b53113c6d44d8d85a23632710c539093d387e2278db89c3b154427185ae9b9711642ff8dca9c3717c43a7876d8ede11643b686308d8f1d343634e199a8217c26b9cd7307ba0f6c6514da988ba06b46d44d9788c60c2c1cf8d969a4f118c16e8d2687970ee41e54e178146063270ac0a307222f726fecdfd05d5384e22e847708e638461d681ae9b93116c6e4469588b60ba436986d70ede1d5434a8753032a383e1f485f09be31a2c36a4ce9849e33a2633c4e918cd377e2248dde9a9f11146a74ddd85a6176422d8151081a37c46ee4e0d8d961926003870d0c91382e21f816d0d3f116c34f4b3b83862cea704c15102c9381e03581669c0b04d40c54d2988c234a2701c68b0ce51bfe38c86fe9c0302fc0518bd08de31dbc3784d798c0e0b146bc4ce989d2334a0b4c1c319d1058e0b483dd02c537fe2108417031537f60b28dfb9b3a1b5a6fcc6dd05d537be22a8dee8e871d143a14df789d217c26ddc4551b750f4617f83d099f30ef422885cf19f136be2038dae9beb36b438bc7170e3237ce36d82ea9be31dbc369874f0cfe0ba42f881eb02cd37be6b78dac9bdb0e746564dbb9b7636b26f5c13d031534fe22d8d3e9bb717bc3b0cddb0ec1) (ReplayFast.packedGroup 6 0xe746754fb58aa2138c2d4475d889a0f4a30ec4070eb9145e2688517093d185630a84170c3935d62358d75032d1a7e20b84210d3d3ece0228fb1897a0c227d7c0090016038a40cc8191036127a62cc4d7097231627d6c1c503860afa77ac08d1de933b602a8cec8e5f06e4397474b8b661d2a79bc0431e6d3eae25c8fa98086074a7d3c5b304e12d6e5ad845d08c606c27d2c6570d6d3e8e0bc8e2c9f4312e47cfc03d03a53e7632c86a69f3712442a44f5784123d5a7ccc33100ed3e3e13e82a29f071a846728d1296e318ac1374b678a0e07c25aac46308c22dbc16182df040a0a0c142827d050e2d545afcf8f1f052d565af8b7116aa2d9c25780330b6604bc0e686a10d0e09ba690cd2103993e5e5728add1f2b15545634f938aaa266a7c8c5030a693e3e23084631f1e2a441698a009f1f118423182cf05a2284a7c6c13d12393e2e1b28c9e9f13016c0eb4f8780b6135c0eb450b8a161434786861a9e173c2c0544f858cc602a27c1c46108c62a0450182d515453db60298f6c9f03016c7bfc4dd03ad3df635f82589ef7021c0f84f7988c2118c16f4f7781ca037a7bac50903e13dce2c08f71899613ba7b7c0551edb133c0ea4f6b80aa13340ea4f678a363d9a7b4c0910ae53b262018ec89ecf13742ba4f6580da195c3604f4d8e1a1ac212ac0871e9a09527b1c4dd19e53d8601781c69a0b34140f840ab80620bec66f80aa9ebf081c7aec02919253d6e030805d06f13d6628a82211a11336e66d85349eab132c7aa4f5781063d3a7aac4a51e4a3d4a6ccc50f09ba16546cc4f53805e324a7a8c3250cf93d3e28482591e9b3bbc0f84f4b80aa1334676c25919da075223ec47d090214d27a4c6e90cb53d1e04181f08c8300e408086409e8b143c2a34cb98ac60c441bb43cd879a32e46ef4ebb85863aea7a1c43f1ade11a27a0cbcb186208646294c1d83fa080c046823e860f00fc25b832b060d306628a84bf044a1522603cc1d180e161c60c4f3f8446010c0604b8f88a20c22007c00f003603025c3c4bd0982188a5c2cb8703ce07840f58b84970f2e1c0f481dd171d308e79f8c54970f308c5c34f3f987a084c5eb4d039a0602ea79acf3518793cf60938c108b973cf42e58bc7041e2efa2e5c2110b953cf65ea8c3b041a313a79dc009002a052a53cc5931a3d260e00e8011018122c64588983014629e279cc18508693cde25f81d2854f0a9c6284f3597ae083462848cd9e6a029c05088cc9e6b222405289ac8b97086461640e188a2172c0708d929e670a9c5ff4d419a8217c2798c51b03f9308e0f18c22831f10242748e1908d1061e0c38419031d3cbe20484688a7f114429f85cb0c41119e21d84669e5b0114320c0890175106e04680ba87d716c41b885a885df011c02583d282ef125424c856e82eb009c7168199083605b40bb817500a20fac0a282ef0c813cae630811d17a13ab63a1859088ef103c2268476993b0d042aa835f1d5a18ba19fc42708520af20aecc9d02ba06ac19f843106260de20aec3fd02ba0de4719c347004506a6208833c834f07fc28d85150b5905f6020804507a505660ac8e3302b206a40d3815d02f936f66de863c9e53022406e4f27881611a2792c4ef02f71c34354415982f605640d2470988721c22722cbf305f5027e0bd8e44800f027c0034f2389de01b4790c6590e593c7e1b883b49e3b00e405d4f1b87060d041b54db39b660d7a78cc5430c4d39360ae8e4c9dcf14847734f1787e218e278ac413075211ea789c5290bf61862788c413074e11ea787c4970a913c3638287689e171a943304f098a621862783c235198a08fa782c543047d2d265a48f071e0a3122783c20704262f1a782c20d17952d266188b4918593c0e1038215189d36161078c52969308245df44d5881213524aac1511b0a38b226ac405081a2552269c4d509a610024abc95708162d2276bc4b51dad3c060dd820703913bce2ec8ef29dff17bc6a0cd4108cd3bf6206871d1b3a17c41f481649df70aec65482b69df3002c0ff41ef810e07ba77bc3a108f13bd611381689d7b023475e4ef3880a16fc2218dc29de3104c23b4eef8d6a1afa776c17308960632775c30b073a0cf2774c39508d53a6e21f8e9b0e893b3676683348a7318e431d85e10a7235dc2e686229dcf15442d44de78bb205440b68de69dcb36746d74ee380d6058a770c5bf0bdd3a6e388868b1d353b7e38186889dbb356c30b40078146027417d86e9000d3b6e04880229db304f43b74ed78966188a032c37500ca001a76ac13d1b7d351609e844502da35146b14ed3996a358a768c42508e53b3e04681fe9d9b00fc1844ecb85ee10d2764c43908cd3b1e2b283769d8b0ffc0d54ec38a3e025c0ff4ec182fe35e275fc5d90bdd3af624481fe8e0f1c1c37382fa9d7709cc30682ba9d731a140b34eb78c1615ba75accdf05f53a3e0648e8f06d53ace294898698b3074c00481d697e71ba4354456998b20f1c5f945678ad2159c24f4eb1897a0c1a757c16d03293ab637787769d5717ec3814ea98d1223843788e919d22064a753c7571d4b36442344ea38c1a18fa750c3fb06793a7e18583769d3b10741af4e9b82da062a74cc7691b2211aa29cc53f0a713a5e1a087029c9f011418247099c9e0f32314c607058a18a2357c7090d5d3a5628287029d2713141844e9187ce))) (q (ReplayFast.packedGroup 6 0x302c5fe85bd0d9200cc6904a7f850a304253dcd290586152c60f8a7f168614ac53d4a7f8a5229fa770c4051dc141ce349876b0d161b5434486cf11c2112c0b6862b859e17ec6bd83731ab20aac0cb82e7055218642dc850502aa021c137820b0c5541c61618c10976f14c40538bb6a08b07dc15f46c5a08a1b12837c24705cd37160b6844b031a37140cb4db581420632362c6c508ee24c44d381511b6a2b42834c24905d51b1683486c51a5241b669e899285df017406c417d860233640be82ef009941ae161898ca0d31b144774cd199a215941d08425084e0ddc1fd86369d3b14a422580a30726063434786930dda1dac74e46c58d8a103469e90670276304413e82870506302c6108bfd0d9216f434386a1039a3c4e1028d2905951b16608827d050a0a1c1418c0b17e230845fe812f0b7e16e401981430d8a09ba73fd0431bd23c4a1aec3411cfe0d72833ce091b0e416a832c40905a617640a88fd30d3e106638784191945418e2049058a0b705b482d4dd188863742811c16d031a064c175809b2045418612682eaa0bf110c6bd469d84a6032434e505d8752153a20cc41908d1416e225818aa0b310f423450578da21aa277fc4091dfd39de73b8d3e8c5718ac0f85055888e1c0c1a88618a0a70b3c547435b888e186420e835aa0a337640c6504f875616c2754c0c906823aa40c64ccf999e21da73bc6d707ba39da826c4490146094c0c6904b9be20baa824c24f05d5411e1d6847a9d03028c7408e16a08b176416985f71ac1410e16782e4a0830934174503f8bb2063a81ec40508820f2281dc5210b59390e2f48e42a073094c5695037844602e2751c24d14750b662f382d91d450c0e25e8302a0470314811503586160e7c7e25033888e3c22818c5cd0b8e127a817c179059e40bc1ee8d3ea05f0b3c0bc82e51a7e39dc36b502d8742319a815c413073611ca814c2d31261409e28f8348a04b094c1754cb1870e32c280ac2d31c950da60648341088e116c0bc82cf0bf6065c1b4869707c6193273bc71d1ced0d8680a8360a04709040944d0b881e342a810c41306160e6c19b4d0185ea340280fc24714ed40760528bde9d9b0e6c18584131d9a334a58fc3a1163d406e32f86549cdf10342ec82d31cdd40661c980a50a5a0d7a668c56507423bdc668847286d3116c1b443df87be193280bc5e70c6d0da61a080c9070e0da40c983df0c9a1a5a80ac2f9202716dc6435011840e30f227ac4b309e91a5612784e90d29403e569824f147540362df861682eb0b4c56c416582a2103422d85d905a617dc3188fa30ee61ddc3a7867f1a8e17bc69981650b7e05d27d1c8e11ace3e8a805c6011e312cae1a086f10e060f7c68c4aed96562bb41698afe96570b3c16a8b2aa0132a6c803c2cf151140162448541040608e2248c48709212e4e24a82f509320bdc5c94dc3880a370a801c0892003015c06c4fff89d2306a749c04b1d253ff62ca86369cdf17bc3a788e11ace39bc716449b891e126c2a44ffb971610027fcc09704053c3e2458f0e9fef359c65f4d81864636026e8c4051ba13fd628a8546892312442a34ff38a2a080a53fc53114fd3fc602b80729fdf130c1158fa89fdb179c31e4feb897612f41ec4eab88b63aaa7f4c521047532de2ec8cb69fcf117c1858cfc9fcb32cc6bd4fe38a76127a07ec06301f93f8629880a506bd3f7e18580d09fbb14c430a4f2788763c9a3b0c7610bd932de0a88cb69faf002400580d899a7104c1cd8d5c8d370b4c7eb83dd19a51a560bc869486d30d0406481930d360da26afc2d31abe3f4e4708d671fa53f6e12382ea9fb305e41678dc89d3b186420b8e9c9faf176416982e91b921b4c210876c9fab14a430a4fd385a63e8e65f84211c5934ee1688d3b1999329616781511f4632946994fd191c2359c0cb8421197d3f3e20685f09f9b1bbc3a34fcb85ea0efc2004fc98a5a16427e3cd1f09663e6a7e2c33d066e1f0625b83088c8f015c01c80768be70ee4220864c890b1f043e1802280e3191c242406f80de000403845ed8bda0f6c2f94eab82f23aaa72ec39f1cb90d9e2ec85ff0aaa0d9a171c24905c53f0e209839b08e93d2e1d1847507de0fcc1bc8431034523360f08f4a916323344584fb9888e3c4a70bc4491c2d381e2068e069ebf14547dc4f3f83ca3d7a75dc2d91d7536161038d8492af13544ab4cbd880632f26a9c16d1aa529e62688a789d83023479f41fb812207ea744c15f1d11072616b8ec0836f06dc0e4475d881e1d721e8c41107a133362ff82d1197d0dbe30382c51a0d0c566668c6706de0c5426d83a70add09ae13582ad03da08ec14082389b6b112c6da4d738bee0b4c6b9469d8d3a065a719c37d06f60c4c71945e18bca17846b58d770c7533f61de8cfc86e7238422d85fb1ab205e41f18702812710d404983729f8305fc0d14c9d870a3272643c40f089a364a2b6c2f709320bd424a83a30ad9321617982f5092a123420983a909ee0cd2613ce350c292e666428c5b0afa321a2b6c56d06ed2e4e2b6837e970b20342aa88228e672e145cc8733184e07945c94fbf87d206527decc1d046d3b1e3038434987f0e9417b82f51d8d30ce2a182c90c452e665c28b991866076c61f4fbb82e618727dcc2210a9138967128e2a81a303441a383789f6f3d142a385110c6d09d61c9827499d7) (q (ReplayFast.packedGroup 6 0x1862575caeb07163a3a125c24b1f912bae1f3836c86eb16e41ba4a4d88be32e424f8cc11b4d23ee0648e9086230c4420044f789a613da29fc40d09d2348c6d741298a7e04a422784ff11f62a4a29fc8fb0a7e247a34ccf1707a914fe29f8cbd11f604a452d8698907316dc75f4699881a05446a38699026a04f467c8aea8d3305440b6876f15da255229fcd2911f632f4094816d0a7e1a6441c8a4d16222c842748449027a35fc6a645f3869e17ca41cc1511db22a6234cc40d02da1a645828d2119f11a660a88839152514fe0948601197a23ec29f8699059a368234cc15102da38b470586991dca2c8229fc151197a23ec094853f16522c1c41cc76f026a33e229fc129197a23ec300853f0bce18e431b82cd1c1620ec41c8e3f04ee35da6a1c3d507b2104433e45e18bc218e2575cb271a862baa6a3cb0d1a862b9a690c1352012255265ec8fb132929ee6b08a7b05c930860a88d3e98370fbc1bc4bf18da21ac25dbc1351b152cfe75286da9647176458785f1082e3a9a587c5d91c352bd64c98d3d11dd2b1e70283d4838b07140e082a294ff0b942ec8d6114f71b543458dfe91fb0b3c0bc875b20851a6e12784e90d3523ee09488fb089e13fc490812911fa296e1628c1091fb04a447d844f09fe23f252bc5cf1a1525fe2db8d0a91f723ec49488fb12fe2b646ee8a3a92ff34a44bf4a4b89d228ea4bfc8fb12fe24a2522c2c9182125fe47d900902a234f44bf8d3e9363077c7b6497f82da26c247dc8fb12fe34a48148def11dd25fe47d8409123a26cc477494d838a070c15b48fb91f625348328151081204a4694897f134e3b64568497f82a233e409a8e090ede36744f087131e4d253669e894d1e4e1d144d6494d82a2102409487131b3a382409a8cf913263b6454349158b9e378247ecd3d150523ee47d8aa91242325c3898d9d02a236bc4cb48fb825223ec4a688fd167d23ee553891502520dbc47d89b3126a41947058af712a30b346ea4915881210344a648fd86de34f457a48fb91ea34f44d548678bf6110c76e4193897a12ec6c941298326050c55088fb02da37340a18a9908ee04a2136c44b04d904a60a18129153509b629886c50257376430c41298252050c55041298812050c47d812b032641643898d9d0e221a2c38788e1087a054476c8b0f02522c8c5ac852911fa307c7ff8aea8257050c095891e8327050c48f412b922a102447d90590e263674388868b0e1e23840b68867087a050c0a881670326018c062826d02562c4c6948a4b207e2c62095c3ab1b2a04aa136c40920b21c4c6ce815102ce05b438788e10326014470582cd0ede04ec09b841101ca102482c87130e3a1c44345843d054a09cc605826d0d96196403689510b6e0a2c2f681e917f925461398135054a0f546ca8dd31772029c6904915881223ec82c87111ab605b4433814308b6245449f89330bf63ee44a883ab1289245647d8143152a102482c87131b3a1c44345870f11c210f40a1812916b223f45778529183e124448a497d8b6e0f5a48acaef14fe291247ec7110d1605b422d85fb20aa3bb2094c16d1b2a04a247dc1431329219e0a18a92825305b40a881670326018c062812b0252168c12f8bb714c920ae7698eec8eef16fc718467f8b9209da038c07104dd05961738df10319050e3bb8165028624bc0a8840d1cde37747e985b70cfe382409a897d1b5e342c52b477782ca050c3bb8a5b20ca24523bbcddd125d1b360a1892e82cb05940a18d3d125d105620a818c82cb05940a18d2915c91b1622480a7031917be0a18ad6832b2b1c06488c482cb2a3c0a1c6c50bde2d640b290150ef21b743bb8d470ee2356c34585f705a6116c0b68d530896063482d8dc5032a38b40cb864d05ce16fc30c802d0102085c0aa8351028619ec05646c98886192e2df8d7a82cb40543bb8d9120c6192c1398c0b037a059447d464ba02a1ddc6c890630c9634f447d464b9056059449b462b9cee0b922f7c8fd0c56219c8368d3d081a05442bb827312fe4164389871d1b3a38240b38027181604bc36486cb0d9a192c38681450b7e32f461085ed0bde128c14585db17fa07a4277497f8d8a267a433c62b1a7a10340a8816d0896219c4bf90590e1e1c44389871b11c21a2c6ce86dd032606340b382eb01d2018c81188b492ff1b140a8816d201234fa4a8c44b0d16356c0c6861906a20d5c5ab864c90cf1b141398d3d1a52219c605462b92a21b144bf88fb11e2102482c871b0dba1c446ad870f0d9e238421e81790c5525fe4bf8409123a26ce1678f4292ff1b1449449518d8a34a44ae890108124164388868b087a05b40c68c110586246c053895092eb12940e648679822112c0b681bd02a2103483382871a420a0c09d81370d9230845fe86cb0d0e16f435081cb04860bac36986d50dae1b6c470868b1b3a36440c9818d02ce418c028808110ce192247ecbf114f623f44918d3d135923f653d8bf111fa14a460f8491088e25fc2f38fb70966306c2748e7f12e923f64d98d3d11f92fc653d8bf09fff41c42a54bf19a5227c45f88c1f0a5227825f8cd2913e212444bf4a7f9a3e3ffa4bfcd1f1ffe25fa53dc6c520e6304453d82cb040a29fc6908bf0a0e7112c0b68b591a7a41cc0c689231a7a17ec0b6845b20aa418c49450558e1e1c446ad90549a430a1c13e82831842) (ReplayFast.packedGroup 6 0x146284cc627050e1882708c4771c22319a84bc3a718cd425628785970a91424e74780dea1230de42ba4fd3896e36da0fac08706ca3f4c0fa4f4d853e100259cc4cd09de3d3459c466f8af6133c1b280cd0ab61b44337508f8e16156a68ecc1105063472846c117017d347668e8bfc80b301640394fa7825e3e9a68ec20f17fd23ee2d08d1c89db133427648e5807e3ac243cc879014a029c43a487990f2028447b4895814a22f23a5c74b014202944ee474b91ca029c44a46738ce22ee4604820917fd19c610280be806b0f1c01a8415825e1d2a07fc0c902da028412380ff0ce219cc47d868b0829422e8258186a113198c0565087835a3592842c2d317cd420e209839b1da23a7a5f9c4b105fa2fcc0db406980ba0372032c06900c91d8e222813d059e1d8a726ce4d08013f861a08fe087170e2c75f42778c0609da784c44b1e110f2e09e83caa10306c40944e0b85a6382a651c15102da0b4c651507f9c6e18621b0c68f0d261bb43b586190c2a10741b0507d8d8a1084819507b899636b26fdc2eb1bf6058a1e6c13d080e0f320bec14902f901d601c8075002602ea0c4c445027a0622701ce03030d41e622480a319613b7e22c8445077205cc71585ff1dbd41de22884349ae705b46b9505f8a422eb2754c16d05a6063434488e11ace3abc1f48e488e0b17ec1dc85bf0e0a1da482f451982da028c1c38ea8869314641a446778cee1b6a27bc4b909ed41d625182faa0b705fc30682db05793ede26785091f6d1cee3928ce51672120439d44ed83aa3d3427646358bb218d2781c54320b538d625985469b83110c2df8dc09b3f367c2344e019ade358a6f2c1351a15374612988c29b67090c51e4d8599be02c2615c211185529be53789169a730b4c0b685f71ac20fa469f4c3181462eba537ca6f186229ca61dc135030d30c64c08c31187629dc69c8a6302e6057c2f38d2705ba38f4219860b1fda29d40d583151b9a29b269ccc3b1a5229da61dc981187629942ec8dcb14c634e45368c67074e299a146c28d190d34e609e84451bca370c53a85b71a33113c30382c50c4930c64c08c3b14ca103461889fd035e34f40b683ad14c6319c5368d29027a29dc1698954987729946188c3b035a27f469e8a6314ce0ea47938d2918ce113c53b8a6d1d4e29d261dc98114d229c453288af04ca094c7004c3198623c445334c31986229d42278ef114cd30c65388d3914d118de6948e771e6218da616cc2d1e0636146244c2d986230ec1058c2c996716fc6a88e351ba1157e2af8e9e8e7f12ac10c8f5287cb112c0518bad0ed21a443778db284eb15541c685f704ea1cfc3788d671a320f943174b0588962c12233ccb308cd32862fd8ca09b5710246d54b3f967e0b9a839c2c920150a3e11d828f0471394603081d6999b10247288ccca0db17646b0506798f630f41078c50a0b7181c16386268c93192435c4e478706119c723870ea0ab18ec2f38f6305451c1e176870684af095c36086451edd3fae7f583d907aa10446db4f7b8a0e3dea81fc35305f540a61028548872f15ec1b2839683e7141c0f9502386563cca80ac2251f414026009800b00e53ffe2be8f909ff315ec7c84fdf866601ea196c32d09f93f662d9826e9dd300ac774806c9fa7033433686b8839712940e546b18d621aec7dbc1d5000a07c27d1cf2d0c820cda7a5c43303553d060d68f149e6712dc27d4f278752104c239435d8892342c643813505f20d740c34ddd87463772609cc131e66302a620c1db03ca310278dc34506fd35ae26e80df02ee15c42b78d27091235aa68fc4911a3d276621c843b087e2762774cf9d036d35062048d409aeb05b46ba44ff835a13fa6a4cd491a153b9651d824314dd1bce16d817f0de616d41ff8e5f03553b7665a8e389d97014401280e700d93b1625084cd0b0a13ba73cc4b10d46072a101c09104052efe0a38d0a8a3b39e45df409381263b120bec41102f9080628e82009d7f3afc6b48ccc8edb17dc169816d1b920b9c1f4876c9d7f1024236436b8de2359c1b54ea78b7e39ba752c44b0d16356c71c897f1af53a46344875f1c7235444bfc13512fd3a3e1bb837b0626036273fc1e71ea539e673c8f4104262f5273cc219042a2f2a5dfcc3b177e3d026c1c6011b0539de28e81fc91f71bc447088fa9ce310ec1c8846a9c8f115c21d8e9686db1144300862086d70db41b583e51ce1390669485e70406147431b4ddd81aa37740d6842508520de41fe81a29c7f0094250835905f534e63098e408e2f094c38b8ee89a4314546844179859e05e42048ca51c5a348447080f91a71386e2df8d4a9c0b04f43b1419782f20b3c0cb4de1887a2c426eec1ad1e95191e08086468a3f147c7fc450b8a0e142a1e6c445079937662068e789ae710f46b94aeb887a3f9482c463f85a615545f342ef81220bba0ccc0c90716066423582cd0e1e18fc47086f10aa22baa0ccc38b08d606643874dc59dba1b523b6c76d0da52f9e4708d670c6618d42108fbe977f085c5df4bad8bee18621f3cbad01e62f9a0ccc6f111c203240cc819707ce391a34fc40b20b1106634f8151081217647d184189b4f0e7c7ef4d4789e6351a6d0c043206d36561f982a29a9b031478d4d4789e2127a691c3bf1d9534860a88fd8997b0e542364b29887a4164590ccb30c312c462fd8b058a56)))) (q (q (ReplayFast.packedGroup 6 0x1274010848d10621dec41485d3029616fc09e8bf88ef705e41e988150fae114c416828d10661ed43cc840d05e6321c2db85d4851b1ed43cc82f31c7a20c476a828d10510f4e1e987d7003a005c6b2877b1bc51b7e64786df19051e161ff8e7a8ef706b406e43d388a6201a148cd9305220f4a384c3c71761192e09e870888a71f5c1ef84530ffa104417982f50ef635943258de28ef711943b2c1b51ac9114e2298d230bea42bc40d88051c362052229c4650392114a3a6c85f10e61f3c76a87aa8dbf0f1c5fb464b8222042419b45d58bb2376c3a644858b7e17643b2874c877f117417b83bf089e3b1a0bbc17705b110de2ca8bdd01d231821c6c14b07190f7e0bc87f6871b15545f790bd0f2d0e2e21f8dea867717fc73a41998f0e32144304179886e1ff43fd880303320e340bc84110f2e0cec3a287110d1638ac402433b88ca0044010801d002e1e342428439216642d466687ad0ed21f3c71e864b0f9505e6232833b0f1a0e2c2f390ab03621eb40bc81290ef90e2e20482f305ea1f3c1c582d116460eac71d433b85e605cc3a2843f0e1e1c443898ccd11c21a2c38e818b026a0f7c19d8d3d0fae42ac2ea85e7193225f442f43df8f5611842f38fcb215605346ac8790871b0bcc17a838d02e60f7c23085e70dbe0eac3bd84131b723f2c8558337084e113431c814d00c60b343c28d3f0f211e1684f8ca50fb51dee1ef85e702e61dea36fc38d07be179c0b986df0ef71e8c3bd841110ae1d8c6e688650fb91dee8558d3d0fb91b7e179801105ea005c20983a721810f7e179801105ea005c36f8413074e0f7c86046df9b9621a21efc3ab05e60bd42098e1f066e1e7c0318dcb1c46329442f87e9089a13fa1c6c2f300220bd400b87c50f1a104c1d3833700e634f43d681ad208d0e2e3be838b0f9d066621b87fd03320e343c680110042200c3fd87fd086e06641c6801d002e1f1c1c4840905ea11b475f870f0e221f3c4708d5b08c2179c03e87ad02be33f424284390c961f2c30087a6871b1d14388868b071a38ac3cb438d900a10fc0b987450e221a2c0c5813505e610441e983d708a216dc718881a83331ff40cc8c85100d0cee17982f50675066621b87fd0ff6200c17982f503320e3436f83df0f0a104c3bd833b9c5604f4711868d1dfa018c19d43df8dbe0f7c43087890f450f7e36f841307be1e943b18dcb0fbe21b42f390aa87bf1b7c3c487af0022126400e848d0f520f7c3ce47af84a634ec20987ab1a5e180469381ae8f1338ac6f890248dbf1f143be87c7093212343df86df0f121f2c2a385bf19191e26220834104a60bac69d86d50f9e1bac6c1901905921eba36fc253078a127424685d30f1a34f43d68d3b1c7a1f3a1c6c199071a1f0c6ab87c4871b10dc3fd88030022126400e848d02e60e3445e885904a634ec42f884d0892028c1ef816512a221721efc44b0c2605cc051852907be02ec2a38b52871b06644018011003a355c4308785071a0ed442780bb01462f72235c41108d5066621b87fd0ff60bcc0cc86df0e8a10fc388868b1b1604d43c487c90822430a3e4c7450e361b7445e902510b11e2621f87450e221a2c6c581351ab620140b982f308220f5c2db8d510f12385c42a46df88121f0c3e3877d082232f43888d5b08d61f2c7dc87be88d70bcc7f24199886e1fec40184390dbe1f1c3be8389199a11ac3e787111ab6192c3e586010bce200c21c81990f5a1e9e0bb8e828dbf10e40b987450e221a2c715818d0ef6028c3ce44378ffa1b7c43187c9086e216c3d38ed31c551b7e3d387fd0826200c3fd843710b61b7c70f886b0f9238ac3b186890fca359c85585e7217221c236fc7fd100610dc42d886f0f92110c2fd83b908ae05cc71586890e060d04429443785e610dc431875d190e04d42db90c710de1f242258e390d261dac6bd44378f4e10441798437026a1b7c7f2c4510b9e364a36fc40b10de10f482c86df0f9110de20882f307a60f5c3e4843708a216dc6b18fe510dd39ae16490a287bf17ec22b834107bd355e179828d851a1d723cfc7a70f52112c17987ab0f520b442ec8e6b1aae404c3cf50c785e6173c64350c598a231541058c7a90cb38f443250c388a20f4a860c073066d32ce09e8cb2a17f0eb40d6854e9e970b74693815f1e9542f609e8804a17717ec2258eed1c7218640168083015a339c5b350798d1e1bb483c50b985a217fc2aa8632a16f1b5417250b380fa23843878763216542d66c886911c5642ce64b87c4a163362470450af8c0e348a856c1b10285219e77085bf10ce1d42691c46302fe348a855c46302be3f2a7f1c5411fc542a62278472a14f1b4435d466f8a0619ba3b7c43f031e0fa43b747658eca1c7477050a5806202c2648c289192208d2786c407159939ae72585bf1cd5171e2ff8cbf1ad23cba1edd05907b6392213bc5c704ed1dd66f1817f05b218343ba4cb5996a061a73ec46907ba3562732c16d1a7d1dd672f827305810f960628de287bf3c347dc436786ce0f7c3b840418a520e4c1f24019808200640a542759cfa0d042aa8c9d04ea1dd40748e649fdb0b747f650a388ca29ba850c331076d0ae615c82c08c9319240f8503b8aa240ea84fce2b1b0f361c6d75075805641d21b6c5cf06d9061600e8021030a348a84ec39d1d3d426e24984fa9c0b111470245198892) (q (ReplayFast.packedGroup 6 0x1aee04186bb0e7d2006626820d17a11e9e2968c9c8ad7090407c80ed07cd03fe2b580fe8d5f1abc455838f11511abe1ca839114a9177e25386ae8a0b0b4c72485dd0bbe0f842fb8459089605b46a9876d0f4e3aa434b8d5b0c9a1d3428284a7042e0d4435747a782da1e9a3fec43d1f720e3c74c47fb873e15ba20fc3930a52107a341c13d0d0636ba3fbc5f91d2a18623f4c1671a663c32321c2491b6505be1038c35189608345e74067830e062c0b1802502e205bc03580670c851f9622185f70bb216fc7178ee08787028c34886ef0786385a36dc2e70da61b6c1edcd671b220f6a3efc44b0726028c294841f1c2d0fde127824d11d1060e0ff8ec303fa060c21a409387ee024a024cc870092342a35ac05706e2043406e466b8af23e42334c4a900620bea241c5791ccd037604880dc84df19ac33486c70d6a09bc24181f08fbb166c2ce833c8fb712940f48c928faf014c0ed806c8f9f121c7cd466f8106076c106866e8e5f0414794429985321002355c0530e5e009c35547cb841603b42b68eef04b1107e20f842120fe0d7a3e4c641173d1f1e0b98e9c89ab255c26a8403080e256a365c6cb1fb11f160b9844b20a23542153c2a718e51826304860b1aee36f201bc0370e71119e1c784671f711f0e6f087bf9f7242ea3d4c7a917211ede69682a2801b003403b47b5836230423d4c7a918851ece48182cf12391ebe6e290248f5b3c9c0d747ab849a2902153c2a718e11ea60f48c248f4f0b4c7df8e488f4b15f43a647198956336c38c479f854a33123cec0e919d91e6e2be850306b214d23ccc1e11ed51b2e33186ca8da30b0c53243f5877a0fd41f68fb1060600fc19e46bb8f321a82240c48103e115662848f750b02132c35d86d10ab11e666728b668f2f04247f84791807e3ec23c6c4a503ba133427747898b323c7a3c3c5970a1e15ba3c1c05101da01b21cbc0ef072d01560758054872f0d4c1cb4781899e3dbc5f8855a8ee7314c5e582111891081e1038213042e082461742078ee62f041038bc88ee7082c10a8bba8e2f015c03946f781220362356c1a1021e06ba337c5091eda1ab40f8414b804a03d4036405580aa052a1cbc63f0dca1bdc1cb414b810219ba098c131029517ae81c88be8023005c38b8011073a1ff2008c01705ee0bd41bc801101aa1f5c062848d0f0e201a00ecd691cc500463d9848d100e1e04008801d100202ec70a448d8e2e123470f87fc891b005c38b8cd1104620542ec82f505ee0e841bb8551091a206c73187730e3a355c40285bf080a17ac2718ecd0ff91c5e40087830e2e1e2485484130ff91e2638b8789002d1e0e406881b0a521c5c00b87830f130e6c3fe47178e2e005c17b87890fae365c3fe47898e2e201c3fe801705ee397406287878f2e102c0a88e530f651c5e40688070f021fec3d9843f0e2d1e0e406801705ea0bdc1bb848d1e8a1e0c64287fc8f0720043d98011003a1e0405d839301462f6a034c089020e0dc4034477b8b3a3c7a3b3c0331cf11d760e08d6a877f00dc1df464b8806192a0bbc44702ed1d362258bac806b12b401a46df806e2fca1e5c407079518de2f386368c7f12a481f4073824201ca2e9c2131cfd15b61058f7a8abf04048014345868a157a2b4c44f1ded050e3098142893b2e4c00b44998ada005a24ac22b1f5511b61198f36812f025c813446b987e005a003c2ed000d114e22b8b2a84970e4c125441d881638221efc44f1e3104ae22483df083e10740958e1687bf1124051835f1d021bb421087670c310f4e05184470d16356c70b8187084204d46a443bf896239140db41a9808a3ecc0d48eb0871b15a4637417989563d720bbc3871fc103fe60380ff0afa160460b40ff980a15e46014021887e35d200bc48d092a127424c8017103205e43d9802107be1fec6b9845281b7090c6fa4021802e126424e8495091a20643fd881502f2005c3d983df004234a469c874c804320540bc87b30896005c010816d07be0bcc3ae8c87026a16dc0c58d530d1a1c746ce8dd91a521eaa010c191215a20ea00bc7fb00420f7c0bc81911006036c0bb801703320e0415890a301fe1e02158c44f1e05066622780e3835e11e200bc1790042036c0bb8e1f075a319c00b884b05a62114702879a802f036c01083ad21520fc4227817907be387c30383bf0322004400e848d002e34dc6d880e305623c643138983212a01e409641779c3e1eea06dc0db100e20540bc882320ca1e5a06dcd2907bd00861ef8177101a200c06d8499092a15ac3d98823002200843fe846b0719036e1ef8d2908da0f4c42487c710c205e40c888030022007400b8c850332214405d80db019230c2236c80302f20f7c1e9846d093212542b5863f0aaa174a31fc63f0ba721a40c885d3109518fe169880719020efc1588c7c88db0f4c1ef88030932125441e883b1a5221042b5855508d9174e64281ae88db20d43db8011003a321441b80bb0f06028c5f043d387a60f7c229cd2910450f4e0bc88150812200c1e9838908da1c3c31f87fa87a718b441e87c70e8a1c3c5c29084851b1764651417982f20f4c229882d0ba60a3470f8826851b20541e9817910061f5c229882d051a20cc2ec87990f6a174c8638829027a11146e185b7002200840a582f309321254417856b0aaa1b7a2e9c3d302f220543da87990022) (ReplayFast.packedGroup 6 0x19e033820905a638144964209925a230c3198a0f041237740338a8d158a3b7c1a08aba8c67283c84382088c63115c74b44038852368a104c06715aa08245368d708413019c56a820915a2258a104cc970e221a2c3878d670d9e100c22281730bfe0b444be82ab0552362c3188633167e020c284820903e204e42ee8b7095a307245464a6d85a6283a4b1cad500ce325c388868b14da10842fb838b12c529b664b87111ab632ec3458445125a2b8409e83cb14da1862033c06715c52b2e1268a428bbf0d442ef4ac9a03e231a1e1c3c31be52b068448736954f07245454a5d86aa396a523ce430a791e962fb86890d261e923adc75b214528b62008d2d1ca1027604e90a2945701ac6fd49ff85a22a3a4fcc2d1151123a60da8c108f4b359c3b587a50c6505860b08b8b03024112467ce05125d22b64748b048a8b028c7018544907b0a040b747e18fc22b6a3f1c5651bd91f861278a3e8a7317ec4be82170c31135629c883d1c1d0fde6e88ada82c7230c1268a3e80cf24b469483f709aa019c69384271b722ab2033c16300ce34a45168dd5059a3814507406782c6019c1fbca0f0ec62a32033c163027a11141fb815114561f843f189f90ffa0bac36a86d70d1632ec6ad8d9d1bfe061c1e58619160a0d6403343f7827a11146d786811b3a1a2c6ad86d71bfe061c0c582eb0c3205ac0b682171d7627fa0b1c4e5154e04f445683f705d61b5436b868b1b3a38ac0b1806b148d0fde12983f714b922b646788ad1c560fdc8254aa792b61352272c2dd09c929b60c38359157528b65168763160129562f382dd02be18e42198e8914aa06aa26ac4d514d92a1e25e83388a73183429c44d585ba24b41e284d509ca111456a84690e221a2c7158a8c89cb057c2728de294db24b45078d4515a9179606a85e5198d295608781b494730b0c82d45b585b616d21ffce7b05b60ffc0ad498385b605fc16040958ae63da404a4927926a05cc70b892290e7008448e483d8aca005a3fec24f13ed1efe16785fb02e60b9c36986d50d9e1a2c6ad82ab16221efa378cccf05d5101e0b68445080e04f48584677959a249c54c86770de221ca3f4c2b121451bc669487fc8cef2b344938677107a0b6c09d8a990fd22b2455a87450e1e1bc44c18e0f1cf615442b283ff158235340ad49838e8a1c440bf8acf10be3aec536483d907a072433b483d82762a6433b87e915a22b3c564844b20c61c3c3888d651bc6359c6ad81b5021e0444731903b17591fa623289831bc622f40628ab5014628e412680fa8cef2b344938a99027620f454381730cee2b2422a8ab5087e1d1438787110e261c6c3458d5b1b3a1b7471e818d05d62b3c2fd861906ae0d4438183e307c21fa46a081eb147119de69384271b722a9a29cc2c50a7103ee03582eb0cee03ea504ce631dce1d324ecc16d059e05924bec173031921a66f881868f5b1eb4778413b924e2b3409d8869039221a454c8d2910e72b446af8a0890d32a6409d87fd1c7a20f64be8ad08ffb2a1c4398a088fbf05cc826424b84963f3480c43678bfe11641b3428da04a37c43ef413b959e0a345658ab508ca135441e87111ab61ff4294874d02762a1a146cacd159e21a454c8acb124e25f42fb828d1412260c45e80411569260e8438ac892fb372c543490b832206bc0a1486982762a1c55a8a9902e6112448588bd0146063434586d510d240945a5490b95322b444858ac912b706b442a490b92b621cc485495b9a7a28224abc4e91c0e0fa47e748e99bd241a2454c5211b3521ce54c8d3d124d106e20d823690e3364473842758bb20e4c29485f7088e09d2437c8190ae921b65e88baf01e22f72279c54109e616c2435c39b08f521a645e87c71595219605f8bd690c7049c08d8bdc886310bc21882ba90bf356c345907c90bb0dfc212842f0c4918260b986c48bc318242f0485b9ab62c1242cc1ed1fd1215e6b6906290ab3a242198d268eb702841238164804305cc21f82cf0eb60b9c42a818d01ee03a401048558d121a2c47087111cf9214e0b98db490a306cc60845bd9846139e77a883089cb09cc306905486d70e241b5413b9a522b4204ec0a1030d019681286d71b3a1c7436a8d5b0d16112c2fd87af0b72362c7768619027604dc04e852309ca16f47e783e90bb6019469944e589ce13946d6806502a634ca3c2c7851935024e306817f08c60b6c73d80930b691de67318df90ef1213e0bb8e3720650ad611f823503263fd2148c67d05210ace7ca8ae4812f0ad4159809708690d9e19d834106cd21365a48235145d212e5178849973e30f40f48c78908b2f5c63d821118a120f64ec84689077102c6cf448b8916426a41bc1a9067120d602984cd1e45068e17b81a2906731543b9c77318a120c6628901118a920be17a82f706ee005a100c08d1a360804313482d8c0e39da403c08d100d20a61bb88279cbe3b0c1bc48239df2074a40dc5c5093d20662d684d10b61171622886030b8a18920fac50903e9068e17a81a3002d20360b681511b0e06223b9c20917ad082e3b9820b101a08245ea480d989e082e10b820b178d201e01c80c0883328ec5218a3f122610644fb4207877a41da0d1c3a506f105be103816e812b02540d1480588a20f6216ac2d51c0920064008c369007143c2c98d0e82df05bc40182191855200e5de820f1789))) (q (ReplayFast.packedGroup 6 0x10222fcd3b008110de0f18ec487cb36ec02043dd8c1a260a1e9c0290fb50f2e1ac866887873b54020436d9b9601021b4c44507950d86015863e86bb12942e9435b9bde01021a2c0451b010c561ce834486031d1402042e7850a324215cc2d70ee90ad62cb8436849b27e456c42098996120a0b1ce9b0081019e033847682ab094c506406782c6019c0aa80411b962a3a0b1c20902c60554146806714210826033848d033a174464382ff155d0556033815515c9058e497806782aa019c0208209049a0ad415c81631b96280215cca911a7a284a15ac1ad056a010420685d50b6e342c09a8dcb0bb2112c45a8a8507a6028c36a87510ee2061c17585f11cc60b9c1b042b5856a0bac56588c6856b1b5475288d107a62afa126c20902aa0932159c0a30569093602089310bee0acc65f87711d4a2472104c0671c22055412682b9008210342ea85b71a1604d464382f30bee06b4226840f1bc60674796819305fe131445c8465041229bc161823f04820bac51586d507a628da173c52104823ed215cc1ad02aa2afc15c878b033a174464382ff11c50ae61e986d515960baa0cec17f089a103c22e83bd04e6057c16b819d02b6183c33f424d849a24c40b18902849b06b443b892307a61b54175824d122508267ed80a104110ace168891c851b0104206816d1cde0b4c2db8de512a909be4ff8ae482b70ae42f487b682ab019c0ad8e10812f0b4c0208a7f05ca399409a86d707ba342c38e883880cf025c0aa80670082065e5458dcb15bd05be3d68a2680cf019c072815b035d0556033815502de1f7c55e416f812e2a3c0aac06704a6025c14682eb0daa3a945424067812e019c0b7895f10fa24e422581ad02aa243a0b7c16f00cf0acc03381ad10ed019e1598067125d05560209043205e1b542db868b176e342a033c2b305ce3a4436788e10bf605cc225890312460b3c22f83731ab2065c294806719420aac1a1815502ae09bc06642e7812e2472159c041056603ec0d688a28567010404b82b31a7a03ec4fb42b3808228c407dc4e9209203ec36b416f82de06b4460416f812e2a2c69e8a0c81ff2a3c69e8a1081f71c7477e897f0bd9025e04b80e5035e34a407d8add01f6094c0728c6702de0e6c55740fb856624ac020840d0896319c1c080fb0baa16dc64382f901fe0f0c55c40fb9bc603145a180a301fe03ec53042b38896094c20f8abf124601042ec844b05d61de436a86d71ab61c745d685791f9d05be2b882b304ce31b207fc24d1479025e04b88c5012e23046948097035e1174207844d02fe2c0407f85f7115a05bc63d8529117505be16188ae81ff2afc294896318f60b0c459409798ce1134207845d077a3c9c1d18127023a0a4407f854b214605bc04b851c81ff113420780fe833b0b644a640e18b9e11dc226840f077a1174300836d1b06038416485491d16144c0ce863a813f09e404f42d9850a0a1c68542b58f8a0e1c1ae420987ca1b520b1c44b02da0b4c6a985f70b6e342c09a8d3480cf112c05383610d8901060338041159901f651682a2808301f40208ae302c6056c507416380822b8c2f382e715c2112c55d8811102a01f4226840f02c62b6c20f88c304120b3c54682d90aa20ad418a8385155a2b146988fe7171633641809020862b14a4225859106b61d0215ac04115c62aec03e82e715c2058c3f0420982da30844964163889a103c6948cd1151a11cc56283ad06d2230a0adc15f0bce0b746938fed0866182c18a81aa81ff0b0c15a404185ce01f40208ae1141e203c409844b02da354c2db8d0b026a062c34480ff0a090106173807d15c22aec0ad8adb08ee01040d688c282b724b40af807d217e230c0518545059a08240ad80c502c6028c07d8a3e8a8b01f41738ae10bee42dc1f2c44b0d16356c61d8d4885cf019c56683e505ce01f457183f78b9e321c52b8149089e0db43d68eb087cb0b9c71e8ae285cf01f41738a6d125a283c55d816d1c5a112434b868b158e062a0b0c60702c2291a173c07d14ae01f422782e7118613fc55642e7826a28a456d8abb01ca0fdc2a283e505cd2b1e09a8a56945301f470f8aac85cf082454682e70daa1a2c55d84491b15117e470863107c63562188c45f0bd20c4203ec07d12591d362a885ac80fb1d3403e8ad500fa1d34514816d158d2b567058a0e80fb01f4571474d925a1d3403e8ad515c63634546474d9aca0b5c0bf8de3036a0354088810f15aa07246b187111ab601f4588827314e62b8c290874d15c129ce40c85ad0aea146c30882c080fb29cc56a8d2900f929ce52a8ad51c7a057c16e85e7087e1184033867715c224b46b1870f0e221c6c3458d5b0dba1394546817312fa0bac2fd86190a42026c36783bd042e29cc13582a3145a1044556407d925a358c38788e1141e01f45464b1195aa24b456d8d630e361b748248a3e959f0b2429e89148f4b34e4567476d84a6231a282cd670a090ae666082b9093d03fe16987a50ed9012664383a3075201247588d81090e122407f4b05859231ca563c2d318411ff63fe8a0c86bb16dc1ae441f8146107c74e416b885205ac5634b01877a064c6784ad183be31121adc68b0dd6356c1ad496390be1b54834435b9faa16dc294835b0c3118ce1bc801686b70d6c6ff82f919ad08261688a8c80cf24b403380e502c604f40338a2b147d) (q (ReplayFast.packedGroup 6 0x5b46ea8277059a1d6c34e81651b920b24051814d18222dac3138ab30ffe11c4188853c82df019c09c80070aee012409d844504a62afc05189d9152104e609c828d0bce23040038191012e05bc0cc428d8272025c4758e1f11c504e60338139000e064404b8199089e117430081850bce0a3415890a30c6e09940d786728563025c3008007032206642f39017051a09dc6e3844f0592360c2e682b10ace32bc42342b18f5a0eca146c09702df18042278ffd213104e656f8067000e064404b804903320e8455f8519168e2bec3b18952813b025c158813880cf001c0c881af14b6025a003c067000e02741b68a00813b0274851816f0aee012409d8067000e41a436a868b120604f40c380a7140d0276033800702de15dc04e862d093228144818097089e05bc2bb80490276010403381410b6e18a42098405000e176422e87d304ee14f44fb853f19d205341668e43085a35e204ec067000e226c0b78067000e15dc024813b0082240c09e809d13ed05be0338007012e05bc16d8e1f05190b6e1b68a1682df019c0038a0d009219dc0338007012e387c0b78908851b0db450c416f9a3216dc0a04007812e113c1b6800709fe2a0c8438006813b176477184e90ca21d647e74007851a012433b816f013a0db43f988b504a6001a0b7c097089e05bc27f892082df0a340b7409d813a17a4146c1c9012d06567fb86d282df117c04ec0971b520db404b8e1f009219dc04e81410b6e30cc68c90a3119620940b7409d812e387c04e893482df091c00340fb850a2ec204ec0970562428c43c80fa80cf0b6c1468173012e0654024809d0276019c715861d0d1616dc36a8d8320d239aa033c097089e019c793816f12110b6e04b844f00ce3c9c04e816f14490a3604e816f012e113c0338f27009204ec48181410b6e346450b4195942605be04b80671c7a025c22784ff156102760338097089e0eb46d48e1f21520fc404e860108d634dc2b0855d04ee1f640abd0311c42188204ec067012e36a4227816e80cf019c0ab809d012e113c71e87ad113d055604b8b050eb502760ca809d009219dc04b844f1baa38f416681550f5a38944844195812e113c71e87ad142d02760248677012e02740b98cd1002e18042278e3d202e06642b0855d0b2a18842db861d0f1e40c204ec0970c02113c83990a3048e027417082cd1b6218ec1f890a90b2a426204ec0490cee1b543458f8d0139055e0ab88c71592428c0248677014206520abc157118d0656498813d2115055e033819502ae012433b8931103a001a0cac097009219dc70f8c330b6e2afc0ca88d11f7621fa0cac94f079a05cc57b4141888a123c0204067812e050403390a31592091c124889b0efe230416d84d480cf05040338445012e010415882c7199e04f414685b71b06055e3b68ade8283025c69480670392244445087e7000d04e685180a101f70b144324097812e03ec16981391c0a34e449741398092025c3d280fa818f010420282d302da176453d8d3f0c56358417281410272055c2dd85c10bfa1b4c36b8be71fa21c74063907b0be103ee0ca80fb012e28440d6836d1aca2a3a0cac0490cee03ec2ad88c481f7025c02484850ced025e033809707ee03ec82988ce81f703ec0ca809712b62842167c041080a04f47044195832a231404bc067032a175404b8041080a05b42df8d4f0272050422d83c3088a0ee42f6860d0f261e54495891d0f7e17ec16786c90e0a1f14124875f010a23843678eaf0556055c28586488c1b010422283c302da116c668891d124a1c141a089228bdb019c69480968bab019c0ca80fb078617544ad89028bab0f0c43b43f79a5203ea0cac5d507ee18342f680e50082065456e8a8f0d2a29020cac19119a2037c0ca81af17c9183669485ed95ca17561fb80e5121601021fbc06707ee156e3d5892f102e001a247c13d05190fde03380fb0786240c69483f7078624ac24780410b7e11142fd87ae891f0f0c694891c87ef0f0c02085bf088a349c21385f51b72185c3b48691124d0a3637d83e91b85001e020813d088a10146fe82eb07d2053c0a986d51b861a2c65d85c1030e001c1b440fb80ce2b9404bc3c31261019e33b8049812e01241b6828d0c1a2804306844d081e019c52b81350bda01241b690c7077a117407d83d109fe057c72183f7214622c4434906887ef09dc3fa81599c522b3a07dc60d00920db454140e18b023f3a024c0410bda025c033804907ee038469e80fb13f50386033860d00920fdc54840498c1a17b40338a57029204d42e7855b218e103c22680e1157e11242ea84ff035a34342a7848f0092056412082cd05d21b543458d8b15ed1756033855b01c22afc224860d0bda025c226840f0b9e364c17c8a57026a18fc4688d8b0d161b542ea463f8082028c1c987df1ce61d443408957149118361b780668bdb156c04b85ed051a28342f6836d0ab6183454545ed80ce156c2f683f715bd17b6033855b01c22b7a04bc0970c7e17b222fcccf08be247231fc36d1239025e2f68097120618360e480668bdb019c2f683f7126117b6033855b01c224c22f4c36d151517563b682ea8ab7019c207844d1b72173c52b8d931a1a0a145c344cf899e156a2e9c82f1c651516250866a8a27083c35d439780560e5a242c48500811416089877a891b15fc7c544839bea) (ReplayFast.packedGroup 6 0x10cc0da8d4b0c3206ac2db85211ed2040c1478d43047103860208021013a0c0438d86dd05d6005c389871d0e1e359c070836d15be412452140e195162a442ec80e11cc502560248273058605fc6f18d651ba60aec15b894d036a17d40fb816501a6352c0a385b702660f64149807d8096008a00bc07d0042005c0a780fe80fb010404e80211c020b34180871b0dba0bac12083c30cee02542bb87131b3a1c743888d5b0d161c3c367843f08aa081400380170362050c0a7815302e617ec7768d510c321f543e8809b012e14841358fcf077a179c230840d13ee07ac50281670822053403e41538082001c0d881431401053e6948094802f025400384e5002d05068328a10812b027404a8b5b000e0c043888cbb0d16010421f80211c0209bc152827305860b7c6388677037a3b6409e81410b760e2c1b4814f02a620ec138817105da00ac7064095800e0274180871b0dba1c4c38e87111ab61a2c3878041087e00841758e0104820b34063819502e63bb46a88d5b0bf61864290809b1a7a0a942bb86cf08aa08145098821103a057c13580971f9e138c2d4828d036a0254609428da09e2ac20cac0c700420f0c33b800716b60b7c54840c780820084180871b0dba0bac12087130e3a1c446ad870f1ace17640ca84e31f9d027604e828d05c6008469e80071416001c0208fed05ba057c69388550866182c0da81ab01aa043c2b784d1018e2b4a171c0071a522a22146c09d000e0a34170ca8906da2b62146c2c3182206d40d88de3201e043c62a409d813a0a341528021000e34f450580178bce3fb416e815f1a4e295442a8565038a10cc0da80170bc206ac08181d1019e401216dc15f05ba179c7c7409d851a0db404e428d8042001c16d8007051a2d6c54482df85861ed40af83bd04e60b0c0bf8de31aca0b5c15d81b5021e25346e98d7d0c1e059408880d501a6033c084810314e6051c2a082250266056c1498023079e013216dc67707862b5a146c041000e0b6c0d8828c85b7001c2728a88812f16e46ad80970c310b3e01085b70b9e192c33b42c78c020b240108c331a0e16dc0a0867682d73c5c0b542b9800e282a158c3c702750a362f78a0a8333001c2f78040832b2824020416f858e150c6534165802e03540d1849c818f1d5451d409d800e2b62033cea3117d008600380210362019c1468040804301040108007013a0ac4494409d8042019c00382a51aca378c06a810f022224a421f83010e1e1c4416d8d5b12560b5c0bf862d039209cc0b74021926238f40108007018e24a418087111ab61a2c21f809d123a14e4497409d800e120c494402180420ae4498406780ce059404e887706021c44345843f059d059604e8041000e008448c887b121a0284123816d05a605948378417032902760cc804080cf027403382df10ee0c04388868b087e031c429887312090b7e16f8d2910fd0b7e03383010e221a2c21f809d059f031c6da816d1205031e0108916813b001c0da8021013a10fc18087110d16031c42a887e818f001c0da8d650042215448d8853127502760da8d6512ba246443d8e3d14aa091c1658c008043001c020802103620a34063809c80430104010809d00ce0c04387843f199a0b3c16dc91d1bc6031406a89250aaa0daa167c04100420666033843f199a001c0da8d651239027604e819900820084158c43f199a24720ccc09d0042001c1b68936813b001c04e81b100820a3403383010e361b7404e8021120621dc1699041122502760bf80210c5a019c21f83010e22356c04e82d71aca378c06a810f022224ac1398d7902df24bc82f8a72813b001c3b24021813a0084033816f000e06c40208199051b04a448141998aee333c21f804108121ecc59f416f800e00842bb8931013a01040af82dd0bce349c7f688550866182c0da81ab0206035408782030ade137426882a30eaa09fc13e884c818f019c180871b0dba15dc378409d800e00842bb893105861ed4024c78507fe39ec2da8a390bca06d2010c049013a031c010816f0bce180431c82cd06b505be30080070f421e8c4ac90170ac215748188c328043001c0c881b1008224ec4ae8021025221fa063cd29126102760208007032206c436640498092001c04e81b11489027671e893080930124498806712060b742f3815f000e295448e892f02e601043a287111ab61a2c38786cf087e2d542fd87771dda186433b809b0a420ef413582a3145a1044490409787c2176c3fb85df0c99019e00389288093012413982c300ce001c020891112c225944ae8c1102fe0b5c6f1825f08961d1415d80d502221c442fa88a914e5019e00381b520e101262728902800f001c04b844f00ce3c9c49040078092001c33b844502da04f46c482ce80cf019c0038049013a22f41698e0510ed02760038067013a010434d82d30aee012409d8e0512250276024809d018e055622284491569031e003819100ce0b4c316816d05be055204ec00700ce012404e813b10162024063413987420662033c0070322025c03382c9035e3042033c09700ce180480b8551000e06440cc838112a204e42bb8049027611140b690a304ca18dc12482e3189a059436c82111d59019e0b781390aee012409d8067000e23443b1887e82df001c0c88067012e113c22e816f0c0206140cc813904a615dc024813b088a))))) (q (q (q (ReplayFast.packedGroup 6 0x5d2126cdc111fd037e4b380df17d6032644380c9133508e62a5817118f507ee2df876083ef259c0f6caf51329071646f83b318ed066663d830318e906562238bac82fb28742948a2282eb2fac3e48bd682e3059c4c689db0a6227ba0b3c163214614b44ef41638a563aca0b0c54b040a306425f8c511e8a020c63e80a919ce3dd20acc0070892112c58b4153928616fc4a3414f800e22740518a1c829b046c6084143840a09920a0c1df185103fe07f852b0a5a2c5a07fcb2f0a622c4a070c0070142029c46a40db883e2ba2063cb1d0aaa114a04ec449012f0e141b34095800e2a0203ec09b10b1019e0038aa080cb001c54e4041800e2a7a010c529127d005e48f800780420194033807d1c0235140b182cd0cee04d422880070c02173c34c400780820084032807d06021c6c36e82eb000e06440d881291c16005c564407d80fa019c30085e7004201940a8816d1d1a34fa03ec067000e00840328191036205440b68017008210340948d3f05a62bb453e88e70142091c4068dfd0cee04d422882c50b9e18a47f58bb280cf01040328007032206c40a1816d002e29d4033843f06021c44094868b1b6a2312033c00700ca06440d8819880cb019c180871b0dba019400b82eb13fa090c4fb40678572019603380951c7a01f404a806500820c0438d86dd05d6036c388843f002e3d2c0fd8017059609043458a3112fa026c4194065812a38f400b807d012a298c3f787ed06021c446ad868b004201041658a75012e29c431b80650f86314204bc041002e01f404a8a63004229d471885fb02be179c18087110d1610fc38d86dd05d625f40b987ef0fda1c4c38e870f08aa15dc04b8fcf145e17ec01083010e221a2c715867702e61c4c6ce8017008210340f58a6702ce3f9c1f18a691c8e29aa04ac07d0082025406d8a3106da290a04ac07d002e298c1b68a7680fb139403e83010e361b74010804105d6090470082cd02fe1c4c38e87111ab61c3c6b3843f002e001c0e482731bc635940da80cf022203543218a73034e148416085f50c322b942ec862f1c3a3f3a03ec4e506021c6c36e87130e3a1c446ad843f002e00840208a770bb23f3c0e48a7505d62eb4063858714e1019e04a8e3d000e01f40338a8902e62b5c2fd826d156d025603e800705c101f600b800702fe0b5c1398de31aca06d408180cf021e3bec5378ee517a20a0c4008c3702d208646354067802e29ba024c3d10822390c0ac401780ce0c043898d9d0082005c010840d009226cc6a2841d0cee04d467c807d1a522a0a03ec02100ce01040248d450cee10344d98e0b002e0dbc548404980ce0c0438d86dd05d601f400b82c700921ff203ec04900fa28041b68a1280fb001c00b804100ce0b3c164840306021c4c21f804900420dbc6bc8677059a04f46bf83e5107607ac20c4067804201f40a8816d002e0b245ad8007009206c4020812900ce0b340ba90071af225343008011117e10a42168aa9012a19dc3418ab6812b09cc13b82c9122a05f4208816080cf01f40208007004201240d8812902a205b40338dc880fb0ae4024c0170042072403e843f06021c4434580950092093c5188e2b1b1619dc09a8cf9146901260108017009201f418087110d1610fc5538e2b1b1619dc09a8cf915550256241807d8092001c807804900fa3fb42a880170392025433b8021027a001c17586d50db21a2c65d87431c56061c1b48afd14ba2be204ac007009201f47f680170082057c30082dd0592245429085510bce071413b82eb0db21d0c04a8a4b0b1d0256300846310c22b3c26d8cfd168101f60038049201e005c0e48007049a01f401082e90daa1a2c04a86771c562a2204ac041000e005c17486d50d161b4c6b382c90392341c2fa8cbf157e2bfc224817312fa31546088b6916da1c0c093834d18ed01f600b82c9000e01240da85eb04ce3002024c0170a86057c010804103920b2402483010e260b3c38e8e2700fa17647e784e3012a097c04e82cd034a06ac08880cf020616ac2b9823a813b008402083010e261c742ec8fcf09c60db43878d670c6a15442d583ab15050256010804100920c04389871d00fa17647e7836d002e0b242a182cf1c4e1c44345870f1ace10fc0e4815f000e06d40d282cd07ca32fc21085f5122a19dc09e8189107603cc0f588a480fb005c1648543009201041678e2706021c6c36e87110d1610fc71e815f0042103400380951e86362c4be8e2b05d6004440f82cd026a026c33b8241034a06ac09988051e0a06d406780d300f9025600b81c91c7a2a42024c017039238f4003824d00920db45444049802e0b242a185770042001c57f817305ca1b4c36a86cf0d1638ac33b89150bea0aa415581ed0092097c11d809b12fa112455f4049802e19dc2e782c90c26081400381b511ce30346078e17094e14dc2d987350e92170a00bc09d012a005c020802102822b9469480fe802f057c04a8007002e0274024835b059a09bc2f3863d0c722154219860b036a06ac101810f01aa040c2b784dd05b60a8c13f82348093005c04a800700920b0c6f18d65036a03542b88f9718f902560038017013a0c0438d86dd00820bac04a81b102861ff204ac15f008202740108e01059a0c0438d86dd05d609041e18677000e005c3888d5b087e025407085e70c7a18e442a84270bea) (q (ReplayFast.packedGroup 6 0x199437286670c9e41d43cd8c7918fa16641d7836306e22fac0288081019907d6002814a83e7141c62841ef83d603cc7ab8c510a2a128c7b987290e5a1a8c32c835d1d9630f45f582251a1107160598ce11ff1068e09283b683330d5425180aa822715dc00c8465033231dc2d2859d18f231f40d183630762039412f811317d602040e28c750cfa0ae20e2c4a106b202aa0d1c50318f2132c5cf8019034631d433e8c3d109208640bc908f0d41068e28184cb094200941ac8e3f10861b8437387070e161cdc39685570a6613ac2ec843d0b723bfa0ccc357154906060418081055231420a6c465076e31dc07a835711b904c625e8db6816f2fac0818c10815f0484608409386ae0d5463d88e518e900664cf809301ca071415281310aee0eb46338c77029a3c9c78a8427085202bc08d8115020631545cf8beb00a202dc00c8bf50302314419f82bf03ea31f41508c4503be1aac3e58c790b2631ea0c0c093029a3c540578115173e04c41d68c67016e00645fa802702062fac08d8c55011a3b040608c3d008a07940f78c74816f05340498f15015e040c09881a3022a046c0e28f27084e10a47d68413075a31dc63384f3016e02d41848fc518ea0c34680819904f2330a057c093029a3c5409883ad18ee319c2bb80e517ae0604090810903ee31545f58399137625e404086f50486197c057418197ae024c09883ad01ca07141528b9f004a060411c8c55025a093c628877303e5093e04881a68473024c0a68f1502620eb463b8c67021e2fac657899906ae0d5463d8c750b2e16847498c7d10920d944bd418197ae2e7c0128093029a3c9c2128f4102620eb463b8c670aee0394102825f09e604b40c08c7506aa0e64059865f0de906062098e93061208fc7d78cd1213a200c775414d812605345cf816103010666113899906a631ea0c0c09302620eb41b6414d829a31540498131075a31dc63381c503322f5c7278c7500561ee43dd89c9139a0d4c63d8181003226145fa83c7182231fc081828b13722fac61e824303df1d9c32a878283030eb4015857701ca0a9410280b70a82089c1198c51187a07941e18ee917d6013c0028053020606047a78c4508f231f426e833f0542330a0ccc09302620eb4188414d8262024c1d68311029a2f5a098c0930332315409889971e4e3c541d4844d022a31dc5eb81f713b626ec127897882c3045460841318332315404981c5054a2e7c4cb84131e4e3c541d490a9084e10a42268c77047208140b08103016e2fac6578fc5061a0c14628833f057e07bc09886b717ea195c150802715a21e0a182c227198e31ec63e858906ca278a0b0cc77173e315404980e5038a2f5c012830518f60f340b081f904690f362a38e35150d0c161ab858913b50b7e2a4851510610b3e08e8c1083e7020c05482df0cb9066604981c503e60484092810b022e11dc78a847b18ee2f5c1f981991f8225b409489dc83e7024c07281c5054a2e7c0f98f271e2a0ea4227810f023631dc11c8beb195e2f5c028899906ae31ec110849118a21e1c0fa8c7c83e7024c0e281f30472113c30386252146189c25d8f5f18a20a2c61e820d17ae046c08f847883e72e7c04981c5054a08141678bd70236047c08280b7043e08c423b8c7717d60c146288c7b18ea021c1b086b303e50b3e0498f3d0621024e049899e83ef09b41aa8c7b0f2231d2049c1f718aa265c167809287871e0c7d281ee8127221c4cb81f718aa05d463b8c1108de024a1d9cc7702ea22321c9c09b18f608fc1ac82e283ef07dc130436d97ae0c466338c770332272215ccc3d0432212a0fbc1f7133d09b61ab835918ee0c9463a41f784ce08142bb8b6b16de09b415c84131b720e9c22683110b2e1684118822d0f2231f463c833517ae30f47aa81dd03ed0c4613382b9074e31dc1368c7b0622087c5eb82e586ae266215cc07b04db099c0e28b9f04da36e478883a718ee0ae45eb830101ea31ec44185a1045a212215ccb9f043e0cfc3568beb01de221a136c267139209b42d1823118ce0ae2136c267139231ec1368bd7045625cc42485a51fa60b92136cc7b173e099c0e282a504da0c0410d8c770b4a21244b9436b8d6e1a944ba436798fa0d6e3378c44862307141528311069b00e480480ba8623314463d820517ae08f404181f30d6e1b941e58c751d263d44633426d98a231ec102809b010608f40f9867d0d7231d433183592149037e37386a70399024e0e2902b01be024c13689a086030d5c18043038102039c054430181ea223a172cc7706a631d2171c67d18e90b8662285030f010b7e672872285a31e6462242b998ee2f5c0ccc35706aa0662154cf5917d509be1b88cc683ef0ff41fd8a2d188907160fb81c5133e0aa4608826f034231cc1518d27084e36e44cb426f857231545f582d1110e03b4074826e85a30ae462a82cf874e0b1e63b8175110d0ae660882b9034231cc1518cd11a4e3fb4213859d1b7231dc44689cb070e272215cc999110e265c1d38caf18ee0e1c4cd42ab919a31120e2c1f7133e0714154c1ad182107164d08b6b16de0aa40e2826d0826057c6938fed1c863ada154c997073631dc4cc8393110d0a8e4ca828f93260b444d3428d932a094c4434271882621aa137cb9f00ea2f5a136c57118fa3e4c4d3426b9352270c4798cb7138d05d607b80f101f2) (ReplayFast.packedGroup 6 0x1a65cf8c7b18aa30f410a81e502f21aa438686a70cb21b9c014801908ca02fc11b808d0176011463a836118ee075463e81f118f2161c3c68783188a01a45f541f18f121e0c5f541d5973e08540f281790d461afc354870d0d421c94255857d13620c246228beb017b344406f8c7880031294266878d0e4e1ca439286a303aa00046494077844e3144102830718ea01dc53c8c7c80ef00e45b58b6f0b0601dc18f8333017a0764622829f00b2100205ecf01077e1a8c1c88f7c80ef00e405e81d900ee016c62240bd9e021a846728d130c8e2faa05ccc3d18aa00e4290809b08ca0e0408c846f18f2079c1af80b9017a3144418807f08e231f42ca8e8b0a962e1c0f8435f88ca04642378c7903ce0e04290809b040a089c628847118fa165478f83b717d60c9404381f198ea3c0436f83bf0d4210e47648ce50e2207c4375850d06bd11c62378c79094a079c23883251ee631d439486a31e0111c62378c790b02079c1d888e506c631d464f90571e0111be2cf90a088d7143c2d7445f8b2a3a2a015c02b09461e0c7908f7288b7335463e4453987a3154259859f068a15247458c750a2a31f42588c5110623e0c79f400583ca00a42bb859318fa28bc1138c511e9e09640028f64885b12940f280290d4e1aa432c870d0f063dcc5f583d918f90d0e61e84a5173e31540f28029076e165463e813118ea3dcc394872d0d4619640db8783040a20c46908bea85bf30f462a84b30b3e0d0c10282de86870d1463a84b108ca0e040f280290a42026c7ae86df077e1a8435384391d92339432c87110f061bac5f5835f07b20d0c63e8f751dea314220cc5a50662068a170c03916d62dbc08c903718a20b8463c81e1188a016c02c8077063a0cbc7a642e18a0e04641988421076e0ec4323805b0aee16641b18beb188a31f42b690a7099d0b46232824f18ee0b442d886ae85a331dc63d830718ea0d4c51b424f98aa00e463d81191ea231d4254903718a243141278331083231e45f585870ada2ce435b8c450e5613bc2648f88849f00e408c903718a2315463d83b707620d8c1278beb05c215b463c85a90d6e158c3228f8905a10b862bb84210b32016c1708c7c884300e408c8f98883b0d4c1df441998f631e42508c550b0e010c0448107017a088c6288507072a31140348c7d0b523dcc26583b50e4e0d8c8474395899a13bc38686b0861303b412c41f3987a2e7c5b58b6f1092076c2d28c45076a0edc196829d06163d3206fc5791ee1013e61e8b9f16de0e0406f8c75008a013c42481db1fa60c9c18c8c451f8a0a7414f8cfc809f01141c084ab173e00a40bc86a70d521964327870d03e60c2424384b718f210dc0368c45009e075a184c045173e36dc184841100da013c028805317d631146888d5d0e5d07ce0728391072a332c0f9853481bf30f42558b9f0052037c1b040b181520e4405841f5804a198c32c81f501510ffe012830320361e0a1f9cc3d17ae2e7c01284bd07ee0fcc07a8c7705720c8c2528c7887ef30f45cf8205041a42546288c7d0a2a3d647af88fb17d615dc63c8849094a132c7658f2109dd0fce5eb8181187a009405486610cba1a9432b8ce507a631e41f98beb1a221f5c62243f38b423d7c6288d1319ee31f20e2cb9f004a30f410c81c518aa03cc0f281790d4e198c1e6c6590152001403641c5987a08645cf8025003211940e28c77064631e442483d30d4e198c1818beb0a0a31f42bc8f54838b30f410c84ab173e009407a8357038a02cc63e86610d4a324c42484b70b3633da0ddcc510376020c17d843b079a2fac08683d918fa160428484cb1eea156435b872b0dca1c7c27582fd0bba16ec77f43cd810600c467f86610cba191467287991eea31147c08c7c810331545eb8c7701ee0f3410288331f42306463c85af0332397c0408bea879b0d5407b8031079a02cc23f84a30cba31e467290151e8e31421b6c26d09520f2c10b83110dce0f3417d80e90e6e31dc0418beb06da31421f2c4bf045a3e7a1f1c3cb0dce1cdc254801908ca0bec2a2808118fa14145f543e186ba079c35386a90cc61c3467f8f7317d631f408683d98b2a3c7a1e6c03101ee0d5475a80b2878703ac0cc43af96d62dbc1d781dd188a33cc14e8d2c875f142468281b6873314147c08beb188a077439d86a1036d0bee0188d8505f50db619886b518f2151463e436783d61cac32b8f7300da1e0c63e805317d63664622433f973e03cc1888c7b097e06fc01882f918ee0ce41aa80b30cc219743728ce505f611fc2568c7f1e8e314428a8c19044a153427887f120610c46018821706b20f2c66f80b2860b2f5c62a80f3006230f461181e5036e3ba435380051f090afe11682f9067216847e342b98302006423282b918f20f4c35086a719ca198c1818beb0a0a3d6463e8f7518a10ae62d18181003211942598f5f18a20ae405486610d4a3d740ed8d1718890ae607280e7076a2fac1b88d1106cd02ae07a835501550aae61e8b9f00620d641e58219077e1ba442481db0cca31141818d1117d50aa60868076839b30f4258803103990a867ba8c7c84f315dc63d84a918aa085c018801908ca0ec41278beb01d233fc332864f0f3631f42cc856318f23e24155424f807a015c03b42438246304211cc4d109f1033663b802501e60064232821709520d6405986610cba))) (q (ReplayFast.packedGroup 6 0x14041822d08da2f5c0558c7701520afc0f740ab800a3cf40558887009e020c2368bd7014a2662055c0050106013c1168980810700145cf804f187a02dc63b816317ae06040418c79036e0fcc63a84b10155020e5cf80b718ee058c5eb80f5000a013c0c08c3d0332020c63a84bd07ed06de2d084b31b4a3d7c6228c510cde06da0b1c0b718ee2e7c61e8029000a013c11880bf01ca04145f5805102c6072c63c8849067201b402284bd0ca6030484a870b011a31f42468c5083972fac63b804f003216846c78c7d195a0d944eb838f13c5058e0278005016e31dc00c89c9071e273c2d0884912ed02de5cf8c3d00520014027806917ae02dc1f98c7509620ae410683f718a212cc7ac8c7910922fac76586550d46072a05bc005009e168c00c84651e7a0eda041c0291e160f4a034c11f00bb08c405f4005973e013c00c8c55000a058c5eb806918ee02a40418c79067207ac2c582f31d2610446ae833d061a017405b80890a2a1dca02ec0f3040a07d402e4083973e00140b18bd700d2013c62a81d5025a020c0f88d210ee507c60348c7718aa020c002816317ae02a419f81ef99ba31d2041cb9f000a058c5eb806918ee02a462a80f3004a013c25f81bf040a08940e3833f18a2197463a808319ca0bcc7498f7518fa164c2688f450b8a14f20eacc7701523154079804f097e06fc00c888f0efa0d541c1838f18ea22444498e9300960c9c18a85931a8e074c74f85c9044a10941a382e707a902a633e8c7506aa2722034cb9f18aa058c5eb80f3004a001402781ef015231e40f581d507563064419806883ab2e7c62a800502c62f5c01280f303de02a463c81eb009e12fc0f8888508be1dcc63e851503aa153463a8e9306de07f20f8c0f3004a013c00c8465040a08940e383ff18a219745f5808319ca0f6415040a987022f5c02785210032138c2cf8323183231d46288833010602a4330865d0dca33947a38f750a0211fc63e82fd09a23b2438a87430b1a1fec44941ef973e31540b18bd701e600940278005097e19f463a81c518f2128c1b38661038e117c63e81d58b0207ba0e3c205044a02a40418c50838b2f5c027859f183231444198083015219746728f75036f33ec63e4163800a0536236804e816f12fc0df881b0a9902264c383831311001662a8b9f187a079400280e5132e022463b80b717ae308c0fa86a71ec102de5cf800518aa013c27380b6822725e41c1897a816f30f40f28029038e1a9c32c80b68113039462a8c3d03ca00a4027808917ae308c1828c75064631e4252835d06ce1a9c33083cc8113315461e81e50052041c5f587830caa196c351870d011231e425283d31ee6081422d88308113315461e81e5068a114c63a8205036d01763618258800b2e7c62a8c3d03ca00145eb80f31105001661e8c55173e013c00c80bf040a01740448c7702ea223c1c1838f1122224c1858005106d022661e8c5508ca0b7c63c842d07a5017662a804f00320ecc5cf846505be0d0c63c404f809e31ec5eb805d0111032e0878c1080bb01740278bd718f6006423280cb083231e42508113187a3d4463a803106b21ef41e583e30dce0814108872d1f3e31442618ce318fe188c62289df099a058c29284eb0b721c1a089c01908ca0174065841918f2013c5eb8c7b0432044c136832507c631d2089c12500f5032e02e8f3d019503361ac8c75064619f2065c0cb173e01740668c7912e6078c622829719c60a5415382b71325037610281d2819b2e7c02e804f17ae31ec00c85a5029a0c8c63a8359111e25e403588f68197013c5eb8b9f00ba31ec00c80cb02263cf40a640cb809e2f5c63d81c5055631d202ec04f17ae31ec02e808985ca31da02ec05d0112090c5cf40bd8b3208e2044c38100ba03940278bd718f6315410b8089017a0c4463a832318f207ac034c06907fe2faa05ec04f17ae31ec06682e281132f5c0128c7b18aa085c61e81e50e7e1a9c331830317d601a60888c1080bb31540278bd718f6017463b817506ae223a02ec05d173e31540278bd718f600642328069047e3d4463a836d04f20eda034c05d173e013c5eb8c7b18aa085c00c8465110a261c074835904da2fac63a83b707620c1c1f5405d809e2f5c63d8c55042e00940798301111e221463b8359072608ec63a832318f2161c25081eb106a224c1ff8c45073a2fac02e80dc809f31ec00c80690112047c082811718ee2fac027822b092a337463a833906a62722027cb9f187a013c102820f18a2023459d80c118fa011405dc39718e902260348c7b00320d3405f822b187a087c628820508ca2e7c0278c7703e605e43508ce501123dec5f54089817e08141158c3d02f21aa438686a119ca1c94255821f18a2141463e8fb7017a3112034c06902c201a401c8c5518f6006423280bf0176023411b82d105c20b1a034cc7b18aa2e7c0348ec118a2010c04482cf03aa077c622828b04fe0a2463f8c7117ea04bc0658beb0ada1adc3638fd881973d8c06541d598f631545cf80691d823144862804301120b3c63b858901ca1f2c5f580cb1ec6311402982590d821af432b8ce500da000c5b340cb98f6315463b85890b5a2682044c01908ca02ec03f808917d603b4028856d0d7219b4065819110a101a65cf8c5518f630f401481e5042a05e4353865900d2315405bc783016d) (q (ReplayFast.packedGroup 6 0x1b0411c8657010201b40378027196a358a064cc7b18aa02c40028059019228ba07fc57d012503260298c5518f630f411b802902f21a8435387250cb226c4036878318fa03e45f584d104de31da02cc1d903be30f45cf828b05122fd463f84fd06560ccc63a83d70561000e2bb8c5518f6000c63c85b10b5213340f080590192093c5eb8217145e08ec35a879d17d5032662a81e118f600140038c3d042a28bc11b86b517d633bc3cc40598aee000c63c84cd18aa07840188b9f18f6128402c802597ae03cc012883480b3315463c81e118f61284266857709de3b043868c51218a0582018cb9f18f6128462a8c3d042a3c941e9400398aa31ec002800700b202c40018b9f019213442cc902318ee31d41a9803117d601cc63d8c550162166463b84d1204631d407f803d1fe103fe63d841d1879032663d8c55016228bc2bb8005000e16b463e833104ae2fac0278647007a08fa001c0b1145e15dc029809318fa166463b80f904ba1b0435e86a50cae33940bc8c3d017a02040368bd70006088c5b38c508163081410b821517ae3eac61e405998aa00140ec81df187a2e7c144803d09720a2c5fa8c7f00b2206481184fb18ea0ccc1e383d70ced01665b78b6b066213ec1218fdf00b2134a053c053016101fe03f8087800a001c519407f80fe2f5c6228c7b010e099c05380af173d029e0ed81e3187a31e40648c7d1822049c0878c7700aa2faa043c005000e01fc5eb88e904be29940538a9480ff01fc4748c45000a001c08b8b9f18f6021c61e822b1fde299431180fe810f076c519407f810e01fc10f800518fa001c0cc8105023e2fac63b8ec306ca0dec54b4199843e02fa043c199092a08ac7f78cdd000a31ec63c8c7f18ea001c0d1811f022e31dc5cf8a3306a6021a0d1c22b017d06660028c7b188a314461e8007041e28cc54d8a6503ba097c63c88b70b4a31dc1c88a9483032a6c0bac007133d058e26e81d7002634a42b941618a0e1ac20a6c4dd0a3616740eb8297052a004c2b98d2908623d6c2ba41458f5205140ee81e31711051661c8b9d03b6310a097c6031dae145a089c40f0521043614689a080f3004c0058078819312e467b40c388c6393205ec4d1017312e427d40b79ed2146c28f9090816703244b340b1804a01b2055ce930646319a054c0a916fa03a45c040a981da03cc5d5409399de26c2044c0ed0e71021e66e8c7503c641d462286e1052e0a2413f868717ea31c41538fa68107086c28d882281031b9432b83cb029631d41918c7680ff146c03bc21f1d9d01ce0848c1080b703a4466405784463352027c057055100ee19880bc806316240788ced04b233d423e402f80b6108200ccfff136215142548c4518f231d426b83231e650016027800500620f94018804f000a01dc5eb8181187a00ec63b8073005e020463c8019041a31447ac8beb01d60f0c63a84bd212a31f46568365015e224200cc02f007631dc0398c3d0062013c002807717ae060400c8089130e01fc185839103ee0e3c63a888505fe263408590950ea5020601d8c77187a00c4027800500ee2f5c0c085a109660c1c7af8c7518a2083403f402f807631dc0398c3d009e0014018807717ae00bc0c0801916d62dbc102822101623144330865d0d4a1c2c03f8c75060e00fc1948c79094a3d4c0ee8c451f0231f42468beb021633cc02c8d2c80ff12c41aa82fa80e7013c002803100ee020c5eb403b987a013c002803100ee2f5c120801908ca0e042d1812503460ed418e807f0a9600ec449888f110a08346288f591ebe12ec1e888bd1d921c543a18fc90aa2217201dc031009e168c61e807f0a96001400c846503460c9463a807717ae020410680a518a23d7c25d83d118fe2ad460883c717ea00ec79d8072810301fc002801908ca00c402785a303460c9463a832f063a106463c8125076a0e0403b8bd703020904290898d130e02042a8859110e21d1a040c54b18fa02041bf8f1b084a10bc061854881033d641d78c5080ff001400c84650062013c2d181a3064a31d420c8c79065e01dc5eb802f030208141108c51073231f41d78beb06d6344a03bc231211900c6002804f00ee12fc01e81d300ee01fc0188005009e020463a8e93078a2f5c62a8c7702ea0a2413f8bf518e200b409781c70cf60512041c093139101fe0a680768063001403b803d009e12fc0e9800500ee3d4463a804f01062f5c018807f18f2128c176838118aa00642328205044a06ea041c233023202fa03fc077000a013c7d08307046631d4040804f00ee00147d0823317ae0c1c63a803100321194237833101ca071203bcc55000a013c00c8b6b16de30f40418c7700ee2f5c611802f010e31d41798307097a1e44472803f18f2104418d84a50b160d740f38f550d4e1aa463e86630e1a143c058878d09de01fc62284c90382127c2f18ffa810f30f4017817506aa02cc33086a5039901de62a808318ee05d461e8005009e0064320803917d601dc63c84a50b16079c4cb8087017e03046d38112810f08141138c51010e096436086bd0e56339424084ee80ef00140418c77187a3154027801902c201dc05f4083987a3154002804f0032119405c8bd7184600bc041833118f212941f04083987a0064002804f01722f5c0178c2318aa11944728c75039a1a9c3318cff17d604344744005809e) (ReplayFast.packedGroup 6 0x41c54a8531032a1d7c3b48d670dde398c0bb8551015e26f484189b8815f14c409580af0702319a083c1d5019b0334083861304a615dc0038166820f03342bb800701ca0b1416189df02e202fc851854b203903360e38007019a014c4f282c50426001c4ee80e5058602fc4c782470e9614c45e88bdf13a2165c84140cd838e07c403682c3000e041c4f387cd13e2264406683a118ce27a2083c007133217dc2328a6f020e3f6a0f8c00703e5071e162800703e2094c2bb816781ca0b0c0b3854b038d07c600381f1132e113c6dc802483e3086410d8db9074e113410f83870586087c00380e5017e2f740f880a5131e26443f28a74843f001c4ef89dd13c21f9455a421b800e27244ea89d30bee213c16189848433001c4f889db13de17dc427906a80ef020476a807681930324065421393e6001c59942119446001c4b740a98bee02a4731417b800e05ea107c2d9010108367f68f4b0eba0b6a104c00713a501de03b89c283ff001c4f989b51b9627d20fec3410aaa092a083c1070da902ee05d88fe83f7103436488670ed20fa475c41f78c621be203bc9c70bee26fc03b875f1ace0a8c72540af810202bc0408ef3027a247a0e5c5bf039507d6003899283e70b144d241f1956a22544c541ef800e267206dc0070896036a0f3c8c9000e22220f2c89d000e22020f0ca1b000e25aa0eec8d3000e22320edc44b128e04ec0a983b9207a0d3c75541d5858a2a820e9c44300ee074c3b484e30dfe395c19c41d383f601da010c021129107364a484071445072e6138dce838f0994635410d800e043417541c5800e0a3a0ddc007133106e60038abf1b9626b20dbc29b0531068e0038183135506664b88d3d136d060e1248d3a82f727540bccdcb1355058e00389a082c3001c44c8dcb111105365508ef3027a26520a5c7e5133904fe0038966820f356c81940ff800e03a66e58992819b3f6c36b871d0daa356c65d840d0b7e110c6df8ee100ee18547ee83c9027e176c2eb85f90a5e1c1a065c007134d032600385f7010e41b205dc00713ea357c4b740b981e203dc5bc40b181ea2ea2057ced5129502a66aa80768127001c4d14089800e2692043c2d312cd020633b89be80ef110c8064069913201a444b406d800e23ba034c7e5117901460038972800b001c4cb400180ee00040658266800301dc1318b9f000a31dc0408c7900ee2fac0348051000208141168c3d10920f4c7ce806c8103020463e8b9f00ee098c0008231010e2f5a040ca79000100165cf8077000200145f58069000e020479e8076810f00042598221045a314468a835b1879020613488a7045a07ca034c069000101de62a8b9f000a001c03b8c7903d628ca03bc001096634545cf8c55188a077c043406981de039c63b806917ad01b6000814b00da2f5c014846d187901ce10287ce80df08146c74065853a3d3202cc53d017d015e28a8225097e208a029cb2d000e27b201bc2f505ee18ca00cc51500321cf2017cb5d16ca084c5a840198c0e060a000c00100de00bc6718c55000a001c00c84dd1ec6014c7c480570152019445b401999c63154002800718f631f42be8a9d18f6338c62a8c7d0afa001400385a90b5a34440588beb14ca088c5eb80e904b61b0435f86450e4200dc5cf80cd003100de1988058805f01dc0378001187a31ec2558c55042a00dc002800714ca00bc11f4037800a001c26e8f6300a62fac7c48577173e07940148088805f31ec62a8215095600140038c7d0afa01cc52785a90b5a34441a2802f17d631d45cf80ed006d01ce62a81e503ce01ca03bc00100de01dc0a6805280ff08645eb4077800a001c5198c7d000231ec5b78b6b00ee15dc2bc857b18f231dc196829d00fd01de0008c3d00de31f4002800718f62dbc5b5808110923e2469284df053a01dc5168bd70432299404980af04cd024e2d3825f065e01ea040cb6f16d6135c6888f87053a2fac5cf829f004a169466480bb18ed01fe14f8a2c80e731e47c38b9e80df00140038001052e0a5415382b7150101967b18163025a0e947b3405989ae02e2029c4dd02c634aa027c20503fd00ee0bc817b086d00c645b8027800e221a012c0651341000e449800711b1000603f8c7b188a3154001802718f2161c0f08025000200f40188a2f00762f5c11d805300b62fac35a804f18fa09b4104405398aa07845eb8c7b0b0e31dc07b88cd115601cc5f5403b98aa31e40f08a2f18f6161c00084a1044631442838394806301fc6228003004e31e40128c5518f6000401e8205218a085c0e98ebd17ad000662a81e118f6161c61e82150001009662a81e118f6161c25084cd173e00c401d802503c228bc0298c7b0b0e1fac25084cd0372088c1458c510c4631fc28386b114be0dd4276403b98aa31ec10290c5042e2f5c75e8fa8806331ec62a85870061009e03f8c450006315463d800500b2009c5cf806f147a16242be8c77007631f2037c027173e31ec62a80b1000a000c02c8a2f187a08fc0378c770662046403a406f816201bc195841d18e901be2c48a52804f000c0028c5500b231ec05880070192009c63b80ff18fa08e41918c7500de2f5c07980a71e920f2a037c02718ee001c058805901fe31f4517822318a2141c0378beb06e2041c1da406f81da0952013c05300b202c4003858901f22964049825d18fa)))) (q (q (ReplayFast.packedGroup 6 0x18e031807180ce2692031c025017601c404080071346001c2fb843d0bb20104797852b0e2602bc38e80630b0e3f3a040c5f7087a02fc020852b010102fe57889c3128e0b0c6b18a6510b61c42038c0bb087a01c404bc007199a268a038c91f054a0b2c05d843d081641643888d5b175a1c3c6b385f7000601c40da8a9f0bb239840c7857d18120874117822917fe2ee42898bfc80e310f420590590e22356c5d685230a4e1c3c6b3868b15d617dc07280bf0b7239842a989950d9e102c21e8455012e05cc06387c3055a04dc0de8070817f102c2338b148177014c05d89f1000e2cc205dc0530196014c05f80ba8193014c55140bb8192271c4a58a651ac602ec38840c985862bca05fc053166a102405f40c79dba416205fc467163102ee42f8b1880a702ec00380531345028e0518ab48177014c54f40a382e60e2a029c0a30006014c0ba40a380062a6c029c0a300a60222051caa100a7028c029843d1e2602ec00388fd12cd02ee0038068815f23b416188f08147418c3888d5b00a6028c36482db03de179c0af8461077a28b420880048147001c789806993020b0c4c94053932a01a478990630e263674388868b14ca0b0c5408eed00a6247c0a781511466381c0184053887a17ec02090630e221a2c776800303621c3c22a8053143605f450e8a2106ae0d441d58b57006901a64ca80691e26020653282c3150101a616e8777010210f483187110d1638c42db815f05b6028c03481aa81473d8c7f6409785e20eec01a4069886605aa031c85705d5014e0c8908080832c8483140219a3a307a00dc73117fa1a1c1408fd91815000e0018041012d000e00d809700a6025c0018191000e008422787ad080e24f2010c097088a0f14001816d0036001c03180690b7e375c4a280210c2a1d7c3b486910dfe1b140c68a6503b60b0c49940698322001c0e640038036025c001805385b204ea001c097000e000c029801b1442241c034844f0f5a286a034c007042205f40e540539e8200cc04b4003812e111400d80070006288450e81e500a6113c16282c9142a428c429868f0dda40640f08341015d014e0038a1d088a107c1084003814601a404b800700a6299416180031a4e109c8158b0b15ce32cc49e40698036083400140538036000c10282cb017e152c3798265107a0f7200dc097000e2a7c04b80070036299416482c30006014c0c8815919a2001c70886770772101403184071292250449985bf068217ec755806880c705b40038b171b9a24fa029c097000e083c0318097000e006c53282c902b20b0c0018cd107720f142028053129225040a9893308ae0d042fd803500d31a2437c875f0792186c1ac8eec80a70ee40318097000e006c53282c902b20b0c0018cd100d2084450f8a151b9e115c1a080350df1006e102800300a60b2c71e801a80c7018c04b40afa056287a00fc12913a1006e22e844f0c0206146688e13015e0fb41f8801b003e34dc1a48f38812f014c0f68096815f18042278e1307e234dc2b0855d04ee055a051ce3d0005025e4ca813f00d3000c16d8fed1ec63d2a029cd29000500d62fd81730e0500ce0038a92800700d40208035000e00cc029844f0006236c7938b0c800700d402982c50066000c0318069089e3c9c003891f014611240038b0715ce05cc65b809703c2377458140a3800e36a40f082d515cd000e2ec82c921460b1400388d503ce038422485ff03ba113c70f902b00061e9c46b405380a600d40038abf166e0b64593894b000e072c65985310da22bca029c03500a61f94034407788ee04ea034c2d90ced018e0038a9480a7014c01a800700c62c9463383a91615018e01a8007029a2522029c035000e00cc45b40359346014c01a806318ce11dc0d783a9019226e2031c0530c2600d406488f3138e05344df4053806a014c162806304d625a2031c06303322402031c44f0f5a05e2029c0bb138900d616c80350c2600cc0348f410296275201ac03303e600d416490a300a63d046d489d51e8226e40d1816280a70584445403583e607fc4e24033806600d459a80af15e217fc58a89c302e6385c344868d0d1e1a4c37e86751612270c2248459128e018c0408c6707020e9c1cd80c700a5018e051844907720da4211863105f20d2c58e8caf01fa408201ac033123e018c1648033006a083c4e38a651632029407280bf00ed00d60198063006a0b6407280bf14ca029404080cd00ee26e2066c44101ca02fc53280a5089e387c8158077138207f44de4077827a03ea031c0af006600d403189c7166e2bcc224841f00ee2cc463382b3163d018e01a80af0066018c550807718ce2a0406684471372107c58340cd874226e41598b0280c72a84031807718ce0e9c1cd80cd0f8e09d44de40cd93820acc58d40639352036c76a8aef212e020201aca950067024c03680af00c606e430982c92146029412380e5017e001c17586d5050e0a1413e82830dd62f8c5d88bd3178612bc01a8033082a1104658817b089e001c70f902b032e26bc0c189e680c702bc16c81ff000e103407280ff13d226dc2df81fb0d9217ec03189d50ed6074c36e83a7021902be06680af058a0b0c59a8b330bee2c544e1894714ca14c40518f0902561da41c0869118ce061c09e8080815f041c06682c314ca059c58c80af138d059e16180cd14ca) (q (ReplayFast.packedGroup 6 0x7ce28a84b302c507c61be837b07de3b4205cc0b90ad62e920f6c3f11b2907ae5dc8c1f042e302205cc56b01710166268805881f315cc72040f1956a22f41c88387168903be07880eb16f5039e07780e681630f9c07c80b083cf2d7c5b940e78ad60f9c0738bcc818f006c63e40bf80362daa011c023017e161c06341e5803643120f0c01b1065064e0c981628187081406141db840a20b2042c2050109018e7838062805b00b403140df840a037a06dc0db00c5076610288068033081400c41d5840a3e7a0b7c16f00c505a6102816883a7081464a41d1840a3952007c205001d073e1028826839b081410041cb840a20a20abc15700c5071e1028d20837b081484a41b9840a3b0a05dc0bb00c506ae8058062834f081439e41a5840a3c3a0d1c2050935067e1028c58833b08147d04199840a3eaa0cbc2051e6106561028e5e8323081459d418f840a3a1a0c6c205034d062e78280628313081466e4141840a05020c3c23300c5061611680628307073c031417d8456018a0bdc22500c505e6110806282ef07e40314175840a09820b8c20504c505ae29d806282cf097c0314165840a152a0b1c2050a99030610280c082c308fc031415d8a82018a0adc23500c502d605a806280b3146c09b401180220162097c011025d0566008819c82af00447f14153802240c20a7c011177d05360088d46829700445264147802238a20a0c011167904de008849e826727446e089d281872cec07f409980221004061819f013104ae5f1870917b104a62a180628227001c3d84111846e30b4031410d8022070c76d4107841608ec03140ff847a172c03140fb97d6068463940bf848202fc06340e187120e3c55940d396c62ddc0f48b4e80a3014451940238046316c631857b18c9008e01185850afe31a2011c02318b9031e5cc85830b12322a05fc5810b16322204acd671c96268a042c0911d8632a421a407f98f601fc61e407d99761a2c0c485f306d101a62068df6809310ec2e3401580920054620814080cf104c7e2404d974e2e8c1e38b82809300545c681d9172900565cd8c41186d003600a800c806b006c63b402d883608fa011c57918bd005e01681c9002e1394016401788ca00d40b28017005a05fc034801b08c60b5c0af8de31aca09cc4a680cf01a604240818dd3057610ac30780490cee051c0998023039e028c02685d1079e056a024cd630e2232ec0038a9f1b9e2a8201ac1b50067006c608402d812a00b471e802d00d2057c00d846308ca001c00b8033036a00d433b85cf080606941668067107e21040248b0c80cf10fc0038084806b358c3888cbb0d161c3c0b9843f08aa001c1dc813d03120da40338035157d00ce0168033002e01a42a1801b04be01f433b85cf08a202fc3028fbd015b0a246a140858b8e2a7a03ec25f1ac61c4465d868b0e261c3c2a18173087e115400383b9027a06241b48067166a2afc528835506b22c346bf883b075607ac62e40678bfe0384381403388ca00b400d803311d100d66ef88da8067001c03480170ff200d40b2815f08c601240194035800e19dc07d813d16622cd43b78a50805b001c540801b00d2005c0b98d630e22356c387840b040a10fc232845500fa15dc03385fb1056031c6a8802d0c322da460884a7006a1fdc0da8351010a14d40728ac080fb358c3888d5b0d161c3c367840b040a10fc2328455000e2a842fd882b018e3544016861916d230440008137006a06d404280e502420d4405686cb00f903f608481b481f7001c54c85ff1ac61c4465d868b02e610fc22a8007077206241b4864d01c30d3c54a406980d2037e16b80de80d3005c0038a65000e2a046b187110d16001c03440df82fe006c73440db803612240e885411f7901f60b98eed0bf6186403e82ac806b112c01a4041887a010201bc03702b903362268112805707ac01540c98942037a055c0ab0cf902fe00d89148177000c1ef40af8036341a051c01b0525025e0018d828103078c41a405380063152024c3bd04ee012200dc0030302014c003801b058a264c00d808100a6001c71e88ef1a7a259a040c0530102025c6b7840900a6001c234841720da269a04bc09300a5020600d8053000e0b14147405380a62652036c1b3177101a63048a9480a7006c1628a8102e610fc00d82c9123e358c388868b031604d45328609014633e4549401b80360224550801b8102014c034801b019501a6029801b1545018e53280071301006e031801b012e001c05f8069000606c421e813f05a61b6c0578bad042a085c68e82af176a3b045fd406380a6018c06580c900c7018c05f80030ec9018e05f82c3012e018c029843d00da102c82c87111ab62eb4290817f1aca378c16b827301aa033c088810f034e0b04308886f017502fe00d81f5012f025c1618a650bee10f454f80410a622a5205dcd651bc6044408785ac812f2a0400dc01b012e014c065409780a62a8c00dc43d012e000c05f81b500a602ec152843d00c615dc48f840b20b21c446ad8bad019a102c57584a720b21c446ad870f16b210f422a81731056031c01a87f7026e0d4429a8719003502fe21e8097017d03364e182a31b5502fe0318679123e097c21e840b20b21c446ad8bad0a421c3c6b38a9f1526398c1d5874c81770a9410282ca815f1d7c1ed876880c7018c040c0030301) (ReplayFast.packedGroup 6 0x34816800508260c2c1d083351d9a130401f404f854a0212006c005001a40b401e802f07420c2c20990211f8a1f74022805e801b019c0e183a100f2003403d8005062a0c2c2098d5d1bda3f0c0a6820304f6013a03cc07900f7109484e800480f300bc1d08067007a01e40dc81e880f30ddc1bd83ef08ea043c081805e80cf0e84633803d005e03fc1d080791c9e0114185806680f34084002403d800a01e42268e93084a0e842098e85204200f43cb847a80f336e4002402f805e164c8418004805f00bc669800480eb07040df80398e660142017c02f00ea00e41d0815d0ce2045423d80c107de0342017c3a1005e0574633807a805f0e840c2802f037e0f942d7850f0ac605040808162805f06140c885970a1e007c017807883230e840c84185874212fc0c2819183e216bc7ac812e830b12fc2cb812a820306fc301844f02a6061203cc07902c501ee766800480f31174094844f003101d61d0807500b3040408a847b00b211e203ac3a118ce3b3403a403f8742319c2d885a7007e131c766807901fe045c03a407980f6059c03c8190807f0e846338e59007e09c438b8cae83f30ff451641f5867200120f9c7e30009024e0498a9e82c305fc16b827302c107be0028db9084e349a08fc11f10c63caa08fcc09182a047c5dc41ed9d3e00120f4c1670b5907760fa8a80839f14a40584005800a2a4a0e6c035016e0d540c140f3821a03cc05b41c5823600ca0d5c12b0267043409981788343066405d40b381662f4200dc01b0f69051600d81448147006c051402f803600ba027c01b009d066e00d81cc832f006c0d540c38036030a031c01b00c5041e00d8106831f006c82d405f8036017a0c6c01b1f59062e00d8b86810b006c042401f8036007a0c2c01b0c49060e00d8c7482f3006c61e40ff803603fa088c01b022105a600d8b6882c3006c15d415b80362df20a7c01b172d052e00d8c78827f006c622413980362faa099c215016104be00d8f348003006c000412b803616f2093c10d00362b4406c410d8036315207ec5f7165103ee5618385156d03be152819681d3006c61140e796b6081a015c01b0b2a167c08c8c7518aa2fac63c8c7d00562e7a071c67100fd037e00d862281bb006c83340d980362e7a03fc01b00fd035e00d88448177006c05d4021824e0082066c115004101361c6804d01e604aa065c171030903161d1839b03b902f61f88ea0817702cc62a40b99536005c4ca40b3816602de00d8bd68167085c058c01b18f502ae021818e81532f940758bb8814f1ca439686e30cb241d405280a6811b023406040a3810a146c28781108017002c0b4409f803620c2023c4bf008e037204ac515097e058a048c1e916c102266f180fd1ac9021e07280b2810b3074088401f9066056a001c005000e021c4cd802701ca3c440d78db90852109c212862d0006007c6558085038a068415e4087874e009c003800313320e1c63b40859b72109465580c51e22000c07d4027800e0214013813f1e82265a042c0850126357c1698007075a319c0438e1f11e9021e003824d11f1021600380931abe21d202fc51d02c1013e1bb837d034210c2006c01f035e0e84006804f01c611ec02cc4251835013e048900119a62a4a016c3ef08f500361d0800d0b3607c40718091084a424a006c13907423344001800d009e01640488fd7005a200c05b405987420164054837880b30e841f781af08f5013e0f981f8801b007c1d08da1001a06e40ce81cb06260c2c37b805911a5003602783a10386017c01e800d195e02f2006ccad001a174a02fcda1003e0e8445b805981622e9405c80a2809f0e8404880d900be3f5c800817b0972070c027848b00b216b2027c4131f8a06bc2a7401f8742021400f80e3010e027c04483a1010a024400f80d900be39b40278fd72002000c2128e8f0b3600b405590210009021e0448091010a007c8008cd3013e0e8406c805f1cda013c09c8fd719a2000c04a802d010e033405d409581120244042801f2002334c09c8cd1012902ee00380e71399025612080870129027e04480910742021400f80d900be39b402782ef200205e40bd809f016f424c054c42501c5027e0038cd11006334c3998976803f02a40b3801f205a0e840e1809f000604a405d812f0b59027e6688085013d02a604483a10372072c1f780a9021e11ea054c3a1011202440c6401fa05a022404883a1003e06540b485a6803f0e840b3801f02f616c200fc01f010a000c66881670316027a00fc089010a0e842af801f08260c2c81080451f4640d4081905c803f022404280911a06040c003801f027d028e0778b7e810f001c04389a6811302241858004812b032c104800705d20254369408987420de4212847301120214668840f013f001c4778007134626944d3899d1d4e259a044c3a119a242a40f883ef0ac602dc0e787e8810b0e8404490a90ad20fb41f78e6d010a0de421781b901750216227845d033602143f482028113001c4d18cd1000e022407489a6811302241d08cd10006070c6f1809101ae027c0a785d102b1027e16b800703de027c054855104e610c484e8996813f378c06b82d702fe001c0e189011b7e04d406f8273013e05dc6e98431021a052c65c818319e6028c0f684b5098233ac4ea40e782662752058c0e7016107e600186710a39))) (q (q (ReplayFast.packedGroup 6 0x7743808d650ca202c47718a32808700dc2258007002e013400681ef00222a5455185f7008616dc2e8815903ba05cc6a8875f02d218c2021c007002e2a540068011002e321c17c8d0b026a1134207804300de11d40ac80b103ba41e471c404d804a0f1401b8007123e005c03b80b1009a17440ac81dd0f8e2a52026c01718ce321c012805100f602ec0358083173500de0498007123e1034026801700e238f40e48aa303ba17fc2ec80bd00a201f454c85cf14ae052404d802509d201a4587874f0eae0b346b3868506763b8c008809d015a00da03ec173000e2a8c2ec85ff08b211146e185b701360094034875100fa2a5205ec017000e04d409e8a57153102760b98017000e031454a809d0021006e05e8032802f060400b801a80c70a9403140c98b520092063c409000e269c4ce85d91c32325a018c06700620df2061c05903e9030602c8024817b03940d940bb81ca099a05cc0e50369020607281ae80630204018405980b200c205bc11d006102d608180308167048c01840b1835a00c2056c0d5006102ae0678030815302d401840a7822a00c201dc109006100a601480308033006401d40a59a5203e204ac09502f502867bc81e6813f00640b7409b8116037a047c019032d023600c87e8811700640944005866e0012042c3230009020e192800481030e7c002407f8632001203cc317000901ce278800480df0bfc002406d8642001202dc4110009015e58c800713c1013608987f8808f001c5014045800a0ea40184043874e0012010c04b004100f62d58024804716ac011402b825a00c2010c4c51d262e3c02e40198086006401090990c0e00ac0cd81e4805700ac00ccb5b00323bd401e402b808600840158106807b11b4021809e8033010c01080bf00320782015c1db213100860238021000a00ac01e804d0016011c212844f008a07ac08483811cba03842d88024808b00f4022800b008e3b04066404d808a00f40d04047807a19c40ba80ba807b1144022802b089e109430f80570ce200140ba80311d260e040f08c19007a16bc84e819d008e0134078403d83c2065401e4057889e011402d8425005612fc036805703c101b61c08029037a00940f680e080b711b4022c02b089e109402d8045036a01b408d812a80db04bc0748f59005200940708e5d00090116015844f084a0114099405b835600ac1c0844f084a016c0368029004a03840028e9f1cba06f4037810b03160ce2036c0310ce204bc7ac80a880b700ac2278425008b038c1c08029004a03840028e9f1cba369c08280c2805700d4015800b024a05d2015c02b008a026c05d4045806a00ac04d800b008a015625f81d4808b03a42d181250285010e0108174805700ac338800b023200d2015c44f008601b4015844f0171010e02280b300862f740f080e900b23062021c03117a20914028402b805600c4338824717a205d4015c0b700aa00a40d5802b1d82187c0f2402b805211440d580df1d26010c0e88029005600d202ac0250492047a022c241023d00ee0d580950175008e01180248053059c010c0330242002a007c035016e04fc09c810d0296162c02d400b801e05d400581c5001d00464cd8007152d002e010801100fe002c01d800e8023002c0078011005200ee2d185a103e900a600880cb001d00460078171001600a40fa800f0b3a02c400880d90076060c0a580b7027e031c05380c88053035c0588011001e12e40ba80830042169405b813f018e00d402a8079027100860b8800e8023003c671817500220084005819f03e90046007800b02e2067c2d181f48017002c0c48011008a023406e4011831201fc005c0050016059405680a50286003a005c011001e168c2d083f50052002c749812e8053168c2d0802916b6001405e841103f20cf2008c00f0262020400885a30b4206a2008c16500e606940d180ad014a0042040cfb3077a04c402284bd001e0fe4187830d06320c5c0408165034602b40a381d28103075c014400f810a03440758045026212f47d98411001e0304045808f01ce020407683f9061a0c6405082070155039e0b28073028e039a076c08501a203ac04081a9033204aa040c08501a203ac09883ab010103ae07580ed0001038607080fa81db03ac068816501d6034403980f301a203ac05681f501da3c9c27a40f381da0ea400240eb81da021400283ab01d606aa076c671010903ae0cc81f481a302140d58ec103c9021604280ba815b113c00040ab88d6058a050c4270a22051c0c9408583c2021460c80e8810b02840428059025a06542d740a59e4e0002050c4b30a2a02140e3812d0b3e40a2042c03101e6053c0ad8247014202944dd40818062043406c81ab01da02ac09c407b84a6094202ec28b015900a6014803b829603640f1813e805307d42bb803b01ca059c0c4814b02f20364014813e807705d4018814b01b204fc01a80f5016e05f402e8179007602c2005c00b1f6100a62528029010101e6087803280b30eac002403f8826001201ec86d007a03ac07b8be8807b0ad45f6402f800e009c4d3402d83762a52006c3a1005e00f4006803f006200b40b3805900bd019e1858004805b0e8401f8031005e00f4006806703b206e402f81cb024200b2033c111022e03fa01fc00501ca003401e802f20123c7402f803f0b36420a01fc02f007a) (ReplayFast.packedGroup 5 0x29c00f805f017a004c0178f7f007a0092017c029004a02cc02e40258096003c01b8497078200a40208029009e00e40fa8fb30352016c1fe83fb07f228b2007c021004a02cc01d80a7037e00bc2498f89001d00de060802900ea07d401080630106026c01b80af1dea00aa031c0a300450106031802a806f07d40108039003e13840d4402f806e00a405980a7020e1484045809b002e01dc03885fb0126372c020802f00d501de03c805c806f00a405c8085006e146c09b84dd007b00ec05380b3001f00a40074037810a00ec059808f005200f41bd8521011601c42fd802d0022005c22383410c321d7c3b483731b2200dc05881810d3e01da042c029010a027401480c8813b1e7c77a802b0097012c01240858052021404e80a9018200aa024ca95154601240c0402581860092017c02f004902f61528ff2817707cc01240a3854a028a013c0270049022604481dc8007000c01240a1854a028204fc1dd013e0092045c08b004902e601282a501b500062bb800080f70a9403d40af854a080a04ec2a51ed1026e0ab80248133063c0ee40978aee347a04ace6d004902460c681dc811f0a9428f408d854a069a043cde303b902161528572810705ac012407f82fe077203ec563004901e62b0802480e716b4012406d82ee0772002c03f000901762d7802480b301cc012404b80a202140418021028a0084036808300f20214069806516ea02445a64007800e3ddc09c40219d26008402580b9089a0172025c021001a11dc749402980520092010ce9305160a2402e8d0b084e00cc0d881611d260174213828b0512342c028805b16b602fc0d8815f1a4e01ec02580590041012e0498051004a13dc03e402180963a4c02e84270cfe109402d802116b602fc0148087060e01fc03281b718ae2e840ef8c46810f06fc2d885af030e02540ab84db09b20262040c0b3006501f6274814a800f001c043407b800e0a8a03bc00711dd01be00389a680d7001c4f54037800e259a00bc0071329003605c8032800f001c01b80810065001e00b804518ce19dc0498037000e280c48f816d001a01ac6e68070808f34a40ee400d802e19dc003891f006e280c0a8816d152a024c0aa800d154617646f381dd008e01c404680770049011e1dc8dcf0bee07da006c007123e01bc023800700222a6400b800d004a001c01b8a0302a22a8c04985d900ef14fc0284047812601ac038804702da01bc6e6867680df005c00880c518cd011e01b804680d700dc0038601015e280c00b844f011e04ec04b85b71bad01a60068024809b15dc05d404383de009201bc0370126001c48f801700862a6409e8cb31b9e)) (q (ReplayFast.packedGroup 4 0x20401a4005800a00b2001c009000601c2004c0090016052a003c007002d000e001802c8013024c0048050800f0034003800f00a5000e0e78002801f013400140018002000a005c097000500262748002800f094c0014005871e000e00b80050302001c001806e800b00140168e710e361b748308050800f001c0068004800f010c002800900d2001a004c01b000b00cc002800f08ca06c406080110012021c055801300ae0e0c01a40098c5a00441b180c1000a003c23281b10052021c04480b50016002400a805f00e600842ba805903e9005604984090a42022c07e80708027029404c40118022003c23281b101260304002807f015a019c05d8031012a0de42a8807d084a10bc048806f002601c40a9809e80270074831400f802e0604013806f000a011a005c01903c100260368083020d001601480050016029c004805f011a007a004c029000a002c05380b3033a002402a8106801302340778022800b0014007800900a200540538012802b00a4093401381660734016400980520084183801500a100160078029000a03040094005801e135c0eb806119e600140508009077a016c03240098126003c27181b11e9601ec02480c70301001605b800f09ae075c03080091f12319c3e080048027135c6798f890055003e014800f004a) (ReplayFast.packedGroup 0 0x1c0018001000a42a2003c001000e0112002c03f0003001c0c080050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23667 : (runProg 6 (evenMask 217) (s23667,get4 s23667 0) p23667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h30 h36 h64 h78 h87 h90 h91 h92 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u28 := (R u92 Z1413 92)
  have u96 := (R u92 (R u91 (R u90 Z1440 90) 91) 92)
  have u84 := (R u92 (R u91 (R u90 Z1441 90) 91) 92)
  have u76 := (R u92 (R u91 (R u90 Z1442 90) 91) 92)
  have u124 := (R u92 (R u91 (R u90 Z1443 90) 91) 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4392 u23 23) u87 87) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1093,(R (R Z5224 u23 23) u87 87),Z1093,Z1093⟩,⟨(R u107 Z2241 107),(R (R Z7334 u16 16) u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u1 Z195 1),(R Z4751 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1338 90),(R (R (R Z5532 u23 23) u87 87) u96 96),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u49 Z2495 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3433⟩,⟨⟨Z380,(R (R Z4920 u76 76) u78 78),Z380,Z380⟩,⟨Z1772,(R Z5750 u124 124),Z1772,Z1772⟩,Z2681,Z3715⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z2049,(R Z6739 u30 30),Z2049,Z2049⟩,Z2847,(R (R Z3996 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4419 u23 23) u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z5273 u96 96),Z1125,Z1125⟩,⟨(R u45 Z2311 45),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3205 u128 128)⟩,⟨⟨Z261,Z4783,Z261,Z261⟩,⟨(R u91 Z1397 91),(R (R (R Z5549 u23 23) u87 87) u96 96),(R u91 Z1397 91),(R u91 Z1397 91)⟩,(R u49 Z2523 49),Z3488⟩,⟨⟨Z396,(R (R (R (R Z4970 u23 23) u36 36) u76 76) u87 87),Z396,Z396⟩,⟨Z1874,(R Z5774 u96 96),Z1874,Z1874⟩,Z2734,Z3771⟩,⟨⟨Z758,(R (R (R Z5111 u23 23) u78 78) u87 87),Z758,Z758⟩,⟨Z2083,(R (R Z6862 u64 64) u128 128),Z2083,Z2083⟩,Z2879,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4588 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1201,Z1201⟩,⟨(R u45 Z2334 45),(R (R Z7511 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4822 u23 23) u87 87),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1518,(R (R Z5566 u23 23) u87 87),Z1518,Z1518⟩,(R u113 Z2556 113),Z3547⟩,⟨⟨Z477,(R (R Z5014 u76 76) u96 96),Z477,Z477⟩,⟨(R u45 Z1892 45),(R Z5807 u36 36),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2773,Z3827⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5153 u78 78) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6942,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2960,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4696,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R Z5414 u84 84),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7677 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3375⟩,⟨⟨(R Z351 u87 87),(R Z4872 u36 36),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z5584 u23 23) u87 87) u124 124),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,(R u113 Z2617 113),Z3632⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z5053 u76 76),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1968,(R (R Z6346 u64 64) u128 128),Z1968,Z1968⟩,Z2818,Z3874⟩,⟨⟨Z996,(R (R Z5171 u78 78) u102 102),Z996,Z996⟩,⟨(R u43 Z2217 43),(R (R Z7035 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u107 Z3037 107),(R Z4241 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4405 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1098,(R (R Z5229 u23 23) u87 87),Z1098,Z1098⟩,⟨(R u43 Z2248 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z221 65),(R Z4757 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u90 Z1347 90) 92),(R (R Z5537 u23 23) u87 87),(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u113 Z2507 113),Z7837,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3451⟩,⟨⟨Z384,(R (R Z4928 u36 36) u76 76),Z384,Z384⟩,⟨(R Z1782 u102 102),(R (R (R Z5758 u36 36) u96 96) u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u49 Z2694 49),Z3739⟩,⟨⟨(R Z693 u16 16),(R Z5095 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z2057,(R Z6784 u30 30),Z2057,Z2057⟩,Z2856,Z4044⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4532,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1132,(R Z5304 u124 124),Z1132,Z1132⟩,⟨(R u109 Z2317 109),(R (R Z7410 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3209⟩,⟨⟨Z268,(R (R Z4791 u84 84) u102 102),Z268,Z268⟩,⟨(R Z1489 u30 30),(R (R (R Z5554 u23 23) u36 36) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2528 49),Z3496⟩,⟨⟨Z400,(R (R (R Z4974 u23 23) u76 76) u87 87),Z400,Z400⟩,⟨Z1878,(R Z5779 u96 96),Z1878,Z1878⟩,Z2748,Z3794⟩,⟨⟨Z775,(R (R Z5138 u78 78) u96 96),Z775,Z775⟩,⟨Z2093,Z6889,Z2093,Z2093⟩,(R Z2888 u128 128),(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4608 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1216,(R Z5372 u84 84),Z1216,Z1216⟩,⟨(R u45 Z2338 45),(R Z7569 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3325⟩,⟨⟨Z309,(R Z4849 u96 96),Z309,Z309⟩,⟨(R u90 Z1563 90),(R (R Z5572 u23 23) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,Z2575,Z3559⟩,⟨⟨(R u90 Z505 90),(R (R Z5019 u76 76) u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R Z1939 u102 102),(R Z5854 u124 124),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2783 u102 102),Z3845⟩,⟨⟨Z906,(R (R (R Z5157 u36 36) u78 78) u102 102),Z906,Z906⟩,⟨Z2176,Z6967,Z2176,Z2176⟩,(R u90 Z2982 90),(R (R Z4180 u78 78) u124 124)⟩⟩,⟨⟨⟨Z152,Z4708,Z152,Z152⟩,⟨(R (R Z1253 u84 84) u96 96),(R (R (R Z5423 u23 23) u87 87) u102 102),(R (R Z1253 u84 84) u96 96),(R (R Z1253 u84 84) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7682,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3384⟩,⟨⟨Z356,(R Z4898 u124 124),Z356,Z356⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z5709 u96 96) u102 102),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,Z2646,Z3641⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5063 u78 78) u96 96),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2018,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2018,Z2018⟩,Z2830,Z3878⟩,⟨⟨Z1005,(R Z5182 u78 78),Z1005,Z1005⟩,⟨(R u43 Z2224 43),(R (R Z7117 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 (R u91 Z3045 91) 107),Z4252⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4410 u23 23) u87 87) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5233 u23 23) u87 87),Z1105,Z1105⟩,⟨(R u107 Z2270 107),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z232 65),(R Z4761 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1353 90),(R (R Z5541 u23 23) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2511 113),Z3456⟩,⟨⟨Z388,(R Z4936 u76 76),Z388,Z388⟩,⟨(R u107 Z1827 107),(R (R Z5763 u96 96) u102 102),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2712 113),Z3759⟩,⟨⟨Z724,(R Z5101 u78 78),Z724,Z724⟩,⟨Z2064,(R Z6797 u30 30),Z2064,Z2064⟩,(R Z2864 u64 64),(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4548,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1137,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1137,Z1137⟩,⟨(R u109 Z2326 109),(R Z7425 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z272,Z4802,Z272,Z272⟩,⟨Z1495,(R (R (R Z5558 u23 23) u36 36) u87 87),Z1495,Z1495⟩,(R u49 Z2532 49),Z3506⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4978 u23 23) u76 76) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1882,(R Z5785 u96 96),Z1882,Z1882⟩,Z2754,Z3810⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z5143 u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨(R Z2097 u102 102),(R (R Z6916 u64 64) u128 128),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R Z2892 u128 128),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4636 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1220,(R (R Z5381 u84 84) u96 96),Z1220,Z1220⟩,⟨(R u109 Z2361 109),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3339⟩,⟨⟨Z330,Z4858,Z330,Z330⟩,⟨Z1576,(R (R Z5576 u23 23) u87 87),Z1576,Z1576⟩,(R u113 Z2602 113),Z3613⟩,⟨⟨(R u43 Z519 43),(R (R Z5035 u76 76) u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1953,(R Z6066 u30 30),Z1953,Z1953⟩,Z2787,Z3859⟩,⟨⟨(R u90 Z927 90),(R (R (R Z5162 u36 36) u78 78) u124 124),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z2202,(R (R Z6981 u64 64) u128 128),Z2202,Z2202⟩,(R u90 Z2992 90),(R (R Z4197 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4728 u124 124),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1279 u26 26),(R (R Z5427 u23 23) u87 87),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2479,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2479,Z2479⟩,Z3392⟩,⟨⟨Z363,(R (R Z4910 u76 76) u78 78),Z363,Z363⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5714 u96 96) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2660,Z3680⟩,⟨⟨(R u45 Z627 45),(R Z5072 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z2032,Z6624,Z2032,Z2032⟩,(R Z2837 u87 87),Z3882⟩,⟨⟨(R Z1065 u23 23),(R Z5189 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z2229 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3077 u28 28) u64 64),(R Z4340 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4414 u23 23) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5264,Z1114,Z1114⟩,⟨(R u45 Z2301 45),(R Z7389 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z244,(R Z4767 u78 78),Z244,Z244⟩,⟨(R u92 (R u91 Z1392 91) 92),(R (R (R Z5545 u23 23) u87 87) u96 96),(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,(R u113 Z2516 113),Z3463⟩,⟨⟨Z392,(R Z4961 u76 76),Z392,Z392⟩,⟨Z1866,(R (R Z5767 u96 96) u102 102),Z1866,Z1866⟩,(R u113 Z2719 113),Z3763⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z2075 u36 36),Z6824,(R Z2075 u36 36),(R Z2075 u36 36)⟩,Z2872,(R Z4080 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4570 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1144,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1144,Z1144⟩,⟨(R u45 Z2330 45),(R Z7456 u30 30),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4817 u23 23) u36 36) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1514,(R (R (R Z5562 u23 23) u87 87) u102 102),Z1514,Z1514⟩,(R u113 Z2552 113),Z3524⟩,⟨⟨Z466,(R Z5008 u76 76),Z466,Z466⟩,⟨Z1886,(R (R Z5789 u36 36) u102 102),Z1886,Z1886⟩,Z2762,Z3817⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5148 u36 36) u78 78) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2947,(R (R Z4154 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4680,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1224 u23 23),(R Z5408 u84 84),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7672 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3357⟩,⟨⟨(R Z347 u87 87),(R Z4864 u96 96),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u91 Z1611 91),(R (R Z5580 u23 23) u87 87),(R u91 Z1611 91),(R u91 Z1611 91)⟩,(R u113 Z2612 113),Z3617⟩,⟨⟨(R u107 Z551 107),(R Z5047 u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1962,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1962,Z1962⟩,(R Z2809 u23 23),Z3864⟩,⟨⟨Z990,(R (R Z5166 u78 78) u102 102),Z990,Z990⟩,⟨Z2206,(R (R Z7021 u64 64) u128 128),Z2206,Z2206⟩,(R u43 Z3005 43),(R Z4218 u36 36)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4743 u76 76) u102 102),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u90 Z1286 90),(R Z5456 u102 102),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2485 u128 128),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3412⟩,⟨⟨Z372,(R (R Z4915 u76 76) u78 78),Z372,Z372⟩,⟨Z1731,(R Z5727 u102 102),Z1731,Z1731⟩,(R Z2677 u84 84),Z3707⟩,⟨⟨(R u45 Z634 45),(R (R (R Z5080 u78 78) u84 84) u102 102),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z2044,Z6713,Z2044,Z2044⟩,Z2841,Z3886⟩,⟨⟨Z1077,(R (R Z5205 u84 84) u124 124),Z1077,Z1077⟩,⟨(R u107 Z2235 107),(R (R Z7292 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u45 Z3113 45),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4396 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1094 u87 87),(R (R (R Z5225 u23 23) u87 87) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z2243 43),(R Z7338 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z200 1),(R (R Z4752 u78 78) u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 (R u90 Z1344 90) 92),(R (R (R Z5533 u23 23) u36 36) u87 87),(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u49 Z2499 49),(R (R Z7831 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3434⟩,⟨⟨Z381,(R (R (R Z4923 u23 23) u76 76) u87 87),Z381,Z381⟩,⟨(R Z1778 u102 102),(R (R Z5754 u36 36) u96 96),(R Z1778 u102 102),(R Z1778 u102 102)⟩,(R u49 Z2682 49),Z3719⟩,⟨⟨(R u109 Z664 109),(R Z5091 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z2051,(R (R Z6763 u64 64) u128 128),Z2051,Z2051⟩,Z2850,(R Z4012 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4420 u23 23) u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1127,(R Z5275 u96 96),Z1127,Z1127⟩,⟨(R u45 Z2312 45),Z7399,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3206 u128 128)⟩,⟨⟨Z262,(R (R (R Z4785 u23 23) u84 84) u87 87),Z262,Z262⟩,⟨(R u91 Z1412 91),(R (R (R Z5550 u23 23) u87 87) u96 96),(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R u49 Z2525 49),Z3489⟩,⟨⟨Z397,(R (R (R (R Z4971 u23 23) u76 76) u87 87) u102 102),Z397,Z397⟩,⟨Z1875,(R Z5775 u96 96),Z1875,Z1875⟩,Z2736,Z3773⟩,⟨⟨Z772,(R (R (R (R Z5112 u23 23) u78 78) u87 87) u124 124),Z772,Z772⟩,⟨Z2084,(R (R Z6868 u64 64) u128 128),Z2084,Z2084⟩,Z2882,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4589 u36 36) u102 102),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1212,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1212,Z1212⟩,⟨(R u45 Z2335 45),(R Z7534 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3321⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R (R Z4823 u23 23) u87 87) u124 124),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u90 Z1550 90),(R (R Z5567 u23 23) u87 87),(R u90 Z1550 90),(R u90 Z1550 90)⟩,(R u113 Z2557 113),Z3550⟩,⟨⟨(R Z483 u26 26),(R (R Z5015 u76 76) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u45 Z1899 45),(R Z5834 u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2775,Z3829⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5154 u78 78) u96 96) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6945 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2971 u26 26),(R Z4168 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4700 u124 124),Z141,Z141⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R Z5420 u23 23) u87 87),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7678,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3378⟩,⟨⟨(R Z352 u87 87),(R Z4875 u36 36),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z5585 u23 23) u87 87) u124 124),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,Z2628,Z3633⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5054 u76 76) u124 124),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1996,(R (R Z6348 u64 64) u128 128),Z1996,Z1996⟩,Z2819,Z3875⟩,⟨⟨Z999,(R Z5174 u78 78),Z999,Z999⟩,⟨(R u43 Z2218 43),(R (R Z7036 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u107 (R u91 Z3041 91) 107),(R Z4243 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4407 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1099,(R (R Z5230 u23 23) u87 87),Z1099,Z1099⟩,⟨(R u43 Z2249 43),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z225 65),(R (R Z4758 u78 78) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u90 Z1348 90) 92),(R (R Z5538 u23 23) u87 87),(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u113 Z2508 113),Z7843,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3452⟩,⟨⟨Z385,(R Z4931 u76 76),Z385,Z385⟩,⟨(R u107 Z1815 107),(R (R Z5759 u36 36) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2699 49),Z3741⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5096 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z2058,Z6788,Z2058,Z2058⟩,Z2859,Z4048⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4533,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1133,(R Z5307 u124 124),Z1133,Z1133⟩,⟨(R u109 Z2323 109),Z7411,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3210 u128 128)⟩,⟨⟨Z269,(R Z4795 u84 84),Z269,Z269⟩,⟨(R Z1490 u30 30),(R (R (R Z5555 u23 23) u36 36) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u49 Z2529 49),Z3498⟩,⟨⟨Z401,(R (R (R Z4975 u23 23) u76 76) u87 87),Z401,Z401⟩,⟨Z1879,(R Z5782 u96 96),Z1879,Z1879⟩,Z2749,Z3795⟩,⟨⟨Z776,(R (R Z5139 u36 36) u78 78),Z776,Z776⟩,⟨Z2094,(R Z6892 u30 30),Z2094,Z2094⟩,Z2889,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4620 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R (R (R Z5374 u84 84) u96 96) u102 102),Z1217,Z1217⟩,⟨(R u45 Z2339 45),Z7574,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3326⟩,⟨⟨(R Z321 u23 23),(R Z4850 u36 36),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R Z1569 u78 78) u96 96),(R (R Z5573 u23 23) u87 87),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(R u49 Z2576 49),Z3560⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z5020 u76 76) u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1944,Z5858,Z1944,Z1944⟩,(R Z2784 u102 102),Z3848⟩,⟨⟨(R Z907 u26 26),(R (R Z5158 u36 36) u78 78),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z2177,(R Z6973 u30 30),Z2177,Z2177⟩,Z2989,(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z158,(R Z4712 u124 124),Z158,Z158⟩,⟨Z1254,(R (R Z5424 u23 23) u87 87),Z1254,Z1254⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7684 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3385⟩,⟨⟨Z357,Z4900,Z357,Z357⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5711 u96 96),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,(R Z2649 u36 36),Z3672⟩,⟨⟨Z618,(R (R Z5064 u36 36) u78 78),Z618,Z618⟩,⟨Z2020,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2020,Z2020⟩,Z2834,Z3879⟩,⟨⟨Z1008,(R Z5186 u78 78),Z1008,Z1008⟩,⟨(R u43 Z2225 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z3073 u64 64),(R Z4299 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4411 u23 23) u87 87) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1107,(R (R Z5234 u23 23) u87 87),Z1107,Z1107⟩,⟨(R u107 Z2273 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3158⟩,⟨⟨(R u65 Z233 65),(R Z4764 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1358 90),(R (R (R (R Z5542 u23 23) u36 36) u87 87) u96 96),(R u90 Z1358 90),(R u90 Z1358 90)⟩,(R u113 Z2512 113),Z3458⟩,⟨⟨Z389,(R (R (R (R Z4938 u23 23) u76 76) u84 84) u87 87),Z389,Z389⟩,⟨(R u107 Z1828 107),(R (R Z5764 u96 96) u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2713 113),Z3760⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2065,Z6801,Z2065,Z2065⟩,Z2867,(R (R (R Z4065 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4552,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1140,(R (R (R (R Z5330 u23 23) u84 84) u87 87) u96 96),Z1140,Z1140⟩,⟨(R u109 Z2327 109),Z7429,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z273,Z4812,Z273,Z273⟩,⟨Z1500,(R (R (R Z5559 u23 23) u87 87) u102 102),Z1500,Z1500⟩,(R u113 Z2549 113),Z3517⟩,⟨⟨Z455,(R (R Z5002 u76 76) u96 96),Z455,Z455⟩,⟨Z1883,(R (R Z5786 u96 96) u124 124),Z1883,Z1883⟩,Z2755,Z3811⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5144 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R Z2098 u102 102),(R (R Z6923 u16 16) u30 30),(R Z2098 u102 102),(R Z2098 u102 102)⟩,(R u49 Z2902 49),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4640 u102 102) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1221,(R (R Z5386 u36 36) u84 84),Z1221,Z1221⟩,⟨(R (R Z2381 u78 78) u102 102),(R Z7656 u30 30),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3351⟩,⟨⟨Z331,(R (R Z4859 u36 36) u96 96),Z331,Z331⟩,⟨Z1582,(R (R Z5577 u23 23) u87 87),Z1582,Z1582⟩,(R u113 Z2603 113),Z3614⟩,⟨⟨(R u43 Z521 43),(R Z5041 u76 76),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1955,Z6085,Z1955,Z1955⟩,Z2792,Z3860⟩,⟨⟨(R Z932 u84 84),(R (R Z5163 u36 36) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2203,(R (R Z6991 u64 64) u128 128),Z2203,Z2203⟩,(R Z2993 u124 124),(R (R Z4198 u23 23) u87 87)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4732,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u91 (R u90 Z1281 90) 91),(R (R (R Z5428 u23 23) u87 87) u124 124),(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨(R Z2482 u128 128),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3393⟩,⟨⟨Z365,(R (R (R Z4911 u76 76) u78 78) u96 96),Z365,Z365⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2666,Z3684⟩,⟨⟨(R u45 Z628 45),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z2038,(R (R Z6628 u64 64) u128 128),Z2038,Z2038⟩,(R Z2838 u87 87),Z3883⟩,⟨⟨Z1067,(R (R Z5190 u78 78) u124 124),Z1067,Z1067⟩,⟨(R u107 Z2230 107),(R (R Z7237 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3078 u28 28) u64 64),(R (R Z4377 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4416 u23 23) u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,(R (R Z5268 u36 36) u96 96),Z1122,Z1122⟩,⟨(R u45 Z2308 45),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R Z3183 u30 30)⟩,⟨⟨Z247,(R (R Z4770 u23 23) u87 87),Z247,Z247⟩,⟨(R u92 (R u91 Z1393 91) 92),(R (R (R Z5546 u23 23) u87 87) u96 96),(R u92 (R u91 Z1393 91) 92),(R u92 (R u91 Z1393 91) 92)⟩,(R u113 Z2517 113),Z3464⟩,⟨⟨Z393,(R Z4965 u76 76),Z393,Z393⟩,⟨Z1867,(R Z5770 u96 96),Z1867,Z1867⟩,(R u113 Z2720 113),Z3764⟩,⟨⟨Z752,(R (R (R Z5108 u23 23) u78 78) u87 87),Z752,Z752⟩,⟨Z2080,(R (R Z6828 u64 64) u128 128),Z2080,Z2080⟩,Z2873,(R (R Z4088 u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1145,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1145,Z1145⟩,⟨(R u45 Z2331 45),(R Z7457 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u128 128)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R (R Z4818 u23 23) u87 87) u102 102),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1515,(R (R (R (R Z5563 u23 23) u87 87) u102 102) u124 124),Z1515,Z1515⟩,(R u113 Z2553 113),Z3525⟩,⟨⟨Z470,(R Z5011 u76 76),Z470,Z470⟩,⟨Z1887,(R (R Z5792 u36 36) u102 102),Z1887,Z1887⟩,Z2764,Z3818⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5149 u78 78) u96 96) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6933,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2949,(R (R Z4156 u36 36) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4684 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1225 u23 23),(R Z5410 u84 84),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7673,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3359⟩,⟨⟨Z348,(R Z4867 u96 96),Z348,Z348⟩,⟨Z1614,(R (R (R Z5581 u23 23) u87 87) u124 124),Z1614,Z1614⟩,(R u113 Z2613 113),Z3618⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R Z5048 u76 76) u124 124),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1964,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1964,Z1964⟩,(R Z2810 u23 23),Z3866⟩,⟨⟨Z992,(R (R Z5168 u78 78) u102 102),Z992,Z992⟩,⟨(R u43 Z2213 43),Z7023,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u43 Z3007 43),Z4232⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4746 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u90 Z1287 90),(R Z5487 u102 102),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2486 u128 128),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3415⟩,⟨⟨(R Z374 u16 16),(R (R Z4916 u76 76) u78 78),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1754 u36 36),Z5737,(R Z1754 u36 36),(R Z1754 u36 36)⟩,(R (R Z2678 u84 84) u124 124),Z3708⟩,⟨⟨(R u109 Z657 109),(R (R Z5081 u78 78) u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z2046,Z6719,Z2046,Z2046⟩,Z2843,(R Z3976 u76 76)⟩,⟨⟨(R Z1089 u87 87),(R Z5207 u84 84),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z2238 107),(R Z7299 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u45 Z3115 45),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4400 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1095,(R (R (R Z5226 u23 23) u36 36) u87 87),Z1095,Z1095⟩,⟨(R u43 Z2245 43),(R Z7339 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z201 1),(R Z4753 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u90 Z1345 90) 92),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u49 Z2505 49),Z7833,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3437⟩,⟨⟨Z382,(R Z4926 u76 76),Z382,Z382⟩,⟨(R Z1779 u102 102),(R (R Z5756 u36 36) u96 96),(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R u49 Z2687 49),Z3733⟩,⟨⟨(R Z665 u78 78),(R (R Z5093 u36 36) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z2052,Z6779,Z2052,Z2052⟩,Z2852,Z4032⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4517 u36 36),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1128,(R Z5281 u36 36),Z1128,Z1128⟩,⟨(R u109 Z2315 109),(R Z7402 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3207 u128 128)⟩,⟨⟨Z263,(R Z4788 u84 84),Z263,Z263⟩,⟨Z1466,(R (R (R (R Z5551 u23 23) u36 36) u87 87) u102 102),Z1466,Z1466⟩,(R u49 Z2526 49),Z3491⟩,⟨⟨Z398,(R (R (R Z4972 u23 23) u76 76) u87 87),Z398,Z398⟩,⟨Z1876,(R Z5777 u96 96),Z1876,Z1876⟩,Z2743,Z3774⟩,⟨⟨Z773,(R (R (R Z5113 u23 23) u78 78) u87 87),Z773,Z773⟩,⟨Z2085,(R (R Z6873 u64 64) u128 128),Z2085,Z2085⟩,Z2885,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4600 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1213,(R (R Z5363 u84 84) u96 96),Z1213,Z1213⟩,⟨(R u45 Z2336 45),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3322⟩,⟨⟨Z300,(R (R Z4824 u23 23) u87 87),Z300,Z300⟩,⟨(R u90 Z1552 90),(R (R (R Z5569 u23 23) u87 87) u124 124),(R u90 Z1552 90),(R u90 Z1552 90)⟩,(R u113 Z2558 113),Z3553⟩,⟨⟨(R Z484 u26 26),(R (R Z5017 u76 76) u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u109 Z1930 109),Z5838,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2778,Z3830⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5155 u78 78) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2155,Z6959,Z2155,Z2155⟩,Z2978,(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z146,Z4704,Z146,Z146⟩,⟨(R (R Z1251 u87 87) u96 96),(R (R (R Z5421 u23 23) u87 87) u96 96),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2435,Z7679,Z2435,Z2435⟩,Z3380⟩,⟨⟨Z353,(R (R Z4880 u102 102) u124 124),Z353,Z353⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5586 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,Z2633,Z3635⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z5056 u76 76),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2006,(R Z6458 u30 30),Z2006,Z2006⟩,Z2821,Z3876⟩,⟨⟨Z1001,(R (R Z5175 u78 78) u124 124),Z1001,Z1001⟩,⟨(R u43 Z2222 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u107 Z3042 107),(R Z4244 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4408 u23 23) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R (R Z5231 u23 23) u87 87),Z1101,Z1101⟩,⟨(R u43 Z2252 43),(R (R Z7366 u16 16) u30 30),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z226 65),(R (R Z4759 u36 36) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u90 Z1349 90) 92),(R (R (R Z5539 u23 23) u87 87) u124 124),(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u113 Z2509 113),(R (R Z7851 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3454⟩,⟨⟨Z386,(R Z4932 u76 76),Z386,Z386⟩,⟨(R u107 Z1818 107),(R (R Z5760 u36 36) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2700 49),Z3756⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5098 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z2059,(R (R Z6792 u64 64) u128 128),Z2059,Z2059⟩,(R Z2861 u64 64),(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4536,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1134,(R Z5310 u124 124),Z1134,Z1134⟩,⟨(R u109 Z2324 109),(R Z7414 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3211⟩,⟨⟨Z270,(R (R Z4796 u84 84) u124 124),Z270,Z270⟩,⟨(R Z1491 u30 30),(R (R (R (R Z5556 u23 23) u36 36) u87 87) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u49 Z2530 49),Z3500⟩,⟨⟨Z402,(R (R (R (R Z4976 u23 23) u76 76) u87 87) u124 124),Z402,Z402⟩,⟨Z1880,(R (R Z5783 u96 96) u124 124),Z1880,Z1880⟩,Z2750,Z3799⟩,⟨⟨Z812,(R (R Z5140 u78 78) u102 102),Z812,Z812⟩,⟨Z2095,Z6895,Z2095,Z2095⟩,(R Z2890 u128 128),(R Z4124 u78 78)⟩⟩,⟨⟨⟨Z87,(R Z4628 u102 102),Z87,Z87⟩,⟨Z1218,(R (R Z5377 u84 84) u96 96),Z1218,Z1218⟩,⟨(R u109 Z2356 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3327⟩,⟨⟨(R Z323 u23 23),(R Z4851 u102 102),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1572,(R (R (R Z5574 u23 23) u87 87) u124 124),Z1572,Z1572⟩,(R u49 Z2579 49),Z3561⟩,⟨⟨Z512,(R (R Z5024 u36 36) u76 76),Z512,Z512⟩,⟨Z1947,(R (R Z6026 u64 64) u128 128),Z1947,Z1947⟩,(R Z2785 u102 102),Z3854⟩,⟨⟨(R Z908 u26 26),(R (R Z5159 u36 36) u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z2178,Z6976,Z2178,Z2178⟩,(R u90 Z2990 90),(R Z4185 u78 78)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4720,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1275 u26 26) u27 27),(R (R Z5425 u23 23) u87 87),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7686 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3388⟩,⟨⟨Z359,(R (R Z4906 u76 76) u78 78),Z359,Z359⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5712 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2650,Z3675⟩,⟨⟨(R u45 Z622 45),(R (R Z5065 u78 78) u102 102),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z2021,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2021,Z2021⟩,(R Z2835 u87 87),Z3880⟩,⟨⟨Z1042,(R (R Z5187 u78 78) u124 124),Z1042,Z1042⟩,⟨(R u107 Z2226 107),(R (R Z7162 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3074 u28 28) u64 64),(R (R Z4313 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4412 u23 23) u87 87) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z5258 u96 96),Z1108,Z1108⟩,⟨(R u45 Z2299 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u65 Z237 65),(R (R Z4765 u78 78) u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R u91 Z1388 91) 92),(R (R (R (R Z5543 u23 23) u87 87) u96 96) u102 102),(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,(R u113 Z2513 113),Z3460⟩,⟨⟨Z390,(R (R Z4950 u76 76) u84 84),Z390,Z390⟩,⟨Z1833,(R (R (R Z5765 u96 96) u102 102) u124 124),Z1833,Z1833⟩,(R u113 Z2714 113),Z3761⟩,⟨⟨(R Z747 u16 16),(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2069,(R (R Z6805 u64 64) u128 128),Z2069,Z2069⟩,Z2869,(R (R (R Z4067 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4556 u36 36) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1142,(R (R (R (R Z5331 u23 23) u36 36) u84 84) u87 87),Z1142,Z1142⟩,⟨(R u109 Z2328 109),Z7430,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z276,(R (R Z4815 u23 23) u87 87),Z276,Z276⟩,⟨Z1501,(R (R (R Z5560 u23 23) u87 87) u102 102),Z1501,Z1501⟩,(R u113 Z2550 113),Z3519⟩,⟨⟨Z459,(R (R Z5003 u36 36) u76 76),Z459,Z459⟩,⟨Z1884,(R (R Z5787 u96 96) u124 124),Z1884,Z1884⟩,Z2757,Z3813⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z5146 u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨(R Z2099 u102 102),(R Z6924 u16 16),(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2942,(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4644 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1222 u23 23),(R (R Z5393 u84 84) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3352⟩,⟨⟨Z335,(R (R Z4860 u96 96) u102 102),Z335,Z335⟩,⟨Z1588,(R (R (R Z5578 u23 23) u87 87) u124 124),Z1588,Z1588⟩,(R u113 Z2604 113),Z3615⟩,⟨⟨(R u43 Z525 43),(R Z5042 u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1956,Z6204,Z1956,Z1956⟩,Z2795,Z3861⟩,⟨⟨(R Z959 u23 23),(R (R Z5164 u36 36) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2204,(R Z7005 u30 30),Z2204,Z2204⟩,Z2999,(R (R Z4199 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4733 u76 76) u78 78),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z5429 u23 23) u87 87),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2483,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2483,Z2483⟩,Z3395⟩,⟨⟨Z366,(R (R (R Z4912 u36 36) u76 76) u78 78),Z366,Z366⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5720 u36 36),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2675 u124 124),Z3690⟩,⟨⟨(R u45 Z631 45),(R (R Z5077 u78 78) u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z2041,(R (R Z6686 u64 64) u128 128),Z2041,Z2041⟩,(R Z2839 u87 87),Z3884⟩,⟨⟨(R Z1068 u23 23),(R Z5192 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z2232 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3105,(R (R Z4378 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4417 u23 23) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R (R Z5269 u96 96) u102 102),Z1123,Z1123⟩,⟨(R u45 Z2309 45),(R Z7392 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z249,(R Z4774 u96 96),Z249,Z249⟩,⟨(R u92 (R u91 Z1394 91) 92),(R (R (R Z5547 u23 23) u87 87) u96 96),(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,(R u113 Z2518 113),Z3465⟩,⟨⟨Z394,(R (R (R Z4968 u23 23) u76 76) u87 87),Z394,Z394⟩,⟨Z1870,(R (R Z5771 u96 96) u124 124),Z1870,Z1870⟩,(R u113 Z2725 113),Z3765⟩,⟨⟨Z753,(R (R (R Z5109 u23 23) u78 78) u87 87),Z753,Z753⟩,⟨Z2081,(R Z6851 u30 30),Z2081,Z2081⟩,Z2876,(R (R Z4092 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4576 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1146,(R (R (R Z5336 u23 23) u84 84) u87 87),Z1146,Z1146⟩,⟨(R u45 Z2332 45),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z296 u102 102),(R (R Z4820 u23 23) u87 87),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1516,(R (R (R Z5564 u23 23) u87 87) u102 102),Z1516,Z1516⟩,(R u113 Z2554 113),Z3545⟩,⟨⟨Z472,(R (R (R Z5012 u36 36) u76 76) u96 96),Z472,Z472⟩,⟨Z1888,(R Z5798 u36 36),Z1888,Z1888⟩,Z2769,Z3825⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5150 u78 78) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6934,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2957,(R (R Z4157 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4688,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1227,(R (R Z5412 u84 84) u124 124),Z1227,Z1227⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7674,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3372⟩,⟨⟨(R Z349 u87 87),(R (R Z4868 u36 36) u102 102),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u91 Z1617 91),(R (R Z5582 u23 23) u87 87),(R u91 Z1617 91),(R u91 Z1617 91)⟩,(R u113 Z2614 113),Z3619⟩,⟨⟨(R u107 Z556 107),(R Z5050 u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1965,(R Z6314 u30 30),Z1965,Z1965⟩,Z2815,Z3868⟩,⟨⟨Z993,(R (R (R Z5169 u78 78) u102 102) u124 124),Z993,Z993⟩,⟨(R u43 Z2214 43),(R (R Z7026 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3011 43),Z4236⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4747 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1334 90) 92),Z5502,(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u49 Z2490 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3418⟩,⟨⟨(R Z375 u16 16),(R (R Z4917 u76 76) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1755 u36 36),Z5743,(R Z1755 u36 36),(R Z1755 u36 36)⟩,(R (R Z2679 u84 84) u124 124),Z3710⟩,⟨⟨(R u109 Z659 109),(R (R Z5086 u78 78) u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z2047,(R Z6722 u30 30),Z2047,Z2047⟩,Z2844,(R Z3980 u78 78)⟩,⟨⟨(R Z1090 u87 87),(R (R Z5208 u23 23) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z2239 107),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3119 45),(R (R (R Z4388 u23 23) u36 36) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4404 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1096,(R (R (R Z5227 u23 23) u87 87) u102 102),Z1096,Z1096⟩,⟨(R u43 Z2246 43),(R Z7340 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u92 (R u90 Z1346 90) 92),(R (R Z5536 u23 23) u87 87),(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u113 Z2506 113),Z7834,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3439⟩,⟨⟨Z383,(R (R Z4927 u76 76) u96 96),Z383,Z383⟩,⟨(R Z1780 u102 102),(R (R Z5757 u36 36) u96 96),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R u49 Z2688 49),Z3735⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5094 u78 78) u102 102),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2053,Z6781,Z2053,Z2053⟩,Z2853,Z4036⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4520 u36 36),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,(R Z5284 u36 36),Z1131,Z1131⟩,⟨(R u109 Z2316 109),Z7406,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3208 u128 128)⟩,⟨⟨Z267,(R (R Z4789 u84 84) u96 96),Z267,Z267⟩,⟨Z1477,(R (R (R Z5553 u23 23) u36 36) u87 87),Z1477,Z1477⟩,(R u49 Z2527 49),Z3495⟩,⟨⟨Z399,(R (R (R Z4973 u23 23) u76 76) u87 87),Z399,Z399⟩,⟨Z1877,(R Z5778 u96 96),Z1877,Z1877⟩,Z2745,Z3793⟩,⟨⟨Z774,(R (R (R Z5114 u23 23) u78 78) u87 87),Z774,Z774⟩,⟨Z2092,(R (R Z6883 u64 64) u128 128),Z2092,Z2092⟩,(R Z2887 u128 128),(R (R Z4112 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4606 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1215,(R (R Z5370 u84 84) u124 124),Z1215,Z1215⟩,⟨(R u45 Z2337 45),(R (R Z7545 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3324⟩,⟨⟨Z302,(R (R Z4825 u23 23) u87 87),Z302,Z302⟩,⟨Z1554,(R (R Z5570 u23 23) u87 87),Z1554,Z1554⟩,Z2574,Z3557⟩,⟨⟨(R u90 Z495 90),(R (R (R Z5018 u76 76) u96 96) u124 124),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u109 Z1931 109),Z5842,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2781 u102 102),Z3831⟩,⟨⟨(R Z904 u26 26),(R (R Z5156 u78 78) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z2175,(R Z6962 u30 30),Z2175,Z2175⟩,(R u90 Z2979 90),(R Z4176 u78 78)⟩⟩,⟨⟨⟨Z149,Z4707,Z149,Z149⟩,⟨(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z5422 u23 23) u36 36) u87 87),(R (R (R Z1252 u84 84) u87 87) u96 96),(R (R (R Z1252 u84 84) u87 87) u96 96)⟩,⟨(R Z2457 u16 16),(R (R Z7681 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3382⟩,⟨⟨Z354,Z4897,Z354,Z354⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5708 u36 36) u96 96),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,Z2639,Z3639⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2017,Z6504,Z2017,Z2017⟩,Z2827,Z3877⟩,⟨⟨Z1002,(R Z5177 u78 78),Z1002,Z1002⟩,⟨(R u43 Z2223 43),Z7112,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u107 (R u91 Z3044 91) 107),Z4249⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4409 u23 23) u87 87) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1102,(R (R (R Z5232 u23 23) u87 87) u124 124),Z1102,Z1102⟩,⟨(R u107 Z2269 107),(R (R Z7368 u16 16) u30 30),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z4760 u78 78) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1350 90),(R (R Z5540 u23 23) u87 87),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u113 Z2510 113),(R (R Z7852 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3455⟩,⟨⟨Z387,(R Z4933 u76 76),Z387,Z387⟩,⟨(R u107 Z1819 107),(R (R Z5762 u96 96) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2708 113),Z3758⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5099 u78 78) u124 124),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z2063,Z6794,Z2063,Z2063⟩,(R Z2862 u64 64),(R Z4054 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4540,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1135,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1135,Z1135⟩,⟨(R u109 Z2325 109),Z7419,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z271,(R (R Z4799 u23 23) u87 87),Z271,Z271⟩,⟨Z1494,(R (R (R Z5557 u23 23) u36 36) u87 87),Z1494,Z1494⟩,(R u49 Z2531 49),Z3501⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4977 u23 23) u76 76) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1881,(R Z5784 u96 96),Z1881,Z1881⟩,Z2752,Z3800⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R Z5141 u78 78),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨(R Z2096 u102 102),(R (R Z6900 u64 64) u128 128),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2891 u128 128),(R Z4132 u78 78)⟩⟩,⟨⟨⟨Z88,(R Z4632 u102 102),Z88,Z88⟩,⟨Z1219,(R (R Z5378 u84 84) u96 96),Z1219,Z1219⟩,⟨(R u109 Z2358 109),(R Z7601 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3328⟩,⟨⟨Z328,(R Z4856 u124 124),Z328,Z328⟩,⟨Z1575,(R (R Z5575 u23 23) u87 87),Z1575,Z1575⟩,(R u49 Z2588 49),Z3589⟩,⟨⟨(R u43 Z516 43),(R (R Z5028 u36 36) u76 76),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1950,(R (R Z6028 u64 64) u128 128),Z1950,Z1950⟩,(R Z2786 u102 102),Z3858⟩,⟨⟨(R u90 Z926 90),(R (R Z5161 u36 36) u78 78),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z2195,Z6978,Z2195,Z2195⟩,(R u90 Z2991 90),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4724 u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R (R Z1278 u26 26) u27 27),(R (R Z5426 u23 23) u87 87),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2476,(R (R Z7687 u64 64) u128 128),Z2476,Z2476⟩,Z3390⟩,⟨⟨Z360,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87),Z360,Z360⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5713 u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2651 u36 36),Z3677⟩,⟨⟨(R u45 Z625 45),(R Z5071 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z2029,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2029,Z2029⟩,(R Z2836 u87 87),Z3881⟩,⟨⟨(R Z1063 u23 23),(R Z5188 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z2228 107),(R Z7185 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3075 u28 28) u64 64),(R (R Z4315 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4413 u23 23) u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1111,(R Z5259 u36 36),Z1111,Z1111⟩,⟨(R u45 Z2300 45),(R Z7388 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z4766 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R (R (R Z5544 u23 23) u87 87) u96 96),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,(R u113 Z2515 113),Z3462⟩,⟨⟨Z391,(R (R (R Z4952 u23 23) u76 76) u87 87),Z391,Z391⟩,⟨Z1864,(R (R Z5766 u96 96) u102 102),Z1864,Z1864⟩,(R u113 Z2718 113),Z3762⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5106 u23 23) u36 36) u78 78) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z2072 u36 36),(R Z6820 u30 30),(R Z2072 u36 36),(R Z2072 u36 36)⟩,Z2870,(R (R (R Z4068 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4560 u96 96) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1143,(R (R (R (R Z5332 u23 23) u84 84) u87 87) u102 102),Z1143,Z1143⟩,⟨Z2329,(R (R Z7433 u64 64) u128 128),Z2329,Z2329⟩,(R Z3258 u128 128)⟩,⟨⟨Z285,(R (R (R Z4816 u23 23) u87 87) u96 96),Z285,Z285⟩,⟨Z1513,(R (R (R Z5561 u23 23) u87 87) u102 102),Z1513,Z1513⟩,(R u113 Z2551 113),Z3521⟩,⟨⟨Z460,(R Z5007 u76 76),Z460,Z460⟩,⟨Z1885,(R Z5788 u96 96),Z1885,Z1885⟩,Z2760,Z3816⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5147 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z2101 u102 102),(R Z6928 u16 16),(R Z2101 u102 102),(R Z2101 u102 102)⟩,Z2946,(R (R Z4152 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4676,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1223 u23 23),(R Z5406 u84 84),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7666 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3353⟩,⟨⟨Z344,(R Z4861 u96 96),Z344,Z344⟩,⟨(R u91 Z1610 91),(R (R Z5579 u23 23) u87 87),(R u91 Z1610 91),(R u91 Z1610 91)⟩,(R u113 Z2605 113),Z3616⟩,⟨⟨(R u43 Z530 43),(R (R Z5044 u76 76) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1959,(R Z6269 u16 16),Z1959,Z1959⟩,Z2808,Z3863⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5165 u78 78) u102 102),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2205,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2205,Z2205⟩,(R u43 Z3002 43),(R (R Z4200 u23 23) u87 87)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4737 u23 23) u76 76) u87 87),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u91 (R u90 Z1284 90) 91),(R (R Z5430 u23 23) u87 87),(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨(R Z2484 u128 128),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3397⟩,⟨⟨Z369,(R (R (R Z4913 u76 76) u78 78) u102 102),Z369,Z369⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5724 u36 36),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2676 u84 84) u124 124),Z3691⟩,⟨⟨(R u45 Z633 45),(R (R (R Z5079 u36 36) u78 78) u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2043,(R (R Z6688 u64 64) u128 128),Z2043,Z2043⟩,Z2840,Z3885⟩,⟨⟨Z1076,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1076,Z1076⟩,⟨(R u107 Z2233 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u45 Z3108 45),(R (R Z4380 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4418 u23 23) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z5270 u96 96),Z1124,Z1124⟩,⟨(R u45 Z2310 45),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3201⟩,⟨⟨Z258,(R Z4775 u36 36),Z258,Z258⟩,⟨(R u92 (R u91 Z1395 91) 92),(R (R (R (R Z5548 u23 23) u87 87) u96 96) u124 124),(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,(R u113 Z2521 113),Z3467⟩,⟨⟨Z395,(R (R (R (R Z4969 u23 23) u76 76) u87 87) u96 96),Z395,Z395⟩,⟨Z1873,(R Z5773 u96 96),Z1873,Z1873⟩,(R u113 Z2726 113),Z3769⟩,⟨⟨Z755,(R (R (R Z5110 u23 23) u78 78) u87 87),Z755,Z755⟩,⟨Z2082,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2082,Z2082⟩,Z2878,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4586 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1147,(R (R (R (R Z5337 u23 23) u84 84) u87 87) u124 124),Z1147,Z1147⟩,⟨(R u45 Z2333 45),Z7507,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3263⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4821 u23 23) u87 87),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1517,(R (R (R Z5565 u23 23) u87 87) u102 102),Z1517,Z1517⟩,(R u113 Z2555 113),Z3546⟩,⟨⟨Z474,(R (R (R Z5013 u76 76) u96 96) u102 102),Z474,Z474⟩,⟨Z1889,(R Z5802 u36 36),Z1889,Z1889⟩,Z2771,Z3826⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5151 u78 78) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6937 u30 30),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2958,(R (R Z4160 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4692,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1243,(R Z5413 u84 84),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7675,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3373⟩,⟨⟨(R Z350 u87 87),(R Z4869 u36 36),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z5583 u23 23) u87 87),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,(R u113 Z2616 113),Z3620⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z5052 u76 76),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1967,Z6320,Z1967,Z1967⟩,Z2816,Z3873⟩,⟨⟨Z995,(R (R Z5170 u78 78) u102 102),Z995,Z995⟩,⟨(R u43 Z2216 43),(R (R Z7033 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3016 43),Z4240⟩⟩,⟨⟨⟨Z194,(R Z4750 u76 76),Z194,Z194⟩,⟨(R u92 (R u90 Z1335 90) 92),Z5505,(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u49 Z2491 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3432⟩,⟨⟨(R Z377 u16 16),(R (R Z4919 u76 76) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1771,Z5746,Z1771,Z1771⟩,(R (R Z2680 u84 84) u124 124),Z3713⟩,⟨⟨(R u109 Z660 109),(R (R Z5087 u78 78) u84 84),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z2048,Z6736,Z2048,Z2048⟩,Z2846,(R (R Z3994 u23 23) u87 87)⟩,⟨⟨(R Z1091 u87 87),(R Z5219 u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z2240 107),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3121 45),(R (R (R Z4390 u23 23) u87 87) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23667 ok23667)
