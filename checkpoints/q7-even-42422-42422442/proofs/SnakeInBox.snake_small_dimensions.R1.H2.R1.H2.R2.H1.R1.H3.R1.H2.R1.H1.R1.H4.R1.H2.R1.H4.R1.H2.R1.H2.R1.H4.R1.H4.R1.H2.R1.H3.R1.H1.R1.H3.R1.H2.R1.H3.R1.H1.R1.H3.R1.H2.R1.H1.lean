import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36516 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 11408965674) (lf 57349)) (node (lf 11342766215) (lf 1008922875703066708) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162573) (lf 9371846803936382615596) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145191) (lf 936836692550746120) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454313395251101828) (lf 3309923) (lf 129756331606096) (lf 7379454313395251101828)) (node (lf 1062952877763625100) (lf 954842291477364752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 101553901350691461164236816) (lf 918844280247222330) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856929871) (lf 765688906225369100) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 26939175854093) (lf 86865915363358) (lf 26939175854093) (lf 26939175854093)) (node (lf 11946737814) (lf 7822230222052832739358) (lf 11946737814) (lf 11946737814)) (node (lf 5973385289) (lf 9371900862525073948744) (lf 5973385289) (lf 5973385289)) (node (lf 16443662549) (lf 97866467442738) (lf 16443662549) (lf 16443662549))) (node (node (lf 86871821664394) (lf 1135014320561684532) (lf 86871821664394) (lf 86871821664394)) (node (lf 125907840344261) (lf 864783491727310888) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 122606552743972) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227907) (lf 13154648132) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597579) (lf 3227973) (lf 458800) (lf 1597579)) (node (lf 57727649128485) (lf 1135039058432458864) (lf 57727649128485) (lf 57727649128485)) (node (lf 121509793800333) (lf 9371954890327439704108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742795) (lf 74770549178376) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3441009) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 8855337954478412857360) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 1135023662652096570) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194319) (lf 1062952875548573708) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520417992841) (lf 1008913529518686238) (lf 88520417992841) (lf 88520417992841)) (node (lf 139100905971885) (lf 7600923336363444011038) (lf 139100905971885) (lf 139100905971885)) (node (lf 1007643) (lf 9372026965513663807564) (lf 1007643) (lf 1007643)) (node (lf 1684415537856004198) (lf 12751896638) (lf 1684415537856004198) (lf 1684415537856004198))) (node (node (lf 105014166282395) (lf 131948912001059) (lf 105014166282395) (lf 105014166282395)) (node (lf 15503843527) (lf 8265042157312772997160) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 14161510448) (lf 1990887) (lf 1990887)) (node (lf 3211535) (lf 6567806592340562624548) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3490125) (lf 1062947375842525234) (lf 13221601413)) (node (lf 127554691563656) (lf 9371657637358869921808) (lf 127554691563656) (lf 127554691563656)) (node (lf 100949364644900102929465358) (lf 7822284277342989189172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662989) (lf 104462731952136) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 9371900831738748370960) (lf 1466419) (lf 1466419)) (node (lf 1990867) (lf 7822338327135587500096) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 936852086116188174) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 954870334661230632) (lf 12013723795) (lf 12013723795)) (node (lf 12953575583) (lf 7822347315643144585246) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 91270202916902) (lf 17114816747) (lf 17114816747))) (node (node (lf 123158188531856) (lf 927848738507571264) (lf 123158188531856) (lf 123158188531856)) (node (lf 114912455614601) (lf 9372080988917983051816) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 1728700) (lf 7852564549) (lf 7852564549)) (node (lf 3440925) (lf 855774093315080228) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751537159) (lf 3391835) (lf 1044942878306795588) (lf 2751537159)) (node (lf 26941055082509) (lf 7822194185559232315408) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 8855392017465150701620) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057823917) (lf 87970325856268) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87420906365063) (lf 878307490117713936) (lf 87420906365063) (lf 87420906365063)) (node (lf 99517816152213) (lf 9371702681051725103134) (lf 99517816152213) (lf 99517816152213)) (node (lf 974931) (lf 9371954901322555981888) (lf 974931) (lf 974931)) (node (lf 132506990739664) (lf 90169886048292) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10671546503) (lf 1080958479508570156) (lf 10671546503) (lf 10671546503)) (node (lf 12953567420) (lf 774711498777133096) (lf 12953567420) (lf 12953567420)) (node (lf 16980353229) (lf 122608164110348) (lf 16980353229) (lf 16980353229)) (node (lf 1139548160517701820) (lf 129753110380592) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 125906229469349) (lf 1080973874818842696) (lf 125906229469349) (lf 125906229469349)) (node (lf 7181295691) (lf 1080958476085575724) (lf 7181295691) (lf 7181295691)) (node (lf 108203214782563847118569510) (lf 720654014831771656) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3227943) (lf 855775192826642470) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162431) (lf 12617859114) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 1135023662652096547) (lf 1384489) (lf 1384489)) (node (lf 100344827885064449117683724) (lf 9298077842039919706156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108608430249) (lf 738665108900970504) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1006739467) (lf 3228009) (lf 1006739467) (lf 1006739467)) (node (lf 12819193999) (lf 1143993478645497872) (lf 12819193999) (lf 12819193999)) (node (lf 114912858316945) (lf 1135017065582231610) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 9002776796880513089548) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44533509398543) (lf 864777994370547742) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362543157) (lf 9371756724247253647390) (lf 4362543157) (lf 4362543157)) (node (lf 729161) (lf 9372026963314640552008) (lf 729161) (lf 729161)) (node (lf 16980549861) (lf 11946590258) (lf 16980549861) (lf 16980549861))) (node (node (lf 156136825372684) (lf 105564055535674) (lf 156136825372684) (lf 156136825372684)) (node (lf 117111747289221) (lf 1080956277062320168) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976714698912) (lf 122608164306980) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 13959954512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3375433) (lf 129754989428784) (lf 872488965)) (node (lf 31339370061833) (lf 6198817656675055681552) (lf 31339370061833) (lf 31339370061833)) (node (lf 8117504253868195217548) (lf 864790088797077556) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1071931485487235080) (lf 16040960235) (lf 16040960235))) (node (node (lf 5167521805) (lf 3178869) (lf 5167521805) (lf 5167521805)) (node (lf 62126769446957) (lf 7822338300747308433424) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353681) (lf 1144037459110920250) (lf 132506252353681) (lf 132506252353681)) (node (lf 140203773452495) (lf 114358605185036) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114908697043081) (lf 1134996726899245086) (lf 114908697043081) (lf 114908697043081)) (node (lf 138551150149804) (lf 9298023791147809767454) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810635) (lf 9298113889528636407886) (lf 1810635) (lf 1810635)) (node (lf 16376463576) (lf 13959856208) (lf 16376463576) (lf 16376463576))) (node (node (lf 8191210140627843104910) (lf 138549404860474) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729796874309) (lf 8265060171711282511912) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925315) (lf 134154579509296) (lf 1925315) (lf 1925315)) (node (lf 3440913) (lf 8707628904894762926116) (lf 3440913) (lf 3440913)))) (node (node (node (lf 7231862348606289805445) (lf 3457359) (lf 9003074055346641010738) (lf 7231862348606289805445)) (node (lf 10994736881380117200906) (lf 7084306408210998558736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 9371810779537410097204) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792233005) (lf 129751499767816) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308936883) (lf 9298239956233342550032) (lf 16308936883) (lf 16308936883)) (node (lf 12544308438262711230546) (lf 9371864829330008408128) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577312605488510992432) (lf 90170692108324) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 98966046916740) (lf 864785690750451747) (lf 98966046916740) (lf 98966046916740)) (node (lf 2089151) (lf 9371873817837565493278) (lf 2089151) (lf 2089151)) (node (lf 794717) (lf 9372081028500401651824) (lf 794717) (lf 794717)) (node (lf 1711436586065756252) (lf 103365502828586) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 417827) (lf 1008911876090257472) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 7527082324569524437036) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 14161526846) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 936852087592583204) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899086345) (lf 3318163) (lf 13960183888) (lf 4899086345)) (node (lf 95119232770189) (lf 9371720687753653223440) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412305) (lf 9371954894725486215220) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104127590605) (lf 1062937482385784844) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124972175) (lf 954852740864573456) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460773) (lf 7379472335485979164702) (lf 134702859460773) (lf 134702859460773)) (node (lf 581655) (lf 7600977402648716738632) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 1098968478964940836) (lf 16443662515) (lf 16443662515))) (node (node (lf 153937533648904) (lf 98959939239971) (lf 153937533648904) (lf 153937533648904)) (node (lf 565315) (lf 9297933724652820332584) (lf 565315) (lf 565315)) (node (lf 778271) (lf 14161281172) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 12617777208) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8412526040113757855906) (lf 954875276826345507) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15772262603) (lf 7527136367765052981292) (lf 15772262603) (lf 15772262603)) (node (lf 16040911047) (lf 738671711876317192) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 11140530214) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3408193) (lf 97860293378096) (lf 1335429)) (node (lf 57727112241189) (lf 1144030866671910996) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306155323595) (lf 9298086849239174463532) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241449) (lf 8707601867903835865096) (lf 15638241449) (lf 15638241449))) (node (node (lf 9597722763) (lf 3195245) (lf 9597722763) (lf 9597722763)) (node (lf 16040583335) (lf 7822284257551779889168) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353743) (lf 1135019264605519930) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 103363488645132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 44533509398537) (lf 927848736225869854) (lf 44533509398537) (lf 44533509398537)) (node (lf 34638576115755) (lf 927828389891883038) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 9298086866831360507980) (lf 15101272265) (lf 15101272265)) (node (lf 16443547829) (lf 1212472) (lf 16443547829) (lf 16443547829))) (node (node (lf 34636696870927) (lf 112163272884282) (lf 34636696870927) (lf 34636696870927)) (node (lf 8412670170696942895236) (lf 7527136365566029725736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 14161313828) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 15839002732) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3490121) (lf 12751192112) (lf 4630618117)) (node (lf 92919941079177) (lf 7084261372214724771856) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 954862082686664756) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 1044909887320424456) (lf 16846282987) (lf 16846282987))) (node (node (lf 95117487743115) (lf 3277175) (lf 95117487743115) (lf 95117487743115)) (node (lf 62125695639569) (lf 9371864802941729341456) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966672) (lf 7527172407557188288576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 9372026984762366017742) (lf 765699907113009166) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 936828446616682632) (lf 1144001175226966046) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823350956091) (lf 8855337962174994251806) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 9298239990318203011150) (lf 1826971) (lf 1826971)) (node (lf 8389615723) (lf 765702107344224292) (lf 8389615723) (lf 8389615723))) (node (node (lf 123705863954577) (lf 139646432993338) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527527676485877828) (lf 8855392010868080934952) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1597603) (lf 1728568) (lf 1597603) (lf 1597603)) (node (lf 3375385) (lf 90163711967268) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 1540152) (lf 9597689991)) (node (lf 1053936882281627786) (lf 8855193839290336739344) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297806) (lf 8265060178308352278580) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 738671712144752652) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43432789794823) (lf 3539327) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579237) (lf 6641584558137745408030) (lf 31339638579237) (lf 31339638579237)) (node (lf 8117540287063797563540) (lf 9298086860234290741312) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192107241) (lf 10738630712) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 900814494413422636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356228145) (lf 9371900839435329765406) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 116007603994632) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245757) (lf 1098971778305130538) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 8560262142083443769540) (lf 9297969755648862617644) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 720652915320127496) (lf 15906676933) (lf 15906676933)) (node (lf 3490079) (lf 8707718976887310499876) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92918464454791) (lf 3473761) (lf 15973449838) (lf 92918464454791)) (node (lf 130303739125901) (lf 8264952072126085890064) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 900825483422728250) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298240007368016167116) (lf 6567779557548658819084) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706443) (lf 1134996725959720976) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574692) (lf 8855211861385427648542) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827033) (lf 9371864833728054919240) (lf 1827033) (lf 1827033)) (node (lf 68727329415253) (lf 1062942980480794666) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 14161281080) (lf 1826975) (lf 1826975)) (node (lf 115457101795695841518534718) (lf 114361827065936) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368103) (lf 1135019269370642508) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 8855301941074556616748) (lf 1679437) (lf 1679437)) (node (lf 62129454243881) (lf 936830095480979464) (lf 62129454243881) (lf 62129454243881)) (node (lf 3178801) (lf 801734195516145706) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 11945787440) (lf 1335431)) (node (lf 31338833174537) (lf 1135030259721961539) (lf 31338833174537) (lf 31338833174537)) (node (lf 130306155323589) (lf 9298113870836938735660) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 91268592222216) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 130854635782310) (lf 9371810759746200797200) (lf 130854635782310) (lf 130854635782310)) (node (lf 132505178579145) (lf 1135020364117164090) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058063) (lf 9395634188) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10035389090457605734408) (lf 954870333990141982) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 94905178124557991190806554) (lf 1134993975837933598) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007709) (lf 9298113888429124780108) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 127555966500968) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551960982613777367054) (lf 116553870237754) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 8855301938875533361192) (lf 6912860231) (lf 6912860231)) (node (lf 1925349) (lf 1004407181917274154) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 7674593222366639472676) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11074084997) (lf 3375437) (lf 13959299120) (lf 11074084997)) (node (lf 92919873962120) (lf 7822131135164449013776) (lf 92919873962120) (lf 92919873962120)) (node (lf 61028197556295) (lf 1144013269854797876) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 936852085713534984) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124826914660876304) (lf 9371873810140984098832) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 942163) (lf 8855337980866691924032) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 10738581518) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10109185075051814371347) (lf 107213658472488) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1432213955031851066) (lf 8265060166213724373022) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 2056395) (lf 9298167936022699835476) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 1044925284241702948) (lf 17114833147) (lf 17114833147))) (node (node (lf 123156108132496) (lf 918839888039215168) (lf 123156108132496) (lf 123156108132496)) (node (lf 99135754527527676485861384) (lf 9298167911833444024360) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 129756533588076) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 1098968476816900132) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208351879) (lf 3490133) (lf 15838576696) (lf 11208351879)) (node (lf 59926672416811) (lf 774698304637599760) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535523156041) (lf 8855364995867386429492) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 1062930885316018188) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961593097067773902854) (lf 79168729800720) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1387172460663054386) (lf 7822176178857304195102) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 729159) (lf 9298113881832055013440) (lf 729159) (lf 729159)) (node (lf 132507124990184) (lf 1310868) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 253975) (lf 1008900880973791267) (lf 253975) (lf 253975)) (node (lf 1441187619047669808) (lf 9298239963929923944478) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305037) (lf 87970326142988) (lf 15101305037) (lf 15101305037)) (node (lf 139104127525053) (lf 12617777200) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88255274378863047984037892) (lf 918844288233209928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769480) (lf 918828887084318764) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 846753704886501384) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 9003074047650059616292) (lf 3227941) (lf 3227941)))) (node (node (node (lf 110512261111941) (lf 3162467) (lf 8707800059272789360708) (lf 110512261111941)) (node (lf 846771849111306380) (lf 864770297587777552) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62128917192777) (lf 1008911876090232890) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298226494919463764140) (lf 8707601870102859120652) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 13892837519) (lf 774708756708950046) (lf 13892837519) (lf 13892837519)) (node (lf 12013854871) (lf 7084360459103108497438) (lf 12013854871) (lf 12013854871)) (node (lf 1630359) (lf 9371873840927309676616) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798452) (lf 104463537258544) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 483355) (lf 1008905279020367907) (lf 483355) (lf 483355)) (node (lf 97926681079912863791333380) (lf 8264952085320225423400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 14966816928) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1148555359906676926) (lf 134153036365940) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10847144904496058220550) (lf 1135020366734786638) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 42336231399437) (lf 7822320301741961707564) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807456308923179341512744) (lf 765699906710355976) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3227955) (lf 1062942977795948586) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 90117) (lf 3391803) (lf 936852087995236394) (lf 90117)) (node (lf 15503532199) (lf 1008922871206674499) (lf 15503532199) (lf 15503532199)) (node (lf 59928551661581) (lf 7822338316140471222316) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789404841) (lf 1062937482117349384) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 900812293645844612) (lf 3539303) (lf 130855843250256) (lf 900812293645844612)) (node (lf 12819194023) (lf 1008885487811117072) (lf 12819194023) (lf 12819194023)) (node (lf 114912858317001) (lf 954873077803057210) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826572574823) (lf 846770197829599244) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 44531361898509) (lf 107212987383838) (lf 44531361898509) (lf 44531361898509)) (node (lf 12752044182) (lf 8264952079822667284510) (lf 12752044182) (lf 12752044182)) (node (lf 729173) (lf 9298167929425630068808) (lf 729173) (lf 729173)) (node (lf 16443662517) (lf 103366039601202) (lf 16443662517) (lf 16443662517))) (node (node (lf 19059130380) (lf 1144013272338382900) (lf 19059130380) (lf 19059130380)) (node (lf 112713432342661) (lf 918826688061063208) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 950357388916310052) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3252619) (lf 1044949473497514064) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 3260741) (lf 107764756545584) (lf 1335443)) (node (lf 31338833158153) (lf 1135039060579942512) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886822541) (lf 9298239971626505338924) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 103363220209672) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3457393) (lf 1140957195) (lf 1140957195)) (node (lf 26941055115281) (lf 9298059812248247402512) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 1144030862041055290) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203773485263) (lf 12617613324) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059465) (lf 1080953531370700830) (lf 114908697059465) (lf 114908697059465)) (node (lf 105565801316524) (lf 7822284265248361283614) (lf 105565801316524) (lf 105565801316524)) (node (lf 104576584825608356753915930) (lf 9372081008709192351820) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16376463576) (lf 13154549828) (lf 16376463576) (lf 16376463576))) (node (node (lf 105014166282383) (lf 131952334995514) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893165191) (lf 8855337967672552390696) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 14966816816) (lf 1892547) (lf 1892547)) (node (lf 3293455) (lf 765702100364902436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3359055) (lf 11945836594) (lf 11074183301)) (node (lf 1400875) (lf 6346436645261274316816) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8265006135112823734324) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 7674728314962298044424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11289920815357093109794) (lf 8855446040869469945872) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728659) (lf 8265060184905422045248) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 1044938477173276686) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 1008913530189774888) (lf 12013756563) (lf 12013756563)) (node (lf 17114341567) (lf 8265069173412979130398) (lf 17114341567) (lf 17114341567)) (node (lf 6510321749) (lf 9298240000213807661152) (lf 6510321749) (lf 6510321749)) (node (lf 1144052860663513322) (lf 11141382182) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 128106595147913) (lf 810742494819418156) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 1540191) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 1044925280483213348) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4899020807) (lf 3440987) (lf 13154877508) (lf 4899020807)) (node (lf 59926672416805) (lf 8264916043329066860560) (lf 59926672416805) (lf 59926672416805)) (node (lf 62127843434569) (lf 9298113875234985246772) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104396091597) (lf 103364831576076) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 9731956871) (lf 900827137522073616) (lf 9731956871) (lf 9731956871)) (node (lf 134702322573477) (lf 6641602572536254922782) (lf 134702322573477) (lf 134702322573477)) (node (lf 778311) (lf 9298239982621621616704) (lf 778311) (lf 778311)) (node (lf 7852679219) (lf 103365100077092) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302679) (lf 1080971124496269356) (lf 1302679) (lf 1302679)) (node (lf 12953567392) (lf 7084324435803647606824) (lf 12953567392) (lf 12953567392)) (node (lf 794719) (lf 1098994316951322636) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 134151156957232) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 1135017070347386952) (lf 99517413499013) (lf 99517413499013)) (node (lf 5302214667) (lf 1135001672419328044) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 846754804398145544) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 936839987327270950) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1106053) (lf 3211583) (lf 8707718980185845383210) (lf 1106053)) (node (lf 26940786663461) (lf 1135023665269669972) (lf 26940786663461) (lf 26940786663461)) (node (lf 100344827939109294114947084) (lf 9371864818334892130348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175145189) (lf 846766899026231304) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885787659) (lf 3309929) (lf 2885787659) (lf 2885787659)) (node (lf 16040583339) (lf 7379562399781945344016) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573321) (lf 1144024264971190330) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 93467883945996) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 26939175837705) (lf 878307491057238046) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825639465) (lf 864777994169171998) (lf 3825639465) (lf 3825639465)) (node (lf 15101272277) (lf 9372081006510169096264) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 12617678904) (lf 16980549845) (lf 16980549845))) (node (node (lf 156136825372684) (lf 105557613084730) (lf 156136825372684) (lf 156136825372684)) (node (lf 8412670172896167502018) (lf 1134999473396072488) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976446263456) (lf 950363985986175012) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3514795) (lf 1062977066146562152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3408201) (lf 130854501072944) (lf 2483101701)) (node (lf 57728186064937) (lf 6346391609265000529936) (lf 57728186064937) (lf 57728186064937)) (node (lf 8707800064226900869260) (lf 900818886352912436) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 9127198728) (lf 16846266603) (lf 16846266603))) (node (node (lf 42334217707533) (lf 3195253) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695672337) (lf 8265060158517142978576) (lf 62125695672337) (lf 62125695672337)) (node (lf 8855446076609906966728) (lf 1135039055815114810) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718439) (lf 9003074034455920082956) (lf 17114718439) (lf 17114718439))) (node (node (lf 114909770817677) (lf 1134993975838007326) (lf 114909770817677) (lf 114909770817677)) (node (lf 1135012671898681516) (lf 9371810767442782191646) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056413) (lf 9371900865823608832078) (lf 2056413) (lf 2056413)) (node (lf 1900760) (lf 15838904428) (lf 1900760) (lf 1900760))) (node (node (lf 8191210140627843072142) (lf 138551552344122) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 44535120437257) (lf 9371864816135868874792) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925283) (lf 1728560) (lf 1925283) (lf 1925283)) (node (lf 3457297) (lf 9002776810074652622884) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1006706695) (lf 3490127) (lf 129754318340146) (lf 1006706695)) (node (lf 11611234443) (lf 7527028265980833103888) (lf 11611234443) (lf 11611234443)) (node (lf 131405532684431) (lf 9298059832039456702516) (lf 131405532684431) (lf 131405532684431)) (node (lf 110016824881924623630630956) (lf 130851011411976) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 9372026932528314974224) (lf 16308920467) (lf 16308920467)) (node (lf 134705007206597) (lf 7822347334334842257472) (lf 134705007206597) (lf 134705007206597)) (node (lf 13577312605488510795824) (lf 93469226991658) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116558232961156) (lf 864785697394393132) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325151) (lf 8265096195010743402526) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 116009215262728) (lf 6241820749) (lf 6241820749)) (node (lf 1711436586065690716) (lf 882798996190953514) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 7600869300864496861228) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 13959323728) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 1044938478649671716) (lf 3408159) (lf 3408159)))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 1062977068025610344) (lf 40134926016521)) (node (lf 130303739125925) (lf 810727101656629264) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843434513) (lf 9298239976024551850036) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590573) (lf 10738565132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892722831) (lf 954870333050617872) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460757) (lf 7527046288075924013086) (lf 134702859460757) (lf 134702859460757)) (node (lf 974871) (lf 7822338331533634011208) (lf 974871) (lf 974871)) (node (lf 16846315699) (lf 11007066148) (lf 16846315699) (lf 16846315699))) (node (node (lf 153937533927446) (lf 98966985719860) (lf 153937533927446) (lf 153937533927446)) (node (lf 614467) (lf 9371720700947792756776) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 14161182768) (lf 1843423) (lf 1843423)) (node (lf 14093884496544902398014) (lf 129753110380600) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8412490009117514285188) (lf 954875282128011340) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758980235) (lf 7600923344060025405484) (lf 13758980235) (lf 13758980235)) (node (lf 16040911015) (lf 81372987654152) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 882808892198256678) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3440961) (lf 855781789896425520) (lf 1597573)) (node (lf 31339370061863) (lf 1080987068958376032) (lf 31339370061863) (lf 31339370061863)) (node (lf 130305886871749) (lf 9371873825534146887724) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 90169080578056) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10403029131) (lf 3244397) (lf 10403029131) (lf 10403029131)) (node (lf 16040386703) (lf 8265006115321614434320) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573265) (lf 1144026463994478650) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 855760899175481356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389073414974177288) (lf 954849988058570782) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11585104751532957909018) (lf 954849988058759198) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843417) (lf 9371873843126332932172) (lf 1843417) (lf 1843417)) (node (lf 16443416757) (lf 104466222317630) (lf 16443416757) (lf 16443416757))) (node (node (lf 10551960965571011592206) (lf 113262784528442) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8412670172895966150788) (lf 7600923341861002149928) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 14966620196) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 15973220462) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3539273) (lf 936856480001851440) (lf 4630814725)) (node (lf 128104447402149) (lf 7379409277394614468624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 1008905279020417076) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 9127264264) (lf 16040943819) (lf 16040943819))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 62126769446929) (lf 7822347307946563190800) (lf 62126769446929) (lf 62126769446929)) (node (lf 8855446076609906933904) (lf 7600959383852160712768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1974385) (lf 87970460073998) (lf 1974385) (lf 1974385))) (node (node (lf 936836693155233932) (lf 1144021518340046878) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 69823350956063) (lf 9298059819944828796958) (lf 69823350956063) (lf 69823350956063)) (node (lf 1728715) (lf 9372026966613175435342) (lf 1728715) (lf 1728715)) (node (lf 8389615675) (lf 90170691289124) (lf 8389615675) (lf 8389615675))) (node (node (lf 123708011454623) (lf 139651063988282) (lf 123708011454623) (lf 123708011454623)) (node (lf 99135164195684672269221896) (lf 9298113868637915480104) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 8929278100447367282850) (lf 1826872) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408153) (lf 103365099257892) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 1062953972912341048) (lf 10134560903)) (node (lf 1417261) (lf 9297915697060171284496) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 9298077846437966217268) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 81373256089612) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9961376916589078724614) (lf 107212987195422) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 64325255864371) (lf 756691602709479454) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 9371873836529263165504) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107217) (lf 12617777300) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 116560313360516) (lf 900827139401121836) (lf 116560313360516) (lf 116560313360516)) (node (lf 1441187619047669808) (lf 8855446048566051340318) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761933) (lf 122604673761288) (lf 761933) (lf 761933)) (node (lf 139105067180221) (lf 11409817642) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 7969930299079227113608) (lf 9371756731943835041836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 6051162634893771505672) (lf 15906676901) (lf 15906676901)) (node (lf 3522847) (lf 104464611000356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110510650499207) (lf 3490145) (lf 16376103028) (lf 110510650499207)) (node (lf 103915460010125) (lf 8855247882485865283600) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192781) (lf 918839882200645690) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167084) (lf 738667308461096972) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671480967) (lf 1135014318145765392) (lf 10671480967) (lf 10671480967)) (node (lf 1098977826827436180) (lf 9297933719155262193694) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777863) (lf 7822347338732888768584) (lf 1777863) (lf 1777863)) (node (lf 68727329300565) (lf 97866467393584) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 253979) (lf 878307492533633076) (lf 253979) (lf 253979)) (node (lf 1613893) (lf 7527082322370501181480) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 12617777235) (lf 1843297) (lf 1843297)) (node (lf 140204578824383) (lf 127555966599272) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1324080283297005574) (lf 1144026468625399884) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 44535388921925) (lf 9298023798844391161900) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129454227529) (lf 1071938084302340104) (lf 62129454227529) (lf 62129454227529)) (node (lf 3211569) (lf 93462246850602) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 104457765847088) (lf 1597575)) (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 9371900847131911159852) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638012073) (lf 765686706665242632) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476885643) (lf 3342703) (lf 11476885643) (lf 11476885643)) (node (lf 130853293572238) (lf 7527172381168909221904) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724066449) (lf 1144027563506122810) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194343) (lf 882808890453426188) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 1008893184392323102) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115557138605) (lf 1144001175226892318) (lf 106115557138605) (lf 106115557138605)) (node (lf 761883) (lf 9371900864724097204300) (lf 761883) (lf 761883)) (node (lf 9298262528114529304756) (lf 134153036267636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 86441664369572064459407374) (lf 116561319460922) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 9298023796645367906344) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 14161362986) (lf 1990885) (lf 1990885)) (node (lf 3195149) (lf 8560036937906308562980) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221568645) (lf 3391821) (lf 1099008059235991600) (lf 13221568645)) (node (lf 127554691580068) (lf 8264852992934283558928) (lf 127554691580068) (lf 127554691580068)) (node (lf 61028197556239) (lf 7379562419573154644020) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 1044938476770623496) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333661712) (lf 8265096187314162008080) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 679955) (lf 9298059838636526469184) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 846770197963816974) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 864783498371137576) (lf 10134659219) (lf 10134659219)) (node (lf 1581247) (lf 8855355976573503766558) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 9371954912317672259668) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 1062939682751217700) (lf 16980599027) (lf 16980599027))) (node (node (lf 123158188531870) (lf 918839882200670272) (lf 123158188531870) (lf 123158188531870)) (node (lf 114912455614661) (lf 9371954888128416448552) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 129757338894444) (lf 7852630117) (lf 7852630117)) (node (lf 3522841) (lf 11006246948) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355835527) (lf 3539285) (lf 16375513144) (lf 13355835527)) (node (lf 24741897609229) (lf 7084324422609508073488) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 9298086853637220974644) (lf 53331750412365) (lf 53331750412365)) (node (lf 130307900154029) (lf 9933258764) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 79169333968912) (lf 87420906365067) (lf 87420906365067)) (node (lf 103915996995749) (lf 8264898036627138740254) (lf 103915996995749) (lf 103915996995749)) (node (lf 974937) (lf 9371900858127027437632) (lf 974937) (lf 974937)) (node (lf 1085498367919587536) (lf 765702106538917924) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 188423) (lf 1008900885470511148) (lf 188423) (lf 188423)) (node (lf 175926222979120) (lf 9372026940224896368670) (lf 175926222979120) (lf 175926222979120)) (node (lf 16980386013) (lf 122606285062156) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054703836) (lf 107762877497392) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88255274414891845003001860) (lf 927851487487967304) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8560262142083443753096) (lf 927836086473277484) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 7010393326728413020168) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 129753378816036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 110512261177481) (lf 3195235) (lf 8781587035567761784900) (lf 110512261177481)) (node (lf 1062952877763674276) (lf 900799095143612432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750363153) (lf 1080969471201902650) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007367613317292) (lf 9002749775282748817420) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7600770206283894702214) (lf 878296495940796446) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12819161239) (lf 7379508364282998194206) (lf 12819161239) (lf 12819161239)) (node (lf 999917878626533526) (lf 8265096218100487585864) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 13724904574675183108148) (lf 129752305074224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3959676955) (lf 1008905279020490804) (lf 3959676955) (lf 3959676955)) (node (lf 97926681115941660810297348) (lf 8855247895680004816936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 122609506451536) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140203706269886) (lf 1540256) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1384615) (lf 1135020368882270286) (lf 1384615) (lf 1384615)) (node (lf 59928551710733) (lf 8265042159511796252716) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282128667113555558440) (lf 87970057420808) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3277107) (lf 1098971775351783466) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 1044938479052324906) (lf 90119)) (node (lf 1368199) (lf 1008922877850550356) (lf 1368199) (lf 1368199)) (node (lf 100344827939109294114947140) (lf 8265060173910305767468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257865) (lf 10738532360) (lf 15638257865) (lf 15638257865))) (node (node (lf 900812294115631238) (lf 3178857) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11476983951) (lf 1080943082922786832) (lf 11476983951) (lf 11476983951)) (node (lf 123709085573325) (lf 1008916274136809530) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 7010528436916257636364) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 26939175854089) (lf 864777994168983582) (lf 26939175854089) (lf 26939175854089)) (node (lf 104465551376534) (lf 8855247890182446678046) (lf 104465551376534) (lf 104465551376534)) (node (lf 6510288969) (lf 9371954905720602493000) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 855781795667886130) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 156136825372684) (lf 1144021519816441908) (lf 156136825372684) (lf 156136825372684)) (node (lf 125908377215173) (lf 954855485616898088) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 122606552809508) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3285391) (lf 1062963872007028816) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597587) (lf 3293509) (lf 114361826410544) (lf 1597587)) (node (lf 57728185999397) (lf 1144046259834699888) (lf 57728185999397) (lf 57728185999397)) (node (lf 130306960629901) (lf 9372026947921477763116) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 855758700152225800) (lf 7449960491) (lf 7449960491))) (node (node (lf 1140957189) (lf 3482023) (lf 1140957189) (lf 1140957189)) (node (lf 62125695672361) (lf 9371846788543219826704) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085524113) (lf 1080987063388209210) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718443) (lf 8707718963693170966540) (lf 17114718443) (lf 17114718443))) (node (node (lf 114909770817679) (lf 1080971123556745246) (lf 114909770817679) (lf 114909770817679)) (node (lf 138551351550132) (lf 8265006123018195828766) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827037) (lf 8265096221399022469198) (lf 1827037) (lf 1827037)) (node (lf 1999080) (lf 1062963871201722448) (lf 1999080) (lf 1999080))) (node (node (lf 8191075032088930599054) (lf 131948912074810) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 9371846801737359360040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892515) (lf 116011227922480) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 846770199440212004) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221666949) (lf 3408207) (lf 12617924658) (lf 13221666949)) (node (lf 10994736881380184383522) (lf 6641584550441164013584) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644899552838074382) (lf 8855301945472603127860) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 107761266884616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11289920812058490978322) (lf 9298167898639304491024) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1744981) (lf 8855355995265201438784) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 1062952875682791438) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 94561892663331) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200686117023) (lf 8855364983772758523934) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321741) (lf 9372026976508780085344) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 93469226172458) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 1008911876090232867) (lf 319523) (lf 319523)) (node (lf 128107132035269) (lf 7084360466799689891884) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 1827004) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 11006312484) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899020805) (lf 3490139) (lf 1044949475376562256) (lf 4899020805)) (node (lf 59926672416781) (lf 8855211853688846254096) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535523123217) (lf 9371900851529957670964) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091565) (lf 936836692819181580) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 113809185431687) (lf 113809185431687)) (node (lf 134702322573461) (lf 774706001218994206) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 9372026958916594040896) (lf 778263) (lf 778263)) (node (lf 8255365235) (lf 855774099086491684) (lf 8255365235) (lf 8255365235))) (node (node (lf 1237127) (lf 1135001675037114412) (lf 1237127) (lf 1237127)) (node (lf 12953551008) (lf 7822194198753371848744) (lf 12953551008) (lf 12953551008)) (node (lf 778319) (lf 9395920908) (lf 778319) (lf 778319)) (node (lf 1139544861982818492) (lf 1310768) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291179273090748661770) (lf 1144008871808286764) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257863) (lf 78074452492296) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 11140464678) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 9003074050948594499626) (lf 1138821)) (node (lf 31338833174565) (lf 1135023662652096579) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939107644646129676) (lf 8265069181109560524844) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789388457) (lf 7010501413119470108680) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2885804043) (lf 3342697) (lf 2885804043) (lf 2885804043)) (node (lf 16040419471) (lf 7527136352371890192400) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595529) (lf 954875276826345530) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573222) (lf 801717702841729036) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44531361882121) (lf 900827138461597726) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362543145) (lf 900806791725006878) (lf 4362543145) (lf 4362543145)) (node (lf 14564368585) (lf 7822347340931912024140) (lf 14564368585) (lf 14564368585)) (node (lf 16980549813) (lf 129752305074232) (lf 16980549813) (lf 16980549813))) (node (node (lf 19059671052) (lf 107215269134394) (lf 19059671052) (lf 19059671052)) (node (lf 7822338331541218279556) (lf 1144006672785031208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1004407181514620964) (lf 843877) (lf 843877)) (node (lf 3547567) (lf 15570567272) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630585349) (lf 3424585) (lf 1540144) (lf 4630585349)) (node (lf 57727649128457) (lf 6641539514444890226704) (lf 57727649128457) (lf 57727649128457)) (node (lf 8707854109071898132620) (lf 918833285130829876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 846774595607740424) (lf 15906726091) (lf 15906726091))) (node (node (lf 5167751181) (lf 3277173) (lf 5167751181) (lf 5167751181)) (node (lf 35737416572945) (lf 8855355968876922372112) (lf 35737416572945) (lf 35737416572945)) (node (lf 8265082710607389065360) (lf 1144046255204073530) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040911055) (lf 129751768203276) (lf 16040911055) (lf 16040911055))) (node (node (lf 114909770817673) (lf 1135014319085289502) (lf 114909770817673) (lf 114909770817673)) (node (lf 1564735) (lf 7600959365160463040542) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 9298167932724164952142) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 15973122158) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 139646432919587) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 57729259970569) (lf 8855364989270316662824) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1826864) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 93469494558756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3539279) (lf 134152364916786) (lf 2617319431)) (node (lf 15772000427) (lf 7822176171160722800656) (lf 15772000427) (lf 15772000427)) (node (lf 8781650092566125297862) (lf 9371846808334429126708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 720654015100207116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 1089970077883973778) (lf 9372080975723843518480) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 134704470204565) (lf 8265069192104676802624) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488242360368) (lf 10738630704) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 116560313360530) (lf 864785690951942188) (lf 116560313360530) (lf 116560313360530)) (node (lf 17114325151) (lf 8855392005370522796062) (lf 17114325151) (lf 17114325151)) (node (lf 8389369941) (lf 1004392885984198664) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 1044928582776586282) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1368227) (lf 1080969474624847936) (lf 1368227) (lf 1368227)) (node (lf 128107668971721) (lf 7822230229749414133804) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 16376389748) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 1062952877159186468) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4899282953) (lf 3408225) (lf 15570796648) (lf 4899282953)) (node (lf 103915460059277) (lf 7084360451406527102992) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750395977) (lf 9372026952319524274228) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 6272631652368769122316) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671480971) (lf 1008913528579162128) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 7822194193255813709854) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 8265060189303468556360) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1126034063570387122) (lf 93468420866090) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1261056277933637640) (lf 98960543268916) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1614019) (lf 810740295796162600) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 14161510548) (lf 1827023) (lf 1827023)) (node (lf 14093884496544365527102) (lf 1310776) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8412526037914533249156) (lf 954875276826345539) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15772278987) (lf 7822284272944942678060) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 103364026236936) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 12617826342) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 1062947375842476080) (lf 1138823)) (node (lf 26940786663433) (lf 1135030259721961507) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713566560397) (lf 8265096202707324796972) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145161) (lf 747672308155727880) (lf 16175145161) (lf 16175145161))) (node (node (lf 11476770955) (lf 3342701) (lf 11476770955) (lf 11476770955)) (node (lf 16040583311) (lf 8855301925681393827856) (lf 16040583311) (lf 16040583311)) (node (lf 132505178595473) (lf 954876376337989690) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 1062926485121531916) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750796) (lf 954852741804097566) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11585104751532957843482) (lf 1008893184392511518) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777865) (lf 8265096220299510841420) (lf 1777865) (lf 1777865)) (node (lf 139104664461525) (lf 107764757200964) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10551960982613777399830) (lf 116553870164003) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1630279) (lf 7822284270745919422504) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 122606955462698) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 16375873652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 13153894448) (lf 9463472261)) (node (lf 128104447402121) (lf 7526983229984559317008) (lf 128104447402121) (lf 128104447402121)) (node (lf 61028331806795) (lf 1080962874132086836) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040943787) (lf 855787292420718600) (lf 16040943787) (lf 16040943787))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 11215908654132547092496) (lf 8855364976076177129488) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8855446076609772716176) (lf 7822320312737077985344) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946281) (lf 103364831592462) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 936836693155233928) (lf 774711505823563816) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 69823216705567) (lf 9371846796239801221150) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 9372081009808703979598) (lf 2056403) (lf 2056403)) (node (lf 8523833459) (lf 103365100175396) (lf 8523833459) (lf 8523833459))) (node (node (lf 123708011454609) (lf 900827140743299136) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527523827993837576) (lf 9371900844932887904296) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315726437) (lf 114361826435152) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 855774093315014692) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 13959299128) (lf 11208302727)) (node (lf 26941055131685) (lf 9371702673355143708688) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092016033906830) (lf 9371864822732938641460) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 81373256155148) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9961593089371192508422) (lf 13086703651) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64324987412517) (lf 7084306415907579953182) (lf 64324987412517) (lf 64324987412517)) (node (lf 9002984002601856041108) (lf 8265096213702441074752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507192074449) (lf 114359947919440) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 954857689941966892) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 9298167906335885885470) (lf 175926223028280) (lf 175926223028280)) (node (lf 1024093) (lf 116011094310920) (lf 1024093) (lf 1024093)) (node (lf 139104664527037) (lf 97867272699952) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 55528894341157) (lf 1144019869408149568) (lf 55528894341157) (lf 55528894341157)) (node (lf 8560226109437932765320) (lf 864785690750566444) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 630578717843881992) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 8560226089090658467876) (lf 3178789) (lf 3178789)))) (node (node (node (lf 92918464454789) (lf 3514795) (lf 107764890763326) (lf 92918464454789)) (node (lf 130304812884133) (lf 9297969740255699828752) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395921) (lf 927847081589604410) (lf 53331750395921) (lf 53331750395921)) (node (lf 8855504637150434525356) (lf 846766899294666764) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955783) (lf 1144021517400522768) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675319459988) (lf 9371720695450234617886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777815) (lf 8855365006862502707272) (lf 1777815) (lf 1777815)) (node (lf 68727329300533) (lf 9932570672) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221203) (lf 927848737702264884) (lf 221203) (lf 221203)) (node (lf 46734412161093) (lf 7600869298665473605672) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 14161510560) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204511707358) (lf 129754989854828) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 1324114368224616482) (lf 954876383787122766) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 59928820162635) (lf 9371810775139363586092) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 9933225992) (lf 62129453998121) (lf 62129453998121)) (node (lf 3244337) (lf 103365501911082) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 114354578456624) (lf 1204363)) (node (lf 31339370061861) (lf 1144037461594194016) (lf 31339370061861) (lf 31339370061861)) (node (lf 130306155323533) (lf 8855446056262632734764) (lf 130306155323533) (lf 130306155323533)) (node (lf 8855486620552901755048) (lf 765686707202113544) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624500363) (lf 3375473) (lf 13624500363) (lf 13624500363)) (node (lf 130854635782286) (lf 7600959357463881646096) (lf 130854635782286) (lf 130854635782286)) (node (lf 132506252353741) (lf 1008922871206674490) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735759) (lf 936852085981970444) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 1008895937332641822) (lf 88520417992845) (lf 88520417992845)) (node (lf 139101174472885) (lf 7379562407478526738462) (lf 139101174472885) (lf 139101174472885)) (node (lf 1007691) (lf 9298167931624653324364) (lf 1007691) (lf 1007691)) (node (lf 8523800691) (lf 1540244) (lf 8523800691) (lf 8523800691))) (node (node (lf 88521357615255) (lf 123156241842234) (lf 88521357615255) (lf 88521357615255)) (node (lf 15503794375) (lf 9371810772940340330536) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 14966669354) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 91270471270436) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3440973) (lf 15838576688) (lf 10000375941)) (node (lf 1044928033423917192) (lf 8855148803294062952464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465414) (lf 7527136372163099492404) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930667) (lf 1062952875280138248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333628944) (lf 8855391997673941401616) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1745107) (lf 9371846814931498893376) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 103363622862862) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 878307491728326696) (lf 10403094675) (lf 10403094675)) (node (lf 12953575583) (lf 9298077834343338311710) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 9298239993616737894484) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 11007164452) (lf 16980599019) (lf 16980599019))) (node (node (lf 1008911880453079184) (lf 918841539252813888) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595147973) (lf 9298239969427482083368) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 130856045215854) (lf 7315693637) (lf 7315693637)) (node (lf 3375389) (lf 8707664933691781955620) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 12752224318) (lf 7305658333200028598407)) (node (lf 59926403964965) (lf 7379472327789397770256) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 9371873829932193398836) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 738678309214519308) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9731956875) (lf 107212047859728) (lf 9731956875) (lf 9731956875)) (node (lf 103915996995733) (lf 8855193846986918133790) (lf 103915996995733) (lf 103915996995733)) (node (lf 729111) (lf 8855446067257749012544) (lf 729111) (lf 729111)) (node (lf 132507124990160) (lf 90169885982756) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546515) (lf 1008900880973979692) (lf 10671546515) (lf 10671546515)) (node (lf 106115691421857) (lf 9372080983420424912926) (lf 106115691421857) (lf 106115691421857)) (node (lf 14832804045) (lf 116007872430092) (lf 14832804045) (lf 14832804045)) (node (lf 1139548161054703804) (lf 114359947362352) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 99517413531813) (lf 954873085252239432) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 954857684640153644) (lf 1663051) (lf 1663051)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 134151425392676) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756683911430455428) (lf 3228003) (lf 114362363281476) (lf 756683911430455428)) (node (lf 1062944631225090188) (lf 918813493921529872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843385361) (lf 1135012667535654970) (lf 62127843385361) (lf 62127843385361)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 1187857) (lf 86865311195166) (lf 1187857) (lf 1187857)) (node (lf 12752142502) (lf 7527082316872943042590) (lf 12752142502) (lf 12752142502)) (node (lf 1777753) (lf 8855392028460266979400) (lf 1777753) (lf 1777753)) (node (lf 112434676543674628493180980) (lf 134150351650864) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10671579283) (lf 1008913530995081268) (lf 10671579283) (lf 10671579283)) (node (lf 97926681115943859833552900) (lf 9297969753449839362088) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 129757338665068) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3187075) (lf 12751994942) (lf 3187075) (lf 3187075))) (node (node (lf 11342766215) (lf 1144027568137027662) (lf 11342766215) (lf 11342766215)) (node (lf 59928820162629) (lf 8855337969871575646252) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960348811304) (lf 87970057486344) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522869) (lf 11408900138) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3522875) (lf 1062952877561839658) (lf 155655)) (node (lf 1892519) (lf 1080980471888609364) (lf 1892519) (lf 1892519)) (node (lf 100344237589254090412032012) (lf 8855355984270085161004) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 900812294115631236) (lf 3211625) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 16040419495) (lf 1134986279256539152) (lf 16040419495) (lf 16040419495)) (node (lf 132505178595533) (lf 1080973869248479290) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 8707628891700623392780) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44531361898505) (lf 864780749256523806) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 9297969747952281223198) (lf 35737953542185) (lf 35737953542185)) (node (lf 794713) (lf 9298239987019668127816) (lf 794713) (lf 794713)) (node (lf 139104664576181) (lf 1098976175546335282) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 19059671066) (lf 105557411708963) (lf 19059671066) (lf 19059671066)) (node (lf 125908377247941) (lf 1008898681950650408) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714764448) (lf 116011094540324) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293443) (lf 1071971071261786192) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 127555966140464) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 1144052856904466556) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707854109071898132676) (lf 9372080991117006307372) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 1044909887320358920) (lf 7181262891) (lf 7181262891))) (node (node (lf 3020038157) (lf 3506545) (lf 3020038157) (lf 3020038157)) (node (lf 35737416605713) (lf 7600977371862391160848) (lf 35737416605713) (lf 35737416605713)) (node (lf 132505178546321) (lf 1135030259721961530) (lf 132505178546321) (lf 132505178546321)) (node (lf 16040943823) (lf 8707800028486463782924) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 1134993975837745182) (lf 88520417976457) (lf 88520417976457)) (node (lf 138551351550124) (lf 8855301933377975222302) (lf 138551351550124) (lf 138551351550124)) (node (lf 1810643) (lf 8855392031758801862734) (lf 1810643) (lf 1810643)) (node (lf 1999064) (lf 1071971070456479824) (lf 1999064) (lf 1999064))) (node (node (lf 8191210140627843104918) (lf 131954482479162) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 7822338313941447966760) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 122608297689136) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 7010528450110397169700) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13221798021) (lf 3440975) (lf 8707718984583891894322) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 756683906128085008) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 131405666967695) (lf 9298023803242437673012) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722466349) (lf 114358336749576) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 9371954874934276915216) (lf 12148170899) (lf 12148170899)) (node (lf 12544200349672429731908) (lf 9298077853035035983936) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13577312605488510992464) (lf 12617629710) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 117110136283269) (lf 107213926907948) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564831) (lf 9298086841542593069086) (lf 1564831) (lf 1564831)) (node (lf 8389402717) (lf 9372081019704308629600) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050675347548) (lf 93469226237994) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 7379508371979579588652) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 1062972120357503038) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 882808892064038948) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2751602697) (lf 3539291) (lf 1062963873886077008) (lf 2751602697)) (node (lf 59926403915789) (lf 9297933711458680799248) (lf 59926403915789) (lf 59926403915789)) (node (lf 62128917192783) (lf 9298167918430513791028) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057627309) (lf 1044923083876270092) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10671497359) (lf 927848735286345744) (lf 10671497359) (lf 10671497359)) (node (lf 103915996881045) (lf 7084324430306089467934) (lf 103915996881045) (lf 103915996881045)) (node (lf 974919) (lf 9372081002112122585152) (lf 974919) (lf 974919)) (node (lf 16846332147) (lf 1062939681945911332) (lf 16846332147) (lf 16846332147))) (node (node (lf 153935386165256) (lf 1135014320024813612) (lf 153935386165256) (lf 153935386165256)) (node (lf 1597507) (lf 8264916056523206393896) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 9396019212) (lf 1040479) (lf 1040479)) (node (lf 2089087) (lf 103366039699506) (lf 2089087) (lf 2089087))) (node (node (lf 6641602578041397330052) (lf 927853686511222860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893214411) (lf 7379562415175108132908) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 87970863448072) (lf 15638257831) (lf 15638257831)) (node (lf 3162411) (lf 1044926379994841126) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3375425) (lf 129753781469226) (lf 1204357)) (node (lf 22542605918217) (lf 1135023667417153620) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114897932) (lf 8855364991469339918380) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 8560027915313891016712) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033517067) (lf 3178861) (lf 5033517067) (lf 5033517067)) (node (lf 12819161231) (lf 7600923328666862616592) (lf 12819161231) (lf 12819161231)) (node (lf 114912858284177) (lf 1008918473160097850) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503521126143666995278) (lf 76969572433932) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 44533509398541) (lf 918841536971112478) (lf 44533509398541) (lf 44533509398541)) (node (lf 1405158271937314856) (lf 918821190502924318) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1777877) (lf 8855365009061525962828) (lf 1777877) (lf 1777877)) (node (lf 16443547861) (lf 134150351650872) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 109964249595962) (lf 1302559) (lf 1302559)) (node (lf 8412634141899923931268) (lf 7379562412976084877352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1098994318561935396) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 1071986464424575084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3457353) (lf 1062953972912341040) (lf 2483134469)) (node (lf 57728185999369) (lf 711647909854298128) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854107422429315212) (lf 927840484519788596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 936823494652919816) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 3252619) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 9298077826646756917264) (lf 62126769446953) (lf 62126769446953)) (node (lf 8855378520966094717072) (lf 1144052852273938490) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114718415) (lf 130851279847436) (lf 17114718415) (lf 17114718415))) (node (node (lf 720655664502898824) (lf 1144001175226703902) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738356244511) (lf 8265042151815214858270) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 9371954909019137376334) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 16375775348) (lf 8523849851) (lf 8523849851))) (node (node (lf 106113677910161) (lf 139648916504634) (lf 106113677910161) (lf 106113677910161)) (node (lf 57729796874249) (lf 8265096200508301541416) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990819) (lf 116012436029496) (lf 1990819) (lf 1990819)) (node (lf 3391763) (lf 801730896981262372) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 114361826410552) (lf 2617368583)) (node (lf 129204227498123) (lf 8264898028930557345808) (lf 129204227498123) (lf 129204227498123)) (node (lf 8191291231262545068174) (lf 7822338320538517733428) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623227781164) (lf 846754804666581004) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 43432789794827) (lf 3506559) (lf 43432789794827) (lf 43432789794827)) (node (lf 1482805) (lf 6346436652957855711262) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406084) (lf 8855365002464456196160) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13577312604388730732592) (lf 97867273502770) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 954862087049461892) (lf 878307491996762156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581121) (lf 9298113863140357341214) (lf 1581121) (lf 1581121)) (node (lf 761941) (lf 122604673695752) (lf 761941) (lf 761941)) (node (lf 139105067245805) (lf 1062942981286101034) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1400995) (lf 1080971125838446656) (lf 1400995) (lf 1400995)) (node (lf 128107132035209) (lf 8264952087519248678956) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 666609719791681544) (lf 16443613413) (lf 16443613413)) (node (lf 3473695) (lf 12617809956) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605864921497911300) (lf 3440993) (lf 15839232108) (lf 79791760605864921497911300)) (node (lf 130304812884139) (lf 7822230214356251344912) (lf 130304812884139) (lf 130304812884139)) (node (lf 62127843418185) (lf 9372080995515052818484) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 738667307924226060) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955787) (lf 1080971122617221136) (lf 113810124955787) (lf 113810124955787)) (node (lf 846776247694688404) (lf 8264916051025648255006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777875) (lf 8855355999663247949896) (lf 1777875) (lf 1777875)) (node (lf 2007157) (lf 103365502730282) (lf 2007157) (lf 2007157))) (node (node (lf 153937533927432) (lf 107214463778868) (lf 153937533927432) (lf 153937533927432)) (node (lf 1630403) (lf 7084360464600666636328) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 1728660) (lf 2089183) (lf 2089183)) (node (lf 14093884494345342271550) (lf 104466222415934) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 8412526040113556504708) (lf 954875284275494988) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893197963) (lf 8265006130714777223212) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 882786899952435208) (lf 1908841) (lf 1908841)) (node (lf 3326251) (lf 8560226090190170095654) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 1098976173398310960) (lf 1204359)) (node (lf 57727649128487) (lf 1135030262339436640) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886871693) (lf 8855392013067104190508) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145129) (lf 8560036922513145774088) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624254603) (lf 3162479) (lf 13624254603) (lf 13624254603)) (node (lf 104465014505614) (lf 9298023783451228373008) (lf 104465014505614) (lf 104465014505614)) (node (lf 123709085556937) (lf 1080977167783411770) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 1098955282677366796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605750792) (lf 954849988058832926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104749883086422042) (lf 1080950779504181278) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761931) (lf 8855392030659290234956) (lf 761931) (lf 761931)) (node (lf 139104664461493) (lf 114361826967632) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10551960982613777399822) (lf 116559171977274) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5302198343) (lf 8265006128515753967656) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 122608164356138) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 747687701318516772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 1044949469739221040) (lf 10000343173)) (node (lf 128104447385737) (lf 7600770206279531741200) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028331806735) (lf 1135006070465839156) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 882808890184990728) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333661736) (lf 9298086833846011674640) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 696403) (lf 8265042170506912530496) (lf 696403) (lf 696403)) (node (lf 62129856946257) (lf 936836692953399310) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 936836693155217544) (lf 878296496611885096) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1432179870104240158) (lf 7822338308443889827870) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1728667) (lf 8855446078252865290324) (lf 1728667) (lf 1728667)) (node (lf 8523833403) (lf 936838893184614436) (lf 8523833403) (lf 8523833403))) (node (node (lf 105563922088080) (lf 918839882200645667) (lf 105563922088080) (lf 105563922088080)) (node (lf 99135754527527676485877768) (lf 8855446054063609479208) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 116012436914256) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 936838887815643172) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 1099008059235991608) (lf 13355786375)) (node (lf 26941055131661) (lf 6641602564839673528336) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7822347327737772490804) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 936830095749414924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961593097067841052682) (lf 878288798419763216) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 64325255864357) (lf 7527028273677414498334) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002017000365523092) (lf 8855392024062220468288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507057856721) (lf 129753110708332) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 188435) (lf 954870334929666092) (lf 188435) (lf 188435)) (node (lf 175926223028272) (lf 9371954882630858309662) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 950363984107126792) (lf 15101305045) (lf 15101305045)) (node (lf 139104664395965) (lf 10737877040) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262138234951729288) (lf 900814488306401324) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 630578718380752904) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 114360215797796) (lf 3195173) (lf 3195173)))) (node (node (node (lf 110510650499205) (lf 3539297) (lf 129755123646526) (lf 110510650499205)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843418129) (lf 954868679756480570) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368015970476) (lf 7010501415318493364236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892706439) (lf 878294296917508126) (lf 13892706439) (lf 13892706439)) (node (lf 12819259559) (lf 810734798238023710) (lf 12819259559) (lf 12819259559)) (node (lf 1827015) (lf 9298086864632337252424) (lf 1827015) (lf 1827015)) (node (lf 68727329169461) (lf 12617678896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 221195) (lf 954870335466537012) (lf 221195) (lf 221195)) (node (lf 46734143692805) (lf 7822230227550390878248) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 12617777247) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204511576254) (lf 130854501482606) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 10847144904496058220550) (lf 1008919579315667022) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 59928551710789) (lf 7527172396562072010796) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282160193960349040680) (lf 738678308946083848) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309873) (lf 855777391849898026) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335435) (lf 3195205) (lf 134148203675696) (lf 1335435)) (node (lf 26940786647049) (lf 1144037463741677664) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306960629957) (lf 9298167914032467279916) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 846770197561163784) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3408241) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130854635749518) (lf 7822320286348798918672) (lf 130854635749518) (lf 130854635749518)) (node (lf 123709085556881) (lf 1080980466318344250) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734831) (lf 1044938477039058956) (lf 17114734831) (lf 17114734831))) (node (node (lf 114908697059469) (lf 1008893184392585246) (lf 114908697059469) (lf 114908697059469)) (node (lf 139101174472877) (lf 7527136360068471586846) (lf 139101174472877) (lf 139101174472877)) (node (lf 614427) (lf 9371954907919625748556) (lf 614427) (lf 614427)) (node (lf 8523800679) (lf 1062953975597072446) (lf 8523800679) (lf 8523800679))) (node (node (lf 88521357615247) (lf 123158389325882) (lf 88521357615247) (lf 88521357615247)) (node (lf 13490512007) (lf 7822320299542938452008) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 14965735472) (lf 1925351) (lf 1925351)) (node (lf 3162383) (lf 765702099828031524) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3457357) (lf 16375513136) (lf 11074117765)) (node (lf 127554691580040) (lf 9297870661063897497616) (lf 127554691580040) (lf 127554691580040)) (node (lf 100948774286038799349235726) (lf 7600923348458071916596) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129722712141) (lf 12617580552) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91882494649641645356941328) (lf 9298113855443775946768) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1728707) (lf 7600977398250670227520) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 882808890587643918) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 900827139132686376) (lf 12013707411) (lf 12013707411)) (node (lf 17114341567) (lf 9371864810638310735902) (lf 17114341567) (lf 17114341567)) (node (lf 9224371956932425629850) (lf 9372026969911710318676) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 765703206855852070) (lf 17114816755) (lf 17114816755))) (node (node (lf 1008911880453079184) (lf 927847087293972544) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128107132035271) (lf 9372026945722454507560) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 1540179) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 97867541135396) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3359067) (lf 936856487249707076) (lf 1122313)) (node (lf 59926403964941) (lf 7527046280379342618640) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 8265096207105371308084) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057823949) (lf 765699906978791436) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113809185431691) (lf 864780748316999696) (lf 113809185431691) (lf 113809185431691)) (node (lf 134702859460787) (lf 9297915704756752678942) (lf 134702859460787) (lf 134702859460787)) (node (lf 680007) (lf 9298167925027583557696) (lf 680007) (lf 680007)) (node (lf 132507124957392) (lf 801730903557947428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1237139) (lf 1008913530458210348) (lf 1237139) (lf 1237139)) (node (lf 106115624304800) (lf 6641602578033813061672) (lf 106115624304800) (lf 106115624304800)) (node (lf 16980353237) (lf 122604942196748) (lf 16980353237) (lf 16980353237)) (node (lf 1139548161054572732) (lf 127554087092272) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 95119098552453) (lf 1008916280780783688) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302231115) (lf 1008900880973905964) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 76974940848136) (lf 7449927719) (lf 7449927719)) (node (lf 3211559) (lf 103365233475622) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900799099506311300) (lf 3260771) (lf 130855037943876) (lf 900799099506311300)) (node (lf 1062952877763674252) (lf 927820693310488592) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192721) (lf 1144019866924613690) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826572574827) (lf 765688905688498188) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 9346855575561) (lf 89620801339422) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752142486) (lf 7600869293167915466782) (lf 12752142486) (lf 12752142486)) (node (lf 6510288981) (lf 9298113886230101524552) (lf 6510288981) (lf 6510288981)) (node (lf 16980549875) (lf 1212464) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671579275) (lf 1135006073083625524) (lf 10671579275) (lf 10671579275)) (node (lf 117111747322053) (lf 9371756729744811786280) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 1826976) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195139) (lf 1062957274937262148) (lf 3195139) (lf 3195139))) (node (node (lf 15503532199) (lf 1008922871206674467) (lf 15503532199) (lf 15503532199)) (node (lf 44535388872717) (lf 9298059827641410191404) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960214593576) (lf 103364831543304) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3227961) (lf 8707664936990316838954) (lf 3227961) (lf 3227961)))))))
set_option maxRecDepth 524288 in
private def p36516 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x156c3af51238c16448a8bec7c9119245964078356a1c7178c2e390e2a2c30d2482e5159a08a3f3c1689050a26317bc395512b8e021c3c5b1c6a50d5616ca5afc3490eed21568b0913116ca21545b1871316be0c24828512980d20eca5b5c4b709912da638187110b652b3e34f8774926b15bc37f87090e72463242ad12b16d6463c2b786ef10aa2b3c0d9834516ce1ddc2b1872d0e7245945b4485596c205ec894885516ca1c4c385893516d121565b0917d02f615a48c786ef10aa2d9c27f8936a25345f437784fd0a1e2d9449bc4b7225124d68958b6b0e8a15bc49a8937067e1ddc29586e722b2465639585c90e35464e7b483511eb146463998748a31f45847bd518d8eea462e34886970b65462643588c90f92461e0ac8194a2ff159c8bf5185919221aa89cc5672271460e2b8833d2303058c0d3517f8af221ac46491398f92231c89c513f8ace44fa895d12b22fb153c2aa8b650e162da2895cb6102f21bbc8be8b690e162d9425b912aa2fb2d840bc86ef229945ee8bd88c2a277155489d515d8ad645728bdc8750f8a061a8bcd13d099145de1aa917590e621d440b51738a2a45c630a872aa2df21ac8b6c8c9118d290e30a86e090ab05cc2a784b7036a290c28181590992214c42a88bd11661f2c3d987c1032605a48b5c0ff030945a62b086630ec145962a39164a2770ccc89d516782e645363978187229a1f128b2c749117622f4436915ea2c70cec17f5161a2622d9438587130651457e2838578a2bb143c2ab8586a2b71dac46388c9101e0d5289fc547222244fc45d84db117a21b42bc51598e02143c19f872b0eee1dec2f1853d224144ce2b59132a2af0d1c17f5155917a22ea8a9c569065e05ec0ca51518992453e42c914d90ea230c3a4514b815201a46e851498a9e12dc0b9912aa28f0ee48a2c853228722f441551419166215289bc54f096e13fc89b513f8ace1cbc888876b117622f4465513d90a622f43d9513b8ace1cbc88888bb117a1f2c4659139832a13ac3b55137a11e21b445e8853099144d642988bd0f9544ce2899118a2632d84897c179225b153c25b86ef2257140c894c4c9224f215445987c1030d44963a48579215342a445d51238ade18042d987410d221dd2890c4bd0e1e18c42d9511f8dfe1c242d947d190ea1f4288ed0ab030d446e45e87bea233156c2c3511786aa44563e491139192203a888c72f0e91443e0c387c9221b23243de467b8ad619ea885c7132213143c393510782fe069a0ecc03303b144162ae837f09a1440e1f790a08bdb17b427d5101807a031a87fc24d0b651ee643a87b8a1fb025405f50fb8b8e19d287cc1cf012a09b412850f78c5e02541388250912b0ad4064c8950fad0316062800d019143d628a84fa85cb074417250f38c4a43c2172c13f05ca2ab2878c08d048d43be2ab84d2a1db145430d8728a1d714fc8438415018d43a655a87d4904b21a44124425882e109429f50e78a1a13ea872c5c90c39438e368861c899b01142664889915e22223cdc8b70f3543862b0875e83eb07142ef81f4a1bf040415a50dd83f608fa3eec7dd116a436e3f882b48eff1dfc00450d98ba619ca86bc5db0d7617da86ac7590ea6421a455c8ab116e221a869cd0f05790e4e1b68423072543460e5804305ce07ba3ddc41f082614fa3c6c78d0f751d9629c842c8ebb1d742958764a19f0db41c950cd8bc6187237ec36906fa1bf441188ad913222b2325c64b056e432e44a8890954f072c01f827303cd1df631181c70ef9225645b87f28efb022c201877c8fcf072c553477d8c9a223c3be87e7048d1e263c48894a19322d43ee47e18396011c2ec81ec8f07223c32645e98fba1df444285f688971e0c3f0405b86de016c22585e9074909163118244a18f19c4862c62b0c5a14fa861c2b71a1f1f7445a87f08ff7059418147e9916e1fa23c2c7850ff533d61b680470bb20e3a677c36d008e17641c84ce9838a07d255ac8b50fcd10c63178674800f072400382c4885710c4294842a904322bc4104aad8dd20b323ecc1cb008e17640f54639915e1f6204ec639013a0942553c5d70dd20b3400781ee90fb1e0c43e85948cf7155c28585848cef19dc2cc867a83ef071c02781f6954323243e44a9d953a2ab4553846f08b22ad254ecce9154e2a8422e8a9c99d333a4677845f19e933a623b846b19d12ab623e847108ca343a553caa7155a118c54d43db809a0f6a417c8a5105d43062b58511094a161285fc56b097a142c27d50bd8ad6144c2c350bb8ad612141f3844e87930f241de84faa17318c435850b7a12206b4319c17f004d0f6e2ee81f887ab0f6c27983d4899b0db426685d5072518c631986310a7d42d643685ff917a214a2fec5ff0b1a17f2859c54f098e0614858c855215f22cc3e050ad8a9206142bb90ab8f7e42a645e886ca14f0f7c203484b87de11523c5c78b1095139627584e50ed542962b6839b07ce120c22750a38ad6122c1cd8452a1430e6c2b5848b089d427e2b584970ab2160a84ec3e7084d426e37582cca13305b484bc7c911921ec284ac76b21271f4443a88ce909f05e4189409b81360942240c3ab06f2120440f88b7109d42460ae817d0359196632c866b0b65423e2b184ff0a8615e2846c56308fe141c2be508b8a8a158c23a90898a0e15d2843c093012e14fa842c1c303b1) (ReplayFast.packedGroup 6 0xabc43952998ac62f84157830d10e721cc8e951198ad64462947c73d0e7616ca6ebc52d0a7a1d8a567c4cf10aa375c278850f0a26145492191ed0e722b3a943c8b31059497e25b8b652162131a922d2450e49490e5fd8bdf182a48e6036830d252d47b6186856323da4a745eb51eda46a4a626ebd2811bad45c632e92389baf45c42678855061a4a7c943925f18023084036856b0ab6160c94791ed093a021406292431bad497e267885506624a8c947855b099e05e442a85710b0647b424e808524320c8c952925f00ce0d1c71a52a5855a29741a3806d1c694a8e198830d17f601b40b387b51166204c1aa5287899e2154186929f17ae2f7c036856b0ab6160c94791ed250d4a7e94f8549246a3004950c06d252948d61989234a53f158c5eb830d253b01b48e9929ba51a21ba91ac737246a136c8ad47c790361f1a94ccc01183601b494bc54f252b059c8ce8b64a527156c9005217868e058c2b8852d242e1492948c50900da05640b6909722a54a3e2ad9264a3db156c8f6528b80da2972943c49d010a2964062928917b148e632885b2918f23242b388c70ed548d62a491798ac64a0c2bc47f9915e1fe2267c855250e2fbc2b5855b0a26160c9458bf1099e427c2528be9018a48e452d44cfa5164a1c5f7856b0a26156c42a8be700da133c39c8775246a1c348bc8bc586162f1291ac75b0e46171c86644cf90aa4a2c5f88be70bea01b49438bef0a26156c2b5858317aa2fd4947854f0aa62fb45f484bd0e16127c24284cf14b602145f5841905621a1c3ad8e290e7a48d4713528f80da144c90c8bc516ca0c2c3e0928da376059a945d28717de144c2ad856b0b06215490084a9093a2f9c52d808517d2031403692898152377a943cbd5250b158c8e98549250721b445e87bf16c94a0639c927f8ade2b3a93ec563223a422293dc54924f31cdc93bc179066a45fe8bf84dd212b136c84a5241a482296a8f6c56b036247b28d2c6c7087a18ec8d24b5f8e7215bc5af52758ade1a743ba51b18ae20e6c24791b0a4df15c493752738e72463a938c0e917d549be1a681a6a4db210c414526b8172009a934c4b7098d468628491a0a4cf133c8d583850ce949962b585870b06498e25481b6a4c301ac08c525f94ae297c183855306a6061c92ed11b1021496e2a78186a4b301b492bc397076d495652d88552402427c5f88be9018a48e61589238a40f154c90348a191662282269c50f09a5494e2b4830d02b246fa928c3332491493e0b98159234149362a789368bcb179427d524b88e611e42338be917ce42945f54787801221a43c352498a9205cc8c4c5692311491e0ac816aa48b1b443ae524394d202a4605524197d2031405484751cc948fe43688bd0f7e062291ec2ad204148ee88d87a6a453154c914485990ea216291cc0a91d311eb640d87aca46f215404280671c551ea60b391bb0f51210e4648842a46b178c3585233855e0ab45325231a10e05be01a80be82cf05bc26e8166a2f31bbc3858bed096e153c281917902dd48be0d88a5aa45b148428c818689a712f426951ab897a46aa915c0a908be0452882c4bd2209228e45288a2a45302a40c6522789ea1c9a912c5610cc61d6a911c6010e45488627d87230c2a0e9290fc5610eb51dde2b78776a43b06ec7bd521b82e2061a90cc70d0e4d134e38584d2a42f473c0d652158a0605aa439c87310ea205c1ad51178ad2445a88ac32f02b20d5488a9152a427455440852118aaa4682907c737241b0cd484ac567212942be3da90af0309456e2b3915aa417051c0a28026a413157c3b1520781520612902c3e70a7d480e38285b2a2df158c2a3872f22dd47e63e288751185425684a8194a30315bc8fc5113a2260d5a292c52d0a4a4602401c8bd100545d61ba90a690bb024401344ed919221742764359a2ea0d62900c56b094614442c14819903620628ffc8cd1093229442451fd8cc6128421651fb8a3e06228fcc7390eed47de034816ca3eb0acc1ad51f3818a47c60548e6aa3df02a4734516f8ed645bc2bc51ed895216222bac50508f215d28f5c0691c8d47a624a8452a3cf156424e8582a3cb182c8ec85b2a3c70edc8f0c4e902d1477e43688bd0f7e476a8eec06902d1476e0b98186a3b3194439e875aa27317340f4510d82e61cbc19a8187221a44e28ebc50508f615da269c55f09a5475607590a4a3a715248af51d185820bfa8e7c0e70381473633e829ca397144c877c4bd21dd46268c4915e8fa7206c3e951c990d623244008313238f0b048ab51c58ab2127c2c251c38a261c9a8e0c53d0ebd46fe2a4850722be05ac8dec86f237722cc3da51b9917a22ec3a55117a22e0652889d113118d46162b78345034e14f43bb47c9a30a1f228dbc7410e7e16ca8dac03d0292007406351b38ac611b42bb51b181d2113a8d7c4bd0aba134a8d6c4bd09a546ae1bf84cea35312241f384288af7151c2b1880f10d622e41ab857b0d861d2a8d3c5c70ce546961ee842ea34702840c450fb897a133a5b0c87510e5215642a8b610e4d2d9e31486d121f52d960bc818696c3143c2898b6516c22d9a8d0c16b233f061c8ced11b0f65466e0b98159221e06528ccd09702d52d862a1908f10da22f43df8b60a32f05648a94b61830e05e45b040878ade0d3434f877a810b02140058086a31f15bc1a68776a31b)) (q (ReplayFast.packedGroup 6 0x49c496a90390452415285bc63b0e9542b64a5894f0eda0cb485650b382be009a856c163112123262ae837f235610ac21485cf07d219ca45ec45d0c86101421e8843107122de2b291a4916b18048f248b18e024482457c56525a1229625e926689030da4240489b8aaa443244cc563237d225e2b4919a8dfb170437e48918ae242da446c4b72165220e2b190ac910315540c3477d84be1df243fc2a1246521ee2b691e890eb158c8eb41d98b8a076240dc1c521e10f6e10d83da848b071c12241978ad2065a0f9c1c503e515f62b1857c858b072416242c383920b0a123c1c7048d09260e3824886f30da41bc437b86d20dea1bec36906f910fe2b2843e8ed7159c3b5419b8ad2066a0c9c569032506662b481988edb159c3b647698ace1da23b8c5670ee111162b2844488871594221443d8aca10f2220c5650881076e0e181da83af070c0eb48079036201a3fec81b0ff920de43a88368f8b21d43e2483190ea20c2004c8af00111e4e45787928fff22bc3ff4861916e21823bfc8b70efd207e45b881e8faf22dc3eb483f916e224241dc8a5107d1eae45287aa8f5f22f43d74139917a04e241ac8bd107520364648834900323244004781901a1e0243cc80d113521a6406888c904f203441343e590d20f923d1c8690f451e5643487948e4322643904865916a2192433c8b5112d202645a88088f3f22d43cf472191621c822f0c8830bc1165643f859490cb21e42ca486391021652430c87b0b29148e433852290bf218c291483790ca148a41ac85f0a451ebe430852287cb20d41f24781906e0f9209cc7af027100263c08008a41b1cdc0bd920ca5d317740fcc1c503f115d62b18574832b15a40ca52e78a0e15de2b18576a35714342ae91aa8edf159c3b751c58ad64712883c571220d43ce0e390f2955b074455647e785c61f9a425c56d1095426e0e8909a83df072c0f741ed839607b21c5c36d07150e461b683908ddb1304376409b839e026a0f4c1cb03d107ae0e581ea83cf072c0f345898ad616222c3c56b0b0d16162b585848b0715ac2c144d7897a135a268c4bd09a1135625e84d4871b0db41c6438f86da0e3a227c56d089d162e2b5858a874b0dbc1d24251839e0942228c56d08a111362b6844c88a715b422944558ada11523bac56f0ee91de62b78778859b074416641ab8ae206aa0d2c5710349069e2b881a6835315c40d4477b8ade1dea95ec51125794b9619f9180a1ef073c87b409d839e027284fc511213d42462b89090a5c70e0c21452cda59a2fc279bc5ef044e0f543ec8f36a5c300ec04152df807610a296ec5ef0e494b6e3a0873f0d2e448c5b48724a5b3058c1a381ad8ae206b296bc39d09f54b565f88bf31c8e126c724cbe90cee190c72452d38c864202968c1930a3e10fa967c39b091e0f62966c467249603ac5f552cb8c863e42938c46724e2492a964cbe917d6190c1ef8404a113141c2b1816d237a4222963c3e708594b1628a92c38c2a1c8a960c12d01094afe0b184faa4ab131c2ab850f24a94ace2b6839b09f524de38987268993058c17f44c797da1ed426384c922e614545f9909f25664a7c0d88ae72556140c0b98936a2a31bdc8a8529f97e21ed494f8854a57b15ac2ac84970b094ace26384c9253a2fc42b585150f6a215484f858b094a4a7a94ec56b0a2a128c2c544c9898e14545f684b70f6a2fcc2aa8bef0ac613fc264515f85621b32263c7b517e61554263851317de158c8af87bf90da22f43df88a197aa214e2aa8b64898f2fb45f38501096e1ed45f9855510aa4acc036929d17e217d4450922f117a214c263837517d248de2ac8bf10ad621542c1849f14b60ac491b522f90561ecc0b484e902b20edc573847d245d228642a8be717e217d4036856b17da2fcc4a788a117d2471452d8085056237ea94ed1e7253a0dd45f4529d80da140425b84c710a622f441587b302d213a489883b49eff1bdc49b48a187e2190c1ba86771f164a747bf482d8d9a228441652bb9186210643a8840a2a312dc2aa9150a573216446152b78dde1c928f3c56b23cd4ad61cb90a70766450e8a1883aa5672f9c5f785630a0212dc3da8bf30aaa13268af886d117a214c95584c8a563173430e52af8e5e15543a452ad8bde1ca2892c56322494aae3778726a55345141d851d38ac6474a953c55717e21ed442a867b2182125c94fca5b05624a7a070c64320dd036e06d80e1004d4a7e52d8bf117e62fa433b80c50c8602a474a529d8b960e2a49bc555126d15e62b18578a523467c0b35243917a1efc0c648bb917a22ec3a45235893e06da8c3c569230d47b62a78b64a273118492b4acf839644e2439c2af20591ed65af84cf10aa1ed428785130a2a47b492147b590aa133c18684cf10aa2b3c91a88732522309461082af0ad6156c88c85830f6a0d4c1978af50362058c90c8a690646019c6d08e2309f622ce1e080848f6b156c2b58583102622cc3da8811117a1efc5b281670aa6019c605849f14d14a4639b8331253e4a742ad856b0b064464948923314ca0d4c033928da51a204a948c1b1094a2bc49488bfca54b14240369098a54746ec0b6529f983a4a76157835322b64a6640984eb09b622cc3da816aa46b21cc5f08bdf055e0c342b5855b0b060d6c40988b30f6a059c033806d14b212945eb4873a5320c342b19235184a) (q (ReplayFast.packedGroup 6 0x3826adc50f0e4a43ec8d686111295253687d91ad028e0e3a276c54909d9252e022838e9293143c39448b78e161ca2372c411116e143c2a486e4916f104428784ed0dcb44345f744c7898e02ba276d2e710da446c5b28bd488232fb4281854f082213b43728be9129615dc5f781b1094a2b9c5f3815906ea05a489e92688dcb13b4096841117da153c28183b9093e126c2448bef17ce2fac973839710de4a1c1db85ef21b913b62088bed0a9e140c1dc84ed17d222dc03d8be706ea49a442b885b105e1e348f083b289db13b473345f383f60bf2276c41117da153c28183b925ce21b443785ff250e46ec5b581690dde13a48768be7099f4b741db441197da153c28184b7129a252402f841117d222dc4a5857717de06c425284a909262b9c5f38bf117d615a40b9815906ea0e5c1ef926910a2215c421880d09da20bc21e86e5076217cc267494b97d22fb42a78503077221b42ff926916d60dd437790ed17cd22de2a78503077222dc934885110b617fc55087c710da15dc5f781b115ce05cc0ac8193030a032c0508130916f0dcc1ba894b17cd10465f6854f0a06356c095849f093612242508bef03762f9c5f58bf125ce0e5c435886d10e2210c88d85ff114649a45b58373075a1bbc4508bf30ac210445fa8687116d10462b0857123021ce439381a10eb613bc208853e9e6f147c0c34d5b9ab6399e5f78e498a2637de2ac85829af71a1c21e4d5b97da140c6ad80a1110605e45ea4d5b80be15cc0dd80e70261252e30d83d48e43172c1c544cf8d0a1a1c34087210b29131e004879c8773131c28783b914b6252c26784570cf62fbc23d924108fe11a45f3837f17e22fac30a8bc587360f42267c94b10aa0ee452d8067099e2fcc2aa84c7097a143c6bd8df71ab62f9c0428bc517d203140548dd0978b14242ae849d090e2fbc5f592e7072e21bc94391bb07660dcc5e24d5b94b6019c251861509322fbc5f480c525ce02a443b8dd11cce356c3d683c102323cdc27d4df7929621541dc8a5b00ce133c5f98555098e2fc494f82b11bf602149538f6b21e135ee4a588550772296c03384cf17e61554263867b1c022fbc04292e7248246f4878494b8772131c28781c11296115c886494b898e0ee40e0855710aa296c03384cf17e615544a5925517ce14246bd849d09222fa45f580a9256a0dcc7248bc49af70ee492a84c70a1e48dc94f494b898e2326287910c8773133c5f98555098e143c42a88c917ce01b42848d7b08ae0ee424a84a917d62fbc1cb92e710de4a1c89883b68773252c2678855098e2fcc2aa88c917ce01b46bd850917e217d41dc83731f0619dc9658be89af7252c42a88c917ce01b42678bf30aaa131c33d8bef1af611842368beb17d215741f38df708522f140508e49a4861eca6fbc94b098e19ec5f788c917ce35ec2308beb08da2fa41f3885500da1f641c48df70106014402b844e9bef37dc6fe821d1bf535ee4a584c710aa23245f3806d097a143c6bd8e011afa020c01b8ed4929723245f3850910aa01b42678bf30aaa131c4a584571c9212542548beb17de06ec1cb92e710de4a1c8dd83b306e6485c5e24e49929604b44648be70a12215403684cf17e615542638bf10bea0ee41b98e491f07115c2ae849f178a3dae5f791bb10de4b9a1dcc457077220ac943883510de15dc5f7849f09264b224a5c85511922f9c03684c70a1e133c5f9894b1ed644345f781bb08c211b45f58be901d215741f38451089e19f434e83a317ea1cbc8e9886b10de45b48dd90ad07122f127b5c94b11922f9c284885500da133c5f98555098e143c7b58121221a2fbc973886f250e46ec7c185ef076e0ee41ca839706e62fac5e28529089d3e0e5f3850900da1b8436f86291f062f142ae86790b9e1c925e2c50f178a43ea7c1cbe706e600ec2e883b3071e0e541cb8413089e2faa7b5c06d1c8d252e42a88c917ce01b42638bf1129604840938f6b08c611bc23c8beb17d22fbc85d855d07ce015c97084289ed7232442a8be700da2fc42fa8509099e2fcc2aa84c70a1e44345f792e710de3ce694391bb23c5380e01b803b09a135f60b2805709f5252e5f38bf1098e143c723846f08f22fa45f7855d0b050e1e1c390fa9193133c5f98555098e12f428788551296232422b84a7093612945f88be90cee2fbc32192e71afa21c44518e0300be0f041e78f6109f63e2c79bc22b02aa4222701c8551c063cdc2f786cf04523daa79bce0310aa3e2c1178f6a9193252c263850f1192185479b805f0cf62fbc28384bd10aa474c43791bb21e22fa47c1845b17d60e6c1e887d9234a0e6c2b691d71e7208748cd51d7845605b48dfc15509f546967af8f33044a466e0b6815525653e0e79b805f10aa3e0c7ae822b02cd43c68d58bc58e262f140b34f378cf62fbc42a83d5259e0dfc5f58be908b6380479b8f829193131c33d8bef099e2fc48788f8917e211cc9258be902362322878c67b17de143c7c4847308ce2fa45f5837f07360f4a4a5c4cf17e615544a58457094e126c2528bf117d22fbc32192e7129f21b488d9155245a1d2a4a5c4c70a1e133c4a5894f21e2185436f86e10c52448433c837f23560f44380839d0b6544862e78722a1e3131c287910d03762fbc2678bf317e243c4938812711922fa433b92d2a21b155c2c150f197e2133c42a8bef0376) (ReplayFast.packedGroup 6 0x161c2c480690a16115c24e849117da2fa45f5854f01520dd495a43b98f7e0cac1dc915d17d920f602a823a877315545ea8be711421efc0708a5b06560ee430b90bd2486156422b8491265a2fa45f5883d015245d25eac8a10f7e0cac94e48a18f7e0cac0708a5b17e2228423e847717ce4af45f448a18f7e0cac89987bf17e64c842ac88a117da0cac3df850b0b0d228619587bf257a2f9c28480e114b601a42898bd502f2214c92687c10dde4a1c8dd93488f7f4cec5f687bf11420ee430b870b0e491efe5f98bef11424d0c3df48a1a6762fb4450855f01c2296c5f78bf108fe1044437886d0a0e1c2c28790fb06e64c545f491ab17ce01a4982531581524c52450c0e114b62fbc5f8847f11411efe5f787bf08214d3e33186e0a6772fbc2a48507269e4d0c208886d0bfe4cec5b5534f97de152428380e114b60ee45f8847f082221b443785ff250e46ec5b586ef21da2f9c03491e30bde4cb29a6c32b0a0e44cc5f7514786ea152c8a39268a60b4a1c8dd9304a6970cd48c35349a55a478a9a3c041071d4d1695c8746a687115c0708a5b08f611d42348be717d22fac1cd83e726831a84226533f887a47fc3b4484782b203340b491bb108d4cf604880c2a6770ee437793398c2e1c92999c397019a4ccc42350dda1ba2daa999d287076d48be94383b29c93153437b8b6a8657038452d8e4908ae48bc9998be700d2142419581c10afe160424e849117d22fac0548553256a0dcc1ba8bed266f1c2c87d532b82c60d2c17f432b9c9203845f981c10afe155452d933317ce01a422b8509245e12445f5849d17d202a495a83730b020dd45f690fb018a134419582eb1d450cae0708a5b17ce01a4195932b1bb14cd629c842ea66748bc72480e109460702998c03b00fd4c8e1a58778a617102c983c83b0f8548be98593231c924c1c2c0857f077248bc5f684d30e1643ec0228725265f186c308838ea45f038452d930b17d202a42a9922f265a1f040c6532d8a06450495b8b6aa45f4c1c28180e114b64c2c5f480a917e2392422b83b90bde186c5f3806906ea4c54917530ba646392498385810afe4c2c5f6870b21f610643ae893706454c2e983854f1c92125c9858be6a64b014403f5323a6464c1c72485810afe4c945f6893701c2296c5f38069065638fc78e932b9c064ca603f9327802e0522992d32317ce4c1c7248bf30aaa4c2e0708a5b00d216045f885090e4e1cac37785ef26162daa991ce49260e125c990cbe917e62fc4321867701c2296c06280a91d594c7e3bb8775065a19f40cc8441263b21243e7531ba51e14fa267cb6b02d21bbc27484cea6331cbc3b45317807600d42154e49a60e4b8472453158aa6446c41a81850a3e101a989c03d017d44f689e8166a6230fa42d947fb868e1fea987c2c90dd93a9e28e87689c93038452d93071d4e39245f480a9018a3aa4238917317cd0fb61f686938d261132206c51f08194c3630f85b50bf2193441f88869d4f4c1c0708e491d4d4c2e2ff922e9d4f2fc452d8be908ee2fc45f98a5b17d2031433b80a90c863a9a984c01d029122be01a8428908f1f3442388aea60f03840e053058a1e1c2c87d816906e64c0e27483b2a603005403f52ff8c761b2a97ec39b089d4bee91192f9a51e1d7a97bc0ff087d4bd61cb843ea5e717dc4308886a5e300ec1c652cf81f2113a573c091018d038657380e108ae4b3c970c55b212d4b3e96783b925c2038422b86170dbe1b8439285cf0c5219e2967d2e117d22b9c07083b917e211bc22e8be717d6144403d92cea167059485952ef8a264712976c6ef24994b86573855901c2115c84bc5130b052fd6075845095cf038422b83b917de2b9c5f4846d08b62f9c5f5807b17ea03ac09a4bf581c22fbc5738be908da2f9c22b83b900f6425c30c83d508b62fac0dd91b101d20fbc0988041018d2b9e84b8bef01c2115c9708be708c22fac1f392ed15ce017c5fa8bf30cc61584216811b25d52fd61f38bf4a59b05640b9819295cf15242838135019603a4573815925994bb60708bef25c22f9c2308beb07ce425c22b81bb01d24bae3508450a5c30ee484b8bef01c2115c03d861907aa0dcc1bf8bed0a86141c847886d0bfe49a296ac549259b15e40b9886b1542064a84bcbef259a03825fac5470a0e2fd406580e915ce05640b98169212e064a5fac4510cfa1a745fa872f0af221ac437916d23761da42758168a59f186c96752d38bfe21b42bc52d186ea49a420292a99076215a925d2690bfe450e43685768f17152c1ba92a924d113b621e86c70f16229a1d8c3b122861012070d24b09da12a424f8be901c244cc33b8bf122664b2c5f952c982ba009a953c72f0ed54a7e30b8728a4e348b43a452678c861b2a92ac8bf0e91492e07084ed2487144c2c544ed89da2fba450cbef082221b488d88a0a48317541c748a191422fca91bc3e7089948ce06583970885032684280c9057d47a61ef843ea3cb147c21f51d78b72421285ac577216a2daa8d2c78710c5466e2e5838ea21b1ad421e50f18aaa464286ed13d02d142b60fd829e8ff707ec181420184021fea844c095018d3e2e2aa911c9f07011c2ec81ee9ed71ce43ba4e6787be10f26adc23306011b9688d88808823152497340e188220ee437284ed17de155c24f84a509522fa45f88d5b0e261c2c5f986770656)))) (q (q (ReplayFast.packedGroup 6 0x2a84406928723761c94393934b07ba17bc30b86010c1613cc27a8aef10aa06bc19e806d14c60bfc8f182c908ae11942d986931819259e9bf91730a9e423c9e0886d10de4f2488d85ff250e46ec0d7885316d61bbc39285ef2795259660e8c23211e21b488d885317c1258e3bb92db0ef51ffe0f887ff01c125861c0865f084d1ffe9bf854f12c245cc3ff8c1f12ca259c6138bff067e1ddc3bd873f0d3a448c608872508c21bbc85a47ff8ffe257c4ad8c21067e1ddc5ef873f02f2448c95b924c8fff153c84793c110da446c2ff93c910a62dac19e81630dde0bfc181872503a2179c30587ff128e4e1a4b0c54f12c2258c60e8c23184a4ea419f8bfd17c21ddc3bd817910a614ac29c924d0f82446c377914110da1c9493485770bc60dcc1ba8457270e301c2e38426a29b05cc9264955894204c20f8c0e103e206d40d993df15da25549728c1b02b205cc5308bdd26960cd490787cd09b6225c8dd81690aa601a4601909f17f125560d98aed12aa306c0b991c30dde30642aa914c92af003403f495592aa255c8ca53df81c207c40d9854f0a064f748e186838dde2dac42d87c70d054f760b993db8a064bb48e15195867e1ddc39f851323294f668b593d78dde470a8b5c15902e6140c2a790dd16d6214442d8aa10f8e45ac0c953d5901a1ef29e9c50125a107c60f88c150a924dfc2bc93d190da446c5b28bdc9e7300fc05f49598b8e1d720f8c0e103e2153c9bf8959035e4f348478a631e724f3e5b5885b0f8e2d945ef4f398a9e1bbc39287270bde14545ef8bfb02f211f403481871e721f029e6c86f23764a1c43685ff2236153c5b586ef0e4a1c9c2f78515030e05e49e5ca5927462f5c9e591e292b303844ac8aef25ca30842a78bdf12bb0cd444b4959a11e21b4405d11b0a9e476c341c18702f22b9231ec0f908a917c63f782468bc318f48d241f183e2306460a91d310da446c4298bdc861f190c20541f1861e4dfc070880b15de307c0d7833d02c60c0c0f882ff058225744ac854f096e1acc5ef817910a61ccc92687bd0f821f143e386ef0de21bcc400914111860c5c934874b06e618ec321863d180a4f346108567101a023c0fd824710aa1fac3f6887d07ca17c438f8683073217829e6c163067a1dec8c787270a5614e429e8515084e06b49d0c447096525163979150901703842a791d310da446c9e481af10162d945f1480b81c2474c43693c902c6153c2ff8b6b24d217041b486ef10ee1eb443791bb250e455488d886b22da214c378894514b211fc9d087ff0e5e4f2c4058168a797019c034885521da2f5a9d0c727274214545eb53c9a2362bcc4298ae4901713ac8b787690d0619fc430833790160cda9e3c2870ef1436631790d8861f05cc1878c19182a4eb67c591d2861f063c0dc937f01c24f1c9d6854f061e309c93c8be2861f05cc7bf830ea78f05640b9833f0eee1dec39f93c112be256c60f8bdf232a214c27a8515249a1f041818bfb0dde46ec2f5872502d24e1c308806d10a944762a7911ca75b307c610889b17bd0c3e0ac854f096e03f40b9856923a62264435886d10de2a8488d85ff2376064c0c2926902d2032c05080890052017c09887ff24f22f8c397880d07f22f64057849b0f3a0c3c9d647ff984e214c5f2430f8ffe01b418753c590a64f0e85591d2a783153c8efd1df23a5447688e91d2a77f124435086dea77b4c7422153bb8d3e1de29dcc5290b05491618e8360926b1ce449a91810eea0d7492253b7890e1b729dad1bb02d1133e436886f0bfe4a1c8dd84cea76717fc8dd886b02d249a41d593a6a7630dc429f53af8d3e1dea9d6d27917ad4eae43b87ad022d4ea619f87770e7e14548b9896112c646529d3c5430aed4e9634e844ca7472f5c23d8bdea32b4e6c8ca8726a74301a41a287770e5a14f40d680cb022e1d2c36091e2a73f0d0c9cec6af0ef54e6e393833f0e561ddc3bd87112733178c8db5397840a009a9cac7770ef61c9c39587410e7e178c2e485b2a72700fc0f7461383f608ea0f0c1e10475182630486130b654e4631485b2a71f0d0c3bb46a98d524e1a9c6c163035a0a4c18147bf819a1efc220538b819a044a9c4c0cd03254e1e19f9385a36e1dda9a5c17b26954e0e19d8360a703087c810537f8a06141c60a537d904e1f6a351c6a90d4616ca9bdc5d1071d4de641888c2a6ef05cc0ca5375874a13ea9b9c63b06e610ba9b8c7bd1542210c5f3cbe703254dbe1d180f7217548ae91586b908154db62758768a6d717541c548078626201c4625369a15615e29b3c6630cba0e3a9b2c091017d4d8e1cd844ca6c321b4938d11b22aa49c29afc61b0e554d7628e840aa6b7230c5b092e6a6b30f7c40653578cc61284370535580820e329a9c53b08594d462ea8390a69b468c2175349819a065a9a1c3971ccd4cee2a184ff08da0dd4925533589fe44742bb52d3a5a62daa996c3910ba210b2990c1ad01db03b40798026a62b121c1f392eaa60b4cd43b151758c2e1caa84ec48721391e0e432878297e71884406487b8d4221ea5f8c7c90aed2fbe07c81ac97db18442d94beb8bb2433a5f4c84910e12f9e274843e97ab116c7334a5b88ae15da450c6870886110427487bf8a3e064a1dcd16d10861cbc343876909ce110a195c6290ce903860708a5b06561efc45083b917e64d342ad929317ce) (q (ReplayFast.packedGroup 6 0x385e718820d0446385a718ce31041e3f9aa20c55f0ac2433a703c5d10baa1d7210dc21b0442085c1168e068437086c11382111c2950fea1f902c8437086c704543f9f9e0984751543d806e020aa1dcfc904b63a72a1cc00b002e052aa1bc5d303d542d627f90b4a86b0c44804543381520462a18c4850b0507a62eb81e8a85f29ac1518b6ca85b3f2474e8261204950ae01f81e6a85318d487c5427a10e4c4a80cd01920420b4c168903f1dfe46647dd542582f249328a1d23f0aed3f6688d91429f573eac7ec82591f7139ee73d8fd904ca3ee2a11cfbb1cfa09947ed504ba0020b447d64fff813a18d47cbc09b0a7d086e10d8f969fe34f0c5b24fa1a0323efc131904a9e0f3c1c7d0901504aa3ef27d0c25904ba3eba783cfff1fe2098c7d04f018a924a4276fcf011dbe0b5c78354218ba607a238ac03d02a106362a980ad0315060e0c1851b031919762af865d0e2a1d6aa0fc441283b145c2bb541b8a8a15daa0cc041282f02440605415819605540d25413812a0302a08c6e1088e1b62a07c043008e13429a7c499269d50361969248a29b4534436540b8a3a10f2a02d0fb280a46b2a04c6590ec1501e8d690fb027e501602281488c33129c30c83d8a80702a4238811282c313e40b0844f28030fbc01353ff88a6114427c93fd8a7606b2882c50d22094fee28683d8a7f300f402084d081b74f9406d53f78b8e08f206dc0db0c674f940d581a902c218ca9fac0dd01c6009a9f9c07500e2009a60dc03f18350c3e23b830ea7e31a7462d53ef8a0e15e29f6c8690fb54fae29c842681cb0e8c072844ea7d3098c7d3528b80f64a2a9f3c7c925cd4f960be815d034d4b4e2a192d2a7c74df41bc53e1815a220a9efc26104ce3bea9e8c79511154f3e01a80c0a79b0f7c22051fba3f6102a9e5c6650ec14b46343876ea59305849644d7b88de0f7c1cb8d7aa21b11bc1ef910d25a14f2607381a8a77b124c2c45185a77a161c27a9184a77b14ac9d9c3450eed4ea628884a50b154e8e0b99186a70f190c399874aa6ff169c33a419ba77a066a9abc67d25b70d0c3bd4837906e230a95cc64307be13b21e6c3970799453e8a78b6aa543094414687410ef13a267448e9704b63fea94ac6490e954a2e30c84a707a9483e27a8586a36746cc945920f1fe94a2e12a82611d05483e12d8e90a3673ecc8d98fa4a3c309541319006a3b7097481451b384ae39d2744c25504c23a228ccc043232b175c0f7484782b246648c343cd80d2211a1dfc3cd077e13ea8a6c835081525662e48958a13b41cc82282d51f9d309e33186650185306e2e9827703dd303e1ba926897f74ae48884bd78a22161a3f4c7e90fe52f1e0bc85550311254e7268de102163aca4a8c39b091a0f6247cc47f25cd1a4e2a491da85b30bf4170823883e303840f882d9182e1a4c0da8a610a26479c8b9872b180603145fc8617015201a40428dde8d271a4c57681af11f2305249ac7890c9923e65308549182e45cc5fc93d110e9202e0bc81888d27305434992e5183615244ae8bdc8d274dfc60a8173183215247c585788d07198c84e42d981c20b640d981b503e21a4c34147ff863a4e0a3fed19f02d11a4e28185132386479c37791730e5617bc30b88550d2628ac5758ae900ce11c48a346938a06153c0ac916b25164372341c1b514ca06cc9ec8af08ca3180439244cf8f8a201216cc69301c224d416c87fe876b019c0b342d985b24dfc2a7917317f60ed437793ce876b256c4af87250bde185c300860b10aa4a3c0369225180a0dd4934885710b620bc3c691e107690b669bf82d882a715843318426829b054c007814c85b3153c8b9865102aa056416c84cf035e0cf492282ff12a60c2c42a861704021c9455687e7001e01fc12044cf83722ba440586ef0e1a2dac57185ff061621b44a842d9a2e6153c34181af067a491417f89530582133c3778b6b10b61ff416c44cfa2e6153c392861710aa23e42678067252a2f5a47cca5d25422962341d1730a9e2ba4341880b91f623e439285ef0c2e18043058855251e01b49128c0f15d519468b9854f101619440d7833d02c6491417f89530616215430b87250dde1f9c86e805f0481254e52b84cf178d194640591730a9e06e432886ef16d6453486e85ff15d221b403689518aee2154236861726ae2baa328c7250c2e21541858651063a2b8c4ae8bc28ca31c9430b88550c1618048b9875d0cc619444a8806d02d21ec48dd8aa110de46cc613495192a625445e3928f261e16ca405d1730a9e48543d991bb223621bc2bb880b035e061c0bc93a314b1202e90a880b0f65309e575934b17b1303e23691468fff24d49bf81f101c230742a787ff035e4f345328577099e11a423a8bfd181e301c612c0f921491ffe60e854f15e21ffc0ac87270a2a2ff45f0934b0f961f3455093b2981b019c948496597d2110a49ac0e103e24dfc34989650a9e24d497291731802133c53481af181924d64af895b126a3082606d3c115ea23e447d893492cb4b9461247ff8dde4532349c1f101c21ffc9bf89650d26307c2a7917317fe133c53381af1819133e034887508f6133a606c54f15e605cc0ac914d0dde1c940c386170f8221548dd806d02d1259e28a861507a11a4e397856726fe153c25b917312ce257c4ad8bfb17be05e44298f7f249a1ef43e08bcf0dde) (ReplayFast.packedGroup 6 0x7b2aaec59f0ce1556e27a82fe8dcf1b9c3a1555987ee2032aabc1fb2aab0bf4181815f0599554e399872f195913c6278853ea78f4f1c17e555183f60a5aaa7c5cf0ba2135aaa6c45b2835552e2e981ee87eb0fd44065549812a030a101c203047d551e2eb81ecaa8b12543508bf4a1cf15b41cd90e6aa87026414f554181ee009aa9fc33f06c154f63999294aa77078c14054cd8caa16ca41ed4cd03ba20f403f553986760d7a9cbc29f272e0a72309c1dd0c25544e19f93ae891b1234a89553788b6333aa9ac1930196115206fc39b01bd54ce1ba907caa630154040552f88ea506a177c1cb05dd229628688a4aa5b175c3b1552b855e0acc529520d82b24832a94c87f054e2152a93c3df019a064c98e843eaa4b0abc1548854aa47484c1ad535d8666445c290915a90c31d2c320c51926b918fe320863f10c1548642088a698272bd460980cd14d1547e0fd90b304960a5aa8ec1dd0471546e128859903dd40ee1b784bf09f5403632386ca9ff702c405b8026873f038c102839e9f573eac7fd826304aa40327fdd03b04ba3fea728ce591ca2098c729551983a20734180439f873e0172a8bc5cb219d5456028803501011e1625b854b0f5d16563c28594aa271a849b1484b81e2212aa88c929125a009a907c687162106a60d481ab0a5a483aa87c0eb25fb123c97e550d8c861924578550b82c60d1c0d5550981d61abc22955078d0e117436555058926161427984f5089e14ec0d24c0f8a96303aa30c21728c14e1e2a89386a543026495051478a02451a3c5c5010f15517612b945caa0700dc03e550186360d8285ac543216951c610f9470a3b709548ed4139897604e21f2c36b07c91e061b58780a27705cc89d5431863a53d2937c5592861385e04a8e169c93058c93741d98a0639220e1c1c303b153fe283854316d621445509186a49713fc2a1924aa98f142ca635185836646128ccc2ed233153f61608317048609fc16d827ca8171a1ca05876ca2ff1cbc199917ea9cb0c4c40288030fa2232ca72540188a611441d19400a1cf12f487354fb88c20e5c21e48bd87be154445e54f99efe14848a8545987be5162a7bc737288953d6386875ca9e7141c2818a04a29f1bdc8a754f18a16155c87d54ef86e20dbc24980eb089d53b618d8364a9d70cb41b154e98a2615642c354e78e8614fa787c7370e5e26aa774cedf1e1e0b44774421b8a7a1d8210cc21b043150eea1d9002a9cb05eca71c3350ed65386275819482a712840a95349866a4d22a6fc48702a525de1b6933712ed537622b896702a6279e4f3845b08da276a4f3c9e708c227620a9c36d06e2054aa6dc37106de4e924b3c36d06de259a91fc543247e4e9aa6cc1792989535e28784d0a9ab4a0c20854d385a63c0aa68c0ad0305533e0b18302a99b077412054cb937a0dd44e149f393e627941ba8a1087df077417840df81be0fbc227510d872e154c284837524d21e2c428884322194d162a6934516d5499e23b9266978b12345e254c98cfa17bc36c54c78aae1342575c0a701522baa5f6c60717d95316281924ca987144c9ca54c18556191436554bf8a3214848c44da391a21db26cbc391084d36266d18d891b2d52f69c18d78872701042e88392a9771a6c34a85b2a8bf07ec18043db809e517a0e2c1c507b552e602a807ca96f04a405f4d8984aa3622a5ac011018d36ee6dd8da304c63622a1bc03f286d51f62e6803f03d536766c98d9d04aa36b26b0cd611b1209846d1546d82f6461a6cfc5cd28d935fe6cf8d7ea8db08dc01c81ea9b3f0d3ca3e4d858b3e19d26c0c2dd05fd354e12b946c9a9f0f7c39794449a9b354c6a68d810446353a6a6c229043a35326a9cd9f1b0a087c6a954b3879e0202161c7f9058552c602a805105354e5e12593968efb16f43be54af8c46091a326c61f0c9952b6025806ea9570fc425554a983f608e2a53c1ff047535e62b585711af1529619a8b9c99d30adc3fa844b19d149de2aa873324ed528e0269488a9430234123549f809a07e2a4ec1050569526e3128246a9331aec2ed85f89af306ec6bc5497809e5222a4ac04f03e5524e1998b8ca923013c0fc548f8faa523686481f2a917178c2b6856f0c521b4435854898bbe07e2a43c65b0b654ba602792e8a90b05cc2a48184a9071cac393860116d152060ac8192a74f13fc9d3547fa47e4b9aa3ec56b0ae206eaa3dcb971726116c5c8547990d21f92a3bc08d28c7518c15a50e9a1d2091aa3ad3c900f951ce28a8082a8e30954a37c02b210951b60459464a8d700bc842546999ea0e3c01d8240a8cf0f1c67a54658c4a0ae4a31c7e9048d518602785dd28bf0ae468781f8904f16342c8864c8f2f209c3cb545d8116091a9e4c3412791516e1858898a8b30e5c230843ea8af27bc4f58026a79306bc9e45455806a046ca0b54538c5219c2a28c05328794cde287855f266d513e34c83a108994c6e2b0931aa89b0f2c2e5803b0721512e28a8728a717117c9c551218b8e4482a24c50508c215daa23c5050af91f2626c84e90aee1f240ca544588ce1a1ca22876909b6139c2bb8be90879511646688cf10922d8421e84d90aed510e2a491770af13f9e7488fb304ce40a27e1c6110e513e6e01d85cb07960e3a718c62f0ba609ac33a4e1784d200fc0634e0f824e04b421442199c2e3f0c7cd82191c1d))) (q (ReplayFast.packedGroup 6 0x154c0548173032621343e587cf106a1eac9155667875a0de2b16c0fd2c5a32dc23e8cdcaccb12a49215663866659861848354acbf15242bc51ef818a47bab22c3332c8954d60aa84f92a6957068db95c08f03183c30291b68be31e042f85645a2da2a84b22565dacba0cd41978cd2acbb31d41998c9aacb731fc3438c7aa83f1f3ca0f884909b2110a8f2c54725cd1efe0668aa110864794196877b0cfa1efab2cc86d22aa595e2a39622870f1c3c2878386aac30c2488a5505836254129ddc3432775104e2099560981f1404607551582365452910d2232441595628491e2a2ff151c8bf5019859e40620b0c15d02c1437628190dca56b116495a4481805a1202886c45d2219575eaeb8428a83b1ccc3a647c9866a05ec06684690f914d2630287228f934d243e4941caca71b7c20c86d8aca3139c3b8564b8a1e592ab27c61b07ad593617186e90e35592e3858726ac93151cb1254e389e61caa98fc17b22da2a8439b94e2890704540508482909b0334426844087d74b9c84783ea97d31ddc19680cd08d22fa426e84d9263e147c0cd5529aa5221dab23c60b0e5159160cb81990a421392463c8c7101d590e13f955f04f139d61328e74a29f151c27f914eac831a1c5c94b9f949a01a45cf563f808607ba8ded1bd02d144462e7871a90c71cbc3a547878dde44421bbc6af2c550da61b4837729f61e1c342868110c558f643286f88edf1dbc273940aac2b1cbc3b655fdac2a57f465c561588f258523e8cb610fa24fbc28d9186a35f143c8d7563b8c2a0f52b18d5bb2c61218e37886f310c547964218aa1019a06640cb84e923c958e60ac8198ac6f0d24af895c0aa13123ca8456358ba6077433a40df891e037ab19c03f2b510fae2338ab2813f0fac04f53b1897e4ec2b18d08f0afa2afc23f8d3cac5f18e4a35562dac5a2a2c23f8cb8ac5b11ec23c8a9485df0744177562b81d658a6244962787ce1142b12d0a90e95588e39996218c8a1d2a902c56d2409587e1c484d091430334450554181e25502b0ec81f110d4bfe3368280a01b0aac806448387ce120cb0d842d0cfa4bfa3dfc7bf09d2110ab0dc3e709064d8a950d2a1053150763e78aa1109221aca0e843e97d31dd43bb867d065a507c0cb851b0a3e15dc5f48440ac330f7c5f3c0cd17cd585e0668193283f1f3c550884910d6507a9d2c3e7090e4e9243dc39b10f547f62b091fca45f11849179448abfb11e4afe53698a924da4a42561588ce32cab09c397281558469e08cd6ac1f11cca9b560d8bde1b1ab05c0a10305582633780bb064255a2b03c01100460522b02c3f90f09580e8d684d70a1a33d2b00c38909ad57fe23c8473196157f62308ccea4eb1ce493a55efabde0d52afdc04302a157e67fd812eabef0aa41ab4d0f84ce3d820f9cd0f03e557d643c87e4a9270cbca49524189a249048d65447872e511c435884317a957ce2b080bb0cde5732af8c1d1039a0c12af7c811223648b2af6c719239557ae0b98846abd3078c13c55e7842a528a8cfc54f233e4852ab3c1652acd54261cd9508873f01cc0b2839ea4131c64904487b81d621eaaf2c82f10e1578e3338280abc321b488d8692abbf0e5c22c83b2abbb17442e790faabb700f40a555d980f65472426c84d0fa6064aaebc5d10ce557562aa8649031a547e8fc874aa3134c1ca8e80752a3d135637784d499e733cc23c84611a4d33ce67e846719e5026e317809aa133056484c81928b2b151c8c442c58b2a0b12accc35724bb49740c441db8056076a996cc892b323242454d32d085119ee24f867a90cb219445455d38a524282ae8c17b29c9573e250842aab9b0f9c244842caa5320641ab55258ab212742c2487f90fe54a4a928a50ab9705ec9a455c9854e0d5aae3c0a703115716154835aab874fe40605591880a45f6ac88746832b45f40ca48618c861554054847703121f0c3e3883b118a21829a1c459268557065b18774a60f07ec1a48302a34b0f7c9838406a28b45141db40cf819e4692adfc0bb085556f62428584a45f48bc43755bb8a8e15e2adcc6af0ee956de46290f0ab6b0d3c1928f7aab6747e40c455b191462302ad7c6a10db156b67b28e05043e3cf29b8c0cd07be4dc40c455ab855e0d6a985c0a92616481aad0c3df2b414c7606683df263956a61349548a52b154494a55a78e2e1c1c2d955a58a22122c2c1531d83324c74ad055a388be429aad0c45f087d567e321864714cd5676288839b09160f4aacdc50b27f243baaccc3751941565e1a493ae815711dc05586470815549e2b483df019a117ca93819309be56563d787caab2701a46ef559186e61bbca78558f86921deaac6c2551f9d562e397873318fd56261ef8784aa7b1544a9e551d83f65472ac3c8110a4246e2ac2c24304f1560e1ef8843101a137c7335581ab0231e41998ca8ab030cbc19a8ce0aaff00fcaa34807900e4642aaec5972ab9539e2d685a906e2539a5f5c04717d555f60348e04aaf702147025579808607b218cc07b047d071e0e381c9063155de021954aaaeb077417a5573827e0b32877c50b21de4904a635571855602ac74a537f8b364dfaab7c09d0a7d55b63178250881f072c0e782788813102428b840eaad7077413c556983ba0a028cdc3c52335559e1028304aacb0a9481e5563976a0ac456055618ba218b4338555f8ba6) (q (ReplayFast.packedGroup 6 0x3e7e15182a51529359e73080ff1bf5170e2e18f329acb097c7cf45c39e8a096c73041db8b86076a60bc1cd039e0a6a560c5e50792143c1c84abfa1ea187255dcabb23c2476c7fa4abb9f663f3412c8fa4955305fc0d2419b872e1194066819a953f16fc133946a90831554054886311861f1442091fa95231a1c235872f24ce2274540c84322da399c526c4e70ed128e63248643182d23ae2ac95bc91d31554b1047ff829a3c723c3c55511021f1c4628787238503ce3ff80f315222934a7688e88fff23ac56087ff1576293454080f3152206cc51c833528da1f2c8aa91c323921bbc8788abe94c30284ac248eb81e62a4452688e9063654fa474ca610ffe2aec5268a810a2605e48e48abf0e66155447485870b16156455480c52a7a192405688b91ace3594756880d0cee0f7c54f48e991d223ac0798a91149a1ffc55d91c9157e2a040d98a39238e0cb419a94c3158147262899218a38f1554399817928da1f2c88d880322aa45fe5e3831504be1d2a55ec33b0be51ffe55e87ff158203cc1a18a90957b03cc54887ff15824b9455f8a810a8e45fc55e8a4d23a621b48aa96232a0229828bfc7ff158203cca898a908fff2a0439b80f3152249ec51c8163067a15248e9886b10da200488d91550ffe2afc5e3874b150205e417f863b0142293454082c129fa5b7418b47ff81e62a443ff8a4c94df1cdc0bd833529c929360798a91067629340fd83032aaa0bf427a86e90e4d29365378a4d06165b3a559c555112d2a7e2488ab2909f1ccc42748658cca53d2403c163238d03ce432886b154203cc4038ac10e7246048c7832d150251b451c4807900e2aec8bf92491472058c54f8a80a2ff0cc45404a9f90ca21ac39b931f02f2472451c486590ca201c9f78aba90cb201c2a48aba8df70c2443286fa8af705cc8bf40f381e62b044038abb0af6354c54043eb8dde4aba079d597157a201c55d8abf0a8e2a0439983492cae29841f5886d10ee455440c938715522a7c51c816301e658c453740f391d623a40b1834901e60bfc18186a50d560b241638205050e5afc2d94a9f90d62a840bd832f22a60554b3d40f386921de40b196a505fe0c0c07982c7040e0a14b5f91b687d74b9c2ba83eb08e62a7c357961b1551595e4038abb0a8e595c46188c516c22064b5195f7065e28e2b6ec25f14c15b5e29e927e900f201cb6b8abf069e5b6e0db9132adaf5b5c56088eb11d25b32b6cc1dd17da08eab6bc80714724f5c89d56d58612445ab69c6070e555b4613f82e704f9201e4038a80ad9f05347885661829a584e1848f10900f5b3c56085130662201c55f92e108ae5b4488d92192cc22d944078553108645b4554849d213e49bc55e8a9f2c262acab68c3310a26204490c9661acc229ba403d6cf15820cc40b185130e4e1bbc1a3855502f2474440356cf91d623a41a594c2ad9b0d24a6156a3a5ce0fac22b96a2ac6358c4183c3072b55201e3998806ac634c1c526457b8d662aec55f85470e5e2a041989279147215ec0b1916d02f21dac26d83472cf658c2b65c25d20115b2688d818cad8f197c2d9522f8a0a0e5c91756c58aae380c87756c38e225b062e38724ad7f0794336827d283702d405e8026a39f058c0d3519388b6506cb34886a834f069c8e781ac9edf464c7b756bd856e1fd42259496aa9f553c26b91ad084614349a34b9f973e01b40338a9ead77172c1c854a18c465282b5cc3fd07560de2b5bc2530ce95ad67b783111e915ace333842aad6300540068080ad5f09ac6cf410382063982b56cf651d72040473556ab8d721932b54c6b70c995a9e3f287ef03f200141235419a83251541e956a582c61de429e81acad470d3435780f927fd5a861998896ad3f1294b4ec5110b0547de28491f6aaf703f4034957aad3705f40d2569981f20704a8556978c8615543978d7b2372211289ed13d181d58664218aa102e658628d2c55329e20dcc8d281828ee3124c3b846fd8dc61bf27f2cf1105a23c22107c20f043e3f9256ece3f075a418a09ec13d03012b5e56f8add0c862b5ab4ac5530aaa3472b49d11b10da4b9a8a6c3df08b6190c8a692e6a18306c48605691a156214ab47c0392d1b17340f6568b898612f40a8520386820d8a7ecc55101523f645e3465d8abe1974901875aaaf30bb4abc5689809600a407f806ead0f16dc0e28379103e1f7ab42c46923c95a0e90591caad03216c7f3c7c7030539d67f38e74acff137427483b680d701ac2388e46aa87550c128567d8c6e0942b3dc86b1002474418948c78e5e0ccc0b9819506ae13ac463567986661cbc3b69093230d59de2a68896aceb446c42953958f7a214a82ac33f0a1e4e527ebd03920aa08747eb5673a9ae1c6ab38c22128d559be04480aeacdb015411880829fcf59b47f382611d4159b613382631d2139d67e68e751fcd59ae2f69374a9eb0c84a7a4be790862a845f34483a14a032c159848289b32274453884316c24b9c2be851709b210f2b34c5650a8a4d62a82c13d0291510e9fc80bd03e1137e25e84c10e3510e626f84390f5d47fe221844109ce3a9a6a9d1d310ee2064436911b10d645b440085490a0e1cdc19881790eda0c54a21835703120c346a9477181d254140d885290a5a113c27c81a4888b1a84b1541978332065c27484eb0a3e148422291ff0ee148ae1ef845f019a) (ReplayFast.packedGroup 6 0x564066833323fe066252fd1130ed929765eb8a6514ba156c52f92bd18124ea406291f114cd297e07086b3257a156c33b93a91f22190c52f82b31ec9299694e92bd180e4ea406291f114c9297652e920315d53d561a78f54a59714b48c14aeb8a22446495e834f2b3e2bac965559f8a2244641a792cb257a03f4062851122ba39ac0548c03255645aa9ecd22b18214b2e95e8f55275219dc5328a5f2b3e3e42575c0fd018a2bac7354bf9829a3b62574d20718112976899970f14ba4b2c57493d922ba2fe2965d70f0a264b2ca9296e1217a1564257552594ba54948f98bf6a5974b2c5fe84910b154b2e5ff86b32dc21214965570f8a2644ccb3291c517fe2ff4965c67725962fdaa56c159245551e60d896648ff7058c3fd4c19984630645ff910d182150861849246a77b06dc1a781f0a3bb14248ee5267872e499a9d8c34b0ef54e66a079194a6ff14249b8c069266547be07e91eea1df0044b0390eea69f42ac90346838ac21a0a994c33b06c54c76300872aa6030c2476850e18e7643849bf52fb835e0d8a95ac03726514a5e8ce9214a4c700b498e51478a1e1caa875c5150f021caa7b1c49b08593d863bd93990eed3cfe79f8af280b7016c0d64f5b86ea4ad27abc067252d3d5694e92010aae07c27a8c615269d381e99b870b0abe381c97d4f4f804200940c093b09e9b01b48a34f4ba84207a43ae4f45836a4ef27a0c1af1c913cfe5f1970118313b2e2a788969d63154c9b84df982e6056490848ada23647b2455d15d24c62322445c4a3119117f62e386d10ce5079eb9081e704b217f479948258836466a411c04121d51f9629f873921711be62e593468bfb17f40f382591eb61be40f3825904a61764b8c41f78bba17e4a3c81f68bfb079c12c97211e6617f40f382591ebe1be40f3825904a61734b8c47df90ce1a3a2fec1e704be0964b9082530bfa0e9c1d683a90fbe3ccc0218e611bf63d740949301017d1f7e0f382591d9917f637c81e704be0964b9085fd1e66398455382e71d9917f60f397210bfa00b410485bd04be09647998dfb0462208c7a085dd2e3607da2fec6f903ce097c12c972104a61f7c2c985dd1e6639847a0803f04623d847ab8dfb1ec617f416782d31d9a3d5409f81488fbf082437c85bd03ce097c12c972104a61f7c7998e61104600fc6fd85fb1d9a221c1738df88fbf08243ef85bd03ce07dc3f288871116207c3ca837907e208240f382592e423ccc7a09711046203f4a568dfa8fcb08242de85fa8fbf16f43ef971f0fc9208e1298f331cc23acc01c97248df3079c12c8f588bfb16f4016822f10460de432486470df222ac2fe482390462094456888b0df219142fe4df9903e3cfa0f3d7211e6218ec1298f4f2e1e00fc7a481e704a65c84798863b1e9e5c3c01f8f451e923d847a885bb1d6237e41048ecb21a20b9c2e685d91e9a3d2c1d686c12c3a3cfe01683ad06f64c7426283f102a200748804eb1ae423cc431d82530072367c7a685b51e9e3d14b8786c11e925c8c10482311e7e17742fb888521925244758972582364d92b91c2530072079e0f382e71d955c86131825d1e8917a62ee804f0bd15c7e40f886906f2191c2fc571d8bba17a2b8dd4790bf5397eb8d8e5f04aa3972b8dc26104ae3cc2b88d7152e22094c7a28e6104b63d6479985d32e334344766561dac3a17f2b8bc5a70cf15c5612980c4ae270e9c03f571184a63d3c062970e9ec30ba48ca4f4f9e9e099412f8f449e9f3d3c12b8f60ae1f398473482591cbd5c36020959cacd70814b35570b83625c0a8fbd67f23ed03b60768890ae130c2444c57078a1e46b2a3fd67510214d8e2a48179014e51fa8ffc7d311a21f3c42480cd0d0e47fa8a9c51109164ee49b144e591961f2c39b84e522a559ee0bc967aa6bf14549af537da6fa070a0b6c4db02d95bceb798c0eae0b0c7c9e5570381ce542ab80c54f065e225ab7fc06908ca044ab7ed0e50e4d4596199931f22c95bee1cb846508855be639d930e9d4f3a9ca7d56f78a922d92b7ac04b02b605a2b79c85110864d0ab78c1b521795bbe2ab850b0e2653c4ac2894c81b7039c06d93f91c0604ba95dd2bb0e954a560c6852125295bb69e18692add7153c5b55255a282148492a56e986125ba40c187c1223646ec408816702220d6ab74c10f021a5b9e946835a87670dcc1d95619a76a1f029c5c0a92c321e949c551af8e2646ba1afc31b06bd5b9603f8e46adc700d403f8015018106162a78184aa7b186ca9e56e18a2606cc2c556df83664462b6ec5670a9e12dc0bc91ed0e6e4f52b51c54929a94a0e9418576accf482c8d656578abe14fab18c7bd223645b4436876b09b615e2adec173066606243de8aa122da4ddc27592a6a4c30a8c930537182e602a422f9370ab0b172c39155798a7614b424d8383017210a2982c5610cde4c12a9ec51507b153d62eb9578a9cb07440e682fca63b16dcb33481ba1922ad40fb859110354a6e1e1861c8bd317a40fc52678666056498e51fb8b8e19c28f0c55d06fe109a8edc34d01f21de429c853d08aa13e40d651c7a36609e4070513d861a01b489e5177a53615e287ac34f21d3592c0f84f97813a18bc7cb50498e1a4ce27e6d17723a53ece377910881ff03fc0b44fa585a2412254fc623153e022c8744f9f89820b3243fc87f01c23e7c5cc82ab1491))))) (q (q (q (ReplayFast.packedGroup 6 0x5649c487cd23765c7c8ee967aae3f4b8422b855b0ad65c7ab90c9b51bcb01a46f2571f82f605649c487cd237603340c78f4f0e5a1ce4b2891dd13c959463e988d10f9e212434383352ca2110ab8dc49f0b055c6607e856507e20f7c2a99207015203043de8d5910195c3e39b8733144d59a622d966910d64792a6ec4d508c2115ca6e896713c5288e1b68a07266e288ab64c4a312cd59ee5f1909f13c127062ad851324c90f8e4e083e309a92f8e28991e692ef129c4b348d38e6e1a1c3b643e392ee234c1f18be313f64a14a3254f386da284499b8a26a8cb0db4a794be386ce47b488d886d23a6519439b8be2a8cb27ec50f4be38aca47b43de854f096e05e440683e1223620443e0914122da200428183310eda071c3b583550d161c743be48d387c60db41b38013004a008400d88d3126654440bc873706624cdc48c85030a9e53148f696dd0f7a1f0488d83e1100245b48a0881106261db41aa86e30d161df61848be287c70f8c3be9675123221b44ba91d312411df6399857113f6058cb2696f909fa281450895bb06620d1cb3d43e38e66153428184b70b5a16a43a287430aca05e48f6925f0f7a1f0c88d87c7100245b440687ab102221b446283df07c6474c3a596c913f6287c198876d2c9a0c541aa83570d0e10ec28a8259061a1df4a3296ff13bd5b2648789211afe15647a749c1869e27044bb81792b5624b4b3a886d23a624844ba93db123156ae2b7836d0026009439c93371e9e052c2ad81bb1db125de1b6832f2ac227d44bb9701249253ce50d9337140925de28989752e02283c90c8976a9a7470c7aac6ef21e127d68cb96750f95270626a89c113f627d47aa52338966391a7aad1ed223621b41a5908f2302286a4fac9fb09aa270428191ed223621b4b2695bb0a2a277c3fd9239128527064fd96e1138249cc50749c1940a53ccadd886b02c659348c7834b1086145429e877b13ba06b433e84612465264e18695aa92eb0db40098025298e53c4488c7130291135648885132d92264c26a89c12ac25c044ba910b13e927f62a796a093f7144cb2649f78a064542488c9f70a0e3d544fd95bb10da446c48889f523da264a488d4d313fa13544e089f72e1e4944488570f89aa27046bf81632df3143c81d56e18a1e59327aac9f723a621b488d899306da47b47aa5569a81a4602a7fc5072bc256eaa69c9f71326141ca69891129fe27ecadd886d2236593428791ed13e953fea6992731221534e26a89c1284b0cbc9244f55a66e27d2473c31b2ad1135626a89f511ce489c3778503284a264a473c4d513ea5c444fb84ff2e1e2444b7c8f552dc24b944fe88e712ea16b40128993059a05ec19a82ff108e53fc1ae94d2ae2315ac289903aae1f239c2d68025067a058c16682feadf3239c2d68025059a5be4488833d09915be626a89f52dc244cc4fb854313264b9493c89fc9eab239c26a80131ea95a3e11b968eadc313544fa88e712ea27ec2ce85ad0e36470c4fb927789fe53e24edc71b244d239e26a89f51326239c48889db13f649dc9ee89f6a4ef05e426a89f5097e0dbc2d1859d24ee27f42b794c50dde489c3929513260e2afa4edc8e71222264c26a89f50a9e1c3497291c313fa49e44fb48e7926e239c4c984d513ea153c19e964d0a2614544fb89db10ea21b488d924510a627ea49bc1af2e051356287893709a95b26b26891089ab0db499b89fb0a1e004c01284d50292531ab26c57102c640ea26ac9f70a8e0db4009802502921354936563d8a6a14bc27d51398a0a44e2742ce8504c2096c7fb4e859d260954742421b8a5a086aaefc06d2521567e1978caca6ff05649bf5525815a029c55854cdad9221b29ecc66129994f562ad8582a77b48eca19538b90f21fba0edc2d703b54d862898722917b0e5c1ba88bca69f12dc2a883df0aca443458e8c7102e64f54429526da6c2474a8ffc5d72c990a261448360a3e7188ca2e4aeb8aca0f7c4068aea9d0304046e84e739d1e39cc12a8e80887f0e5c1ba83df2bbe49b421f51f182f214241ba80a91119381e703836d266d43d6436911b178d42aeadd84db254d381e2878e069eab00940a84f3f8072020a611c6871501302630b86e0979b042c0c14ae394ce30240708c2306120c3442a85132432592c3fd8ae3179a5c045e14d7d9afa380c03e4c238a26486460fd64b2d9d306607c931498230e5c3c54c09a1ea44ca383c7072df12f8eb7592690b8258f252fc73714bd299e5f18a67183d2f8e9428be2980f0cfc875877697a34d3c8454af38152422c574d0ab0305299e6048ae901c22bcc53381b123e20c245e8910b1e7d2ffe2899174833311ac0cc4af395d2302407e91f3036d2ba660481b3036a2bcc9de8a6702b223245748bff1eaa301a574c45702e614248ee83cd0f66304488d848515d130262898c230a264714604966514ba0e9c8ae858b092630628f9d1f301c247c418687fb10a9308e6118a66a3e7299c28981b3184547c61a7832720a1444e38991ca8edf45b4421868708d61dba611c5870ab247cc6044c07a13e308c24593d918112ff622f938a97ef1174321872f10c61a1c54088b895d720e42054a65906e4e1a0cbc68723fe03340cb48418c8611dc4204a5d94ba29945fe85132cca5492532ca5d14ca53a45fb4a6594ba44cc5ff86430d660fc433b8f908333) (ReplayFast.packedGroup 6 0x1f3c45188492df6277c28a917326be1cac50989430bde11ac8af47c9829e06041f187c925ca272a3e4c14f0b2a0f8c26a8f6b0cfa1ce49728be924e6242a0f6c33d06c1053e26a83e30302165447181ed08d2141c2be886b263e23bc0a787c913ae03f41b68013004a4d8c47d8571121e4cdc386831d1266052c91382f513ba1c9419e82330605243e07e8013004a006cb26850f0a2a052c03f89411be923ee496890f11f6276e337943091df07b426a859508d2151cb4892e68f9313542ca81ed07c6060447187c913a6151c93c88ee8f9307b41f185070b2a13540c088e306da4cdc4e185430f9223be477890a93af07b426a81810b2a238c2a283df29ee11a439b856513ae141c973886d1fb2288c0bc878493af165407e84d503da0fc40c088e30e6e45cc256850708d2372c0bc9192928301a44f1493386da004c2d480210b3a4cdca18870d063a219461393390e4a0d9412881eb0dae50ec0f841ed830213542ca88e303da0f8c0c08595029e59344e580fd00260094010801b0a1e14540a5807f13be01a46f68de7063607c405f80a71b9d23b6119872483db06042ca80fd09aa004c010801b01f6248406695cb03da284c8b9807f1bca277a0f6c0cd0e6e23b20a7c4d50302165447181ed029d23b6235965083db15fc476897d02f222043de87c115424504ae581d912425b84502414f804a16b41668181002616744a0897d28ca1314281814f02f249343778933244e1c946ad81ec928313542ca8469030215fca6a48ed88d25352471ca1f08d25a8a2cac18109aa16542bf88e311ea287c0bc927d08c2119c4f289771449238e47189d70b5a009447682cd13b523b6471818111da275c19f836325ca05e42b783e30b5200842ce951306c20c6c12881f10ce62504aa8930703f6048491382fd05c608e24a0c9dd0dde53145078a0712821914ab249dd897e0dbc2d1859d244e2afc39249d7802600944eb910b0291276e2d6859d067e4b944ed82fe93af0db428784d10a564e3a476c8ed25ca4f1447949339dd23b7c16982d51dc1238e2ca83e313ae0f8c0c089cb23a621b488d885313a646041a695aa8b2b06041f184d511c6165448589cb11df593428a89b508c25a8a472c86b2a9916561f188e3030216544e548e3926623943b3818109aa004c2d480250b4615fc47186b113ba235c47781632c9a15c423386872df214540a584b31e4d277649b857f124a119ca6a48e391c60cec97d817922e62434230927c91c7235c0b191730ae205e4b7c88e301e6118499a493391ca060447689371241239647293288b2b0cd40bd85070b2a461c55087d310d6234426a88d3211e15f4a6e8a2291cb0cec0c78181037215fc9a58aa110d61f2c8aa880322360cd40bd87370ece0db41b785a30b3a0d8418a831304860b0417f82fd09ea489c0fd872b0dde239414e8121024a0f4c30e86dd0c761d543a68a1b29ba4b9a472c1fb0afe004c2d485a300361ac414986d522e6020c8d1813090bf3a147da8fa704ae39da426cbf126ed15fe2a485550a9e51920c0c51307c613540098021109a23944ba81810afe24648c281b32dbe05e4b8790bd0a5a5c643f2d3c901e515fe26a884d07c623940c083df07e2004c4ba8025029615ac2b28021096e152c3f281b3036a030446b817908be02a49038e570f7a15fc406872d1e9d1f960c0854b096e135442683df0a26159400980250042006c88c924313f654440bc87330a46217c3e39141240e303c46b84a51219060626a884d07c623944ba89dd002600940a5856b06e212fc01085a3003628442ac8be3213e42f403f81b3030203ec46b8f4f124a2434b8d873900d21f9449986871be52846289964d121d277628981b52de247142969183121d2396289964d121521361f184d506da23944ee93370ab64b8422b8a1113862134470969f095226d488689ce909b0db499b89c30a9605641ef817b28ae213439687370cfa1dd44eb4a11a266156c1b6933702f6063c2b581b51e9e1cb439c8a1101e6154ca2b4a1187be05ec2b2854b0f0a515c3e5934b11e927769a789dd002625d4012814b0042063c0c083df02f615ac1b684bf275e5c3ca738a110a825b24a2b88e301e60dd479153af82b225d40bd8513271e14ac8e192db0b061bbc33e8457109a53140794a1187e216742d48671004200940c7818102f612fcb8794e70a82515c47988ef0c863caa4eec975036a5bc4b3293a90a564e3cb8789dc917b1a1c45e49dd93ba2844512910d13c927761ef817b0aca4d2c3e587cf0f0a21245038d7b13b94d3e4e9856502f60f7c399855128ae2384b3d87cb031e4d2c8c389d7065a1ddc9d7852b139e25d4b4f934f138559ee399878512ea270aa93c6ef2321515e0ac952691cb063c1f184d50026008400d945711ca03f406680fb2cf65c6c84f807f2e415c6e5f185590a2615ac2d485ad097e009401085a30b3a427c0c0897529ce0cfc8e1872b0e361874a8081fb04a20a5ab3dc8e502f627c40ac93890dca1f2a472c013004a59ec472915d02963b62b3dc5130ab259ecb8d88e0acf7156428990bd036a25d407992ab2291515e0c7856b07c60db499b91330ab64b84a2b88e5093e03cc7a787390a9e257447a48e5937a06d4472545786da4cdc0bd84d500260094010801b2cf6515c0ac9389115a1f2ab3dc17b213e)) (q (ReplayFast.packedGroup 6 0x49b2176c46507990646a66954c822b029c08a40218026006c03f8021018226f4470914b1369053e87d82ed09a1033e0a78191019e240a0cbc1b52cc9045e0da93a8819f045c06785130ad606440a784d5131a05cc0cb89b312ea266c281854f06d25bc47a7858311ba1cb422b9457079a264484f898e86d325d44cd854f0a0612dc0b985650ab615644d58f0f13223dfc1ef945712de148c46e87c7036a53b40c68946832f033c0a78117131a4e3c4ba91c30a56266c37796f122d6237208bc0cf029e13540cb89b3022e565c4d34117ae220554289836d0026009408b88dd12ea052c4cd836726ee0cb43bb852b0b065a7c791849f131e0dd44c843678a06153c3e585ff27ae2daa08bc0cd08d60acc3df87a5022e019c034893926be263a0cbc197019e053c26a80130036269c5f196c917fe26444c789390106499c22c806d11ba12a47234197829e13540cc88dd09aa0ccc067971102aa065c1999376832f1a1c289836d06e20dbc3e787d310922344968876d09ce1cbca05845708ba118c97089f113c647142ac8e0f07a5056e2358196819f033c0ad4191819e27ec0adc14f133d054e2a88bf6819f054c067815b0322053c26a89b306ce2fc44c743678a0e116c2a2857710d6210c3e49446832313540a98369019e056c0a781910a8a0d9c34389a712ee263ca24886d01ce19f41a783df0ae6159426c964d068e473c2d1850f02e23c3c3c2899a8b470db499b899b06ea41d226cc32d053e07ecb2689390a1e44f44cd436788b6593428a9447131d06460a789371319056e0a78990819f054c0a7899102a60da44ec89e7029e13542d18a65019e2d7c4d540cf8b5216743a286710c86116c2a283df25ce4534435886d106a1014018815b131a136433e86810d0a05cc22d83df0a8a4b9c4368835080a45544358aa111aa0d9c3ba872d02b259a43a38193097212ec2e080d1019d056e42185650686056c3bb9077279a1cb40c8958289b3190c22d84d90d8e0f7c2a292e710da20d420285b7229a00c4435884317aa0e6488d86cb288e159415785fb110e207c1bd8173245a1e12532c14f134d168e0a789a70b52168c358814f13661354343857309aa116c1b6836f09b23e4c83f9083025a04ac2558eaf0a2a100cb0683d693cf053c48149d9829e240c0a9836912ee29944ec850513ce15cc2bf95e10aed29964bb89e70a8a2992472c5052686210c472436982a60da24b3c5b725e50da626a814f12ce26441b4886d1a9f446c9144967829e23720abc5451a9d054e0a9814f09aa23740ab8967131e141c5f88903019a309e0ac92d497e31454b2649678ae6053c26a83a70966259a5f4c1170d76110a4b3c3a711ba11a4009801b00d25b920abc153029e13544b38157131d0da6234836d2d0a0da24b3c49912cd055e46e854910ea21bc943850508d201a44889257133617bc95b90b482a7053c26a8013004a054c0ab89770942263c48884610822052c436911b1daa1a4c0d7890282af053c26a8013004a269c2338157131e126c488814b1e510da69d389ab266e266a0abc4d5029e054c4d3815b0a92474c435886d1086446c0ab415b8cfa1a1c96d89b282af3cdca7d4153829e141c46a857309aa004c012898d0afe24440a5899b02ae054c4d3857911324b4c435886d10de21dc18683090dde210c88d91bb103224e44b7816921da263c031815b135658244a382a906ae2844349832d02e2473c481415b88ce492c508851f02ea0da20a9c36d12ee238c0a984a1131e0c9c2308f1682af0db40ac89032c9a14544c7846102ae269c471815309420c9c78b415782b2240cb268515131e1184208886d223621ac8b68843249642d40ab815b09d623545f489b3069646044d58a110a3e0da60bb836897d31a1c7534a65abc24b9a512c5f524ad24461b68013004a143c2ae90fb12221574a6b4a238ab210a2509c1b522b928462a4818693c31bbc4eb49df8f8a214a4a0c55f06da004c012894109a10d7e196835e93bb4f0c8f649d78aaa214c3e388c5232125064a090fa92870db40098025298e53c44a0c719029124fe399856507be2992499cfdb1d5a096c807490f83624bba1f1c36d00260dc401083e28f9319f43e4945891f7095c73548f7a01240b412c906e91c7128405d96b28cf706c433d48bba98e4664a7847c9819616561a596a487c7156424e84270852199c05f418180d2243c28a89b4829f0f8c0c08595029e238c45d87c913a6151c47b84d508d24b9c4358aa111f5243e1b6836f00be01a4b2789b491f74c1c3fd8155121605ec9c448f789aa11a497388770f5a03f4009801b00fa24f40338e472b2e273c25982b10a2a045cb2680cd121522ee45d859511ee053c4718181260e03f4009801b00fe1354234890f11f522ee47b814f0b46167427a872b117624ca487c06900ce24fa45dc1810b2a1f2447188f709ea1cac91386ef01fa004c00d807f09aa11a430b84b3121e391c846894110da1ccc2a388ba9267544c30e490f81fa12cc8f589e091ef053c96d814f0ade145481d859501fa45cc1b7836d0036004c9af807d07ae17bc26a88e30cfa0554234964d121e249447b82b109b21b32487c50708d205ecb0b48e3829e16540c083e309aa272c471834527661dec29e938c91f7544c91948ef852606b2471d357124205640bd80cd0326) (q (ReplayFast.packedGroup 6 0x1c3c34f86a301f61aa2351c48b0d46121487740fb886603ea354c9f920a903ee221915d0d3e06d48c2852b0ee6470c38790750e7e2d8c00c81cd003e073c07d82968d3f14ac8e1907502821ce44e8912a888705e43b9873927b6283c50594c2888305ac0a0852b08ae1a7c22090970866033c39c8cdf1a86285c2318c071a0511060b5873908821abc696444188ae14ac84b416b82821aa4220869f0d5e141c3b9873f0e72110c4398c991956119c208886f237605ac185955503f62e2a439c0cf0e725a8c6138d31144211848758d0688871ce429e815502b206b45ac8b19184e5a8a220c0cb0cfa1ce429e8873130223c420896a310d631f464c8a871542210c221844109d2147c0c98f41163123c606788730e7e1ce429c852b08ae309c62588f1156e2b248c5846108b62a8c4b08aae9897032c613869f0a921ce429e8cab19c62d940bc87bd15423d04a408b58984f141c2a4873908ce45e464c498190e6141c2a4873922f2032c2838a8701d2309c58c487381961abc33e873f0e7214e429580cf10e6115c23d846908ea11fc6988cf713f234444b0918a90e7033c39c84112d4621ac4d48c7d1932210cb7d8c0719111aa60a087390a7a311c4c0897f20523d14583918518ce41dc53a8163035a1dec3548c0718951aa633e80cb0e7225fc4c08c370a5601a4439847b10d621dc9b188430f5a299cb7d94030226316c62980a10d52111c33692c6a0ff0284b2150778e720504623853d1e8a4f245834f45a0521ce40a08c4720ee312c83f87390a561dec33e909b18ce284c0da8f4525de318c62d96f318a5426e3bd8739213611e423093f118d5426e39c96a3186d4206436911b142141fe39c818f20520504623907f03720d8a83fc739205225fc4c094c2a0ef1ce44bf89810282301c62350298e7205041a18c4690e7152443a414186921ce40a08873069e0c948148a7520fe2c1c39c9077186d41fe29e834d1fdd40a61a48739028221cc61b834f064a40a45839077865e4172814c739028221cc1a783250e720f3462d897f1302021c635846b2052530c633502981fa15cc8348ff5a1d612ca439c739069e0c94814921d1fea0cb43bd814120521abcacb867d0e720d3c192852b217a144c2c181b708ae41fc252849f20ee42041978873186942065828aff15f62bf41cb85f5257141de5b6832f15a140a67fa832d0a7a058caf890292e22530a814c32d20ed3fd639c834f064a45820a0c739069e0c947fa90810e7e1d0429a856f2296074484d8025028241741a581bb2052436428985e50b65452e1a7908122964cac86c514ba2961ce41a783251e3a0534b03850f0e5645361a48f60a2971ce41a78325004a004c0a48f1ca28f144c8e191198b921caa86cc1bb205217248e144cf90a6133c42750818e7256d27fac34f1fea1ce419283091ed141fe39f95569feb3fd483f834f03760cb40a69607238625d4895877aa0ff0d3c39c83251e393fd61968739069e0c9439f853d02c606b47fa95731e3941de1a791cea0eb0094009836d0292535a81dd69f036d40e63f085d72ce540de021968ca0531cac28981baa01f174c9fb500d8ae6058c1a5853d034d3fd61a581631fe93fe6aeb86769feb0c14149877a9fe720044074fef82c6039c0d64f9f89863e7a7f1d66b06053f6619994e1254d3f5635c8f0e9f6f53640794fa9842e4ba27d3c4bd098657ea7d2c5b9042217742fc4fa387e24f3a7ccc3a701093a462f18e909e4f0eb47934e91898212fc2e393908a67012c082806e8a4f00f4b4544f18a6612f429388a9071913be27784f09d0f177ca4b8e79abea1a3a12fd0291d22097c7fa4e6d9cda098413282571f5139b67368e7904aa3a1a736c25904c639b27c9c2d71f493daeb22886a9c8711c47214f1b9e163b8c16b8f1a9e9f32ec1ba8cd89e8732e42388a949e6f15642ad9452821b00a4086806e9ce704fc0a54e5fac9215f2722ce731c8a3ec412b8fa29c8b098412d8ff28b87397c2e1438b87164dacac244e380d2391208ac2ab022910e627184389e4f00b4b4347bf80661efa787c55510c50bb628482ec9dd3140c9344edf8a165b12757c5bd2d713a9e130967086fb17141be4e8584b2528272ec26b21b1076e11181da8bfb18a42fe4e578a065baa6f9c0392cd937962a496949b9f0d24ab3426fa9de033a04dc26f0135372e13b9436870f15741c34d5ba9b6033a60bd4df019d2fc6067922097ab305c9cb48a188d62282532c5652b051aa635492da948711dc80649fb8a964f4a4f8c0bb2bc5186603d861893cf156c9e549d98aae566a1bec03306f916862cb85a10c0e451c38d49b39eca3db41098f428d3312645214383ac361a641f390a50ac2198c341842d07060e049b2928f2e0921362a4884c9323154c4c8851f0a3a547c90349918aa602a4205930b10761484460874a931f05649b8497782e6571a4a3c6591273081c18148dd806a4d9246ac243239920d6133825b1ff11f2601a8095296d09b613680c48f7f17149f181c28e8f01041c9842327f64dea365c5bf2109050e16f814315591a1613182651cb91a062ae961e8bf717ec3408fb7042e3f52340c211041640da2fdcfef1fc608847cc45a38ac20ca22a2c00d04a113662df946e89ab40e47548265210113463cf8798879b1abc8ed40d18112034426343698a92) (ReplayFast.packedGroup 6 0x9548054eef84b24fa22ebc5d727253bb680d905304c63f02772cf051db70b447724eada44e0bfa752c4ef0e4d39de91383029c233e4c82082d520ad37ee7768de184ba3bea6eec1430a7d374e1858fb09b0b3bc477682631db535de02096ba9ae71a849db4d11866a3c82683cd0714e60a945224d0785460aac5bd4cf799ee098c1328dd299ef38441308ddc99e73a941318e769897508c13182611d5921360ac8507109930be23f93ab211930b67b48f6705a20b4c7bc8f3529ea3b4a615c8c30f8a060a613c0fb0eed1e0e2ae850f21f518862dd878287f70ccc953871d0e3e138439785670aaa05cc89d88c7184e56f43e591550f5e3c3c31085bb04ca0fec3c14c2782e63f625f9c547270e11cc9ad47a181f64e3a0b5c4770c8605aa3bfc0a724c1036606c877f0f412d860d891328e631cc45f9874a898f144c93740618306061c0b3802902ee05d40338061098d205e1ab880f102e45b45b090aa86a749741a94c0d85a20b4c7ee4c07a10e44025f4cbe9180e405c1688fb8980f0b5c1698fae97d3407c7d882d520212ade0b1834726412abe5f68724944315549384a1ba9e2252c8e54a178922490a35ad0b1181d0b8e17195468c9b1ad432649f98b7a00c41bc49ab8d6a4c32478c8f1021204446f048f19bf6041c75942278b72089c84247e98b2e36123e7c51507a51dce06793850d6109d62e9827521a117b612c81051d0a1fa415c43858a925a4c0c1416b8a3e148495d840a828305e443040fb82820d0c39f853d0ef603ec0b188ef2aa903ee0a0834313564e7c06789810ef60e142f687730f9e03ec0b58179180e1a8c34f84fd260e23c44fc8b4b175e0c2c6fc49f999e65a8a3b9c1410ee626ac0a0939f019e0d0c3bd86ab236e0e140b580fb029a05e42aa818713f21f1c37795b693f3061c88d87251e223bfc43685cd0c22474c775821d16f1260639f8980935705041a194e4934f200418b49a39eca0d74816498f8622412a4c6c1790aaa56cc8784973810a2e7c71f496f8a1650124b5d6b51ecd258682e9435208923c62818f7e90e700cc06447cfaa26050238dc00b264d1b361858c0c8d5353d481c41418d9a144c39581410d5225c44b9852b0d9a05ac0bc93db188210e48a646cd8d52050438d8c428d5317b407d816b02f2050444086a90f8245040ec93c50a5610e466a46a9828205ac07d8739064a17b4354852b02f21b3438d887302f222043de8aa10e7e1d042d985550a7a14e43968d731aee3b4c724880d2ae62c94559815903260cb45b182071eee0c1421d953519991c6e07d93c502d51b364e590750a0e3dfc4e146a983a2073cb038eef1da63c0c18881bb06963c4a2f6c0fb02d617560bc88810f8e2314a694575abba19c21b3c00d2611066e2d985ed060905ae0a0816b131a1cfc4c4819b18f6448c39c832521d61cac3928c710a1e144c377871b18ee053463c85d51e323c541d490b482d7066c07d853d0ade0d9ca8989a7134615d465286a9162e0d143bd90eb02d6321c64f86f7216a11ec7a08a848d5305cc4d189a70ade141c5598f7f065a327c0b5877a8aeb066ca8989a3134e03ec8c28b1715660cb4a6144398a1e25821b3c19b2a2630d20cdc1410e7e14ac2ba8c2912d625bc0cd8af7068a1dec1b3850f11e10d9e2ba81411852066c57b91851866474c43888a3068a1dec33e86b31862053489b8ed90dde06bc535847f1e520d9c1588b6d079a4d7c2594367a5ba1b320cdc1410aea30a407d85550a5605cc35485132de229ac0ac819b135630c49cf8367271230ba0cdc52b02b2160c0b9872d033630b4915939f185d066e8c387cf0f5621243e5815908ae125c9378c2b185e1424034819b019a10e45f4898e8d5315d44b7896b028230a482a86a8935725bc4b5852b0a1e258439f832d13032d8c3bd46a98aea30cc0b9911d186115d60a080fb0d5215d40b98ab311020cb43e0914103b231dc287898d13121cfc295877b11e325845b145758ee61aa40b980fb0aea4eb44ce45758aea4e7c067457591e21aa407d93c102e60cfc3bd85550ade43ac0b58c831f1615d2478c0fb0d5205cc2aa889711020cb43e0877b228207644fc46a98d5223c44d58981133a461447f49ab933e4614481498191e21aa44c08b15068a1dec4d580fa93f33274895910893571cb42b790eb02d6321464e850922a126063b988f18d5205045858c79069a23c24b0c4410e1e1c8a478c141131a2624a6146a982821aa48068b0a8d5314f44788e4901f614ac1b486ef0dee1aa4b039707132d1aa607d81af06d21bdc37783450ef615cc359853d22120534079847f0d523ca42239227035923c607d85550e5a49b48a786ef22122c4a439c53d03760d2c8e74773867e539439f87392386530c8a389750e351aa60678ff51e510e1628786ab019e1cfc29e852b0ade2d8c458838523591a8e88c87268d3f13d488c92268883172c2e490fa81f703ecac7416b8a7a14ac28791090e56178c45840fb8e7205ac07d8ca70e7226a44d58773298503ee0b5873901f6050466f84410e72285c50d81790cfa1cfc396939f16c634b42218d1d070e34e4281925b298a1f043779287180e1c9c68184f50e4a4c1c2f792591771110e0bc855314ca1ef45b243858b2e14d4295940521f6005c09d838526e903ee22188c90e7e1ce429590752386)))) (q (q (ReplayFast.packedGroup 6 0x2bdc0b9822482a30c7c293830b063e026c10681b5035e36c40a8425b863e38446258d911b263b92106cf29043a082c10f8fe91c663c4402a950282a32f7c57293c12c962f7204dd2e5063e0c7404d817902a208345e98b7f04b60a8c5848a77036a31a4112c50702b228443e091bb02d208a4923420d82a2026c0bc92e5063e08942a2820d036a06bc5dd96ed15c1083642a8a55041a0aac5df85a32c9645cc5da8ba5010a531403482d71bd1168e7708e5504c603143318f0c8a8b089418f834f0992134c0f844c983a63c52112c31d2c960532106ca55014e21520a8c09b25ca0c7c18e820d099215142d18a55014e089442f8983007a592c0a8498393062ab476e8ef505ae3bf24c1cedd1dea0b44779485f803a003c05f45a3863e149e293854590aa3eec80c90211dfe0b9476d44c9836a06bc2a284c915e915160bc85272c96053477a8edd05ae592ca628bb48a4f074c6e944c9984221541c1c15928b508967378e8f05a20b5c7468e9705ca394a106c09b063a4b9418f8bd304b62c245bf83830ab606d453b80670992427c0428e211c1208341128e151c4e081c2898be32df913265bf8a7700ce2f4c05380c518aa37545fe80852b4a31721c1c31d01364b949428c68862342048e9425b930626140d781b314ee31a49b1845708d211fc23a847b18ba31b462a83831899026e18e809b2c960534775409b863e0d3c87485450e6e0d7418e83110eb2026c12d84c915a20cd429382551b4a369c6038ef88a4f0c740bc90f701421d543ac835d062a366c6cc8805180e1f14aa781890a9e2dda12dc311013643dc3a98759063e096c10e8255043e36546cd8d8b1c39096e188809b1b5a3bfc3ac831d0a4e301a04dc3110ea61d6418f809b0b46391410e8ffd04b63a622d1c5a30ea336ac6d68f968b4708741308d5f1aba3e5a04dc7530eaa1d642a2835d063e0c742648ad1066a217c04e809b1d4913260d781b3148a2de49b1847508fe2dcc3318b7a8623151418f831d09921d4419a8f450622263c56881af036629145bc936308ae11d42348b7316ea168c963498f843a20d681e875784ce3a62188c54509921d447a28335063e0c743ab883504460c440938e2a86231d4418f831d018a487c39d873d21f2263c05f801d059a3c1c1888ffc931f00f401a8dea906b2b440d781b3018a29145bc9363243e11fc234847b0a722dec5ba848d16e11d5e10e8ad1035e06cc0628d07148a2de49b18d7308d22dd23a8c35d063e0c743a8921f0eae33dc8da8ef904c63c7a3abceef04ce40ba3a8c35d063e1cf43a882611ac633cc04a967c8ea340bc133825d19ee43e47fb44c98a8a0d7418f831d0eae1d447a28835058213245f4898f1b0608741118da5205e38941338cf71b17049c9184d838dde2b448a4870b16ed33de6798e92931f063c0d7898f043a0834111902f1fc23894133805500fa00d474944c9858205e4377831d066a33dc1ae84c899ef5314b258b00931f13245684835863a0c7c7a287510eae151439b835d131e3e840a18aad002e00740078d83066a20d410e8ad1035e06cca3a8a45017e2de467b811126c520d6556800f003a3d146c688351bc2362a6c6c09d1b5a37726c5ce7f017e06bc0938ad10446386a6c1cbe91bba02746b1902f04ba3fda6b1c2631de12fa66e382631b4d263e1728be88a8b1cdc7068e510a8a1d54172898f1e8a0b445f4cf07048605e418b88050f8a060c13082672029263e706854505ca1d543a887571ca20d7418f8be9284636446c98fbf210e263c78c956e97d33bb46c58d8c8a8b15147dd8e0d063a2fa42af814c97d315147068e511b620c746c1875b0e761cf4ab98be905a63ef4783826521f239c25f4cfab21f239ea2a2ce0d1ca236c418e82d71b9a36cc2a2826304c22fa46c785271ac52fa618f85610eb23eac7558095220115166d9831f063a2fa46d49573027e169c6c787590abe3eac2a281509b1f363c3ad4db3863a1cec6d9957304c62fa26c7c31f0ea63e5c6038e889b0739446d8831d1b06364c73e4d839b1e3e7c1698d829cfb1d4c7288e0d063e3e5c6038e119cfa3eec12b8fac980f1d4c18f8c069b670c7439d87532ae63842603d0d5180e3c642124db1863e36c47e290211b66095478290011dcb1d643a98f969ca3383418f831d10aa3944784905b1f8a408416a821f208638cc09f8ee49e13303476d8fbb1f7e08a409f8e131dcb00dc0a44edb85ae087481f4e51863e3942706c31f1e5e3834728c34f1f2538367068f2f0eaa39449ef8eea9bbb3e7c6ee4e0d9e5e1d543a887570e6e0d7418f831d069e3de47848ee51db62ab400e800f017e06bc0938f931c1a57447c54e0d83a63ed41148e0c9f271c2c0f84f09863a0c7c79787570ea21d547bc8f931e12215477f821d045236446c992311c253c267c9831d063e3cbc3ab87510eaa3de477582d11bf6361404a80bf001e2ab47844dfb848609546fd4f93866a0c7418f8f2f0eae1d443aa8f79035e0c2c7c5c1790dde53143858ad89ef33f147a288551fca36c48108db3043e2ab48438e33001e049c05f4f459e0a4082797cf2f1e833c4416b8eea9e530c2c7e24eef84c209947e84d8d9dca3ca47da8d8d1fa209947778cf3013a025478c853e9e530b448098263208d3c66a1381af02793c561858ee09e0b41641318fc49de3) (q (ReplayFast.packedGroup 6 0x158460b92190e0e1c3427a9519116920f633386990c2e239c05e883c9abb198ca1848f9856654a447c4d1b8d161882329c6532d8d345e05e953a998318a413e49f191c61f844f8499988aa033a4cac0bd2bd11dfe4cd877f18ee265c28385730352265465095bb10ee20644cc8163068e473c3fd830302fa05fc5c28205004e0c341ad82af05420ab464f8bdd01e612846608667262d2666283877f0352265465095bb10da446c3498b12932b2654589816323a621dc40c89991862265c4cd85610e0e1c3445a8c9f18ee1fec5d3c993170922d645a87249333474c436911b18ee15242b983091f9a0cb45d38186932b31dc9289569194523be9808b008eff06a46758ca11a2e265419e816306061dfc4778ca28eff0cf40b182ff05920c0c4cd89970a0e1cbcadd886d10ee45543d689370ff6081410380f3170a019c3bf8c9f11d211fc1588bdd185e046418d80cb0142345444885b303c64bfa3bfd1732a02320c5ee847b0efd265668b8ceb194230c44cc89950a0e1524add886d10de446c8dd8881030605c48c181af01e6029c3fd8b851a330c2c0304d1799d6343e6878b129a2b196c126827e9a1f05cc9d68ca099d733ac19e924519d605349018d0d81363c72675d6ed162533060738955191b02cc93549638ef61ddc35586a50e7e258a627d5c70a4223a2601c41b05012e9e0b881a6966f238c33389f10d3233ba4f5c9eb068b0d1461349ef814e060a4f5cc27065a32845598b1292ef0cf44bb41a9991a06a49428d1492ef026c1b048ef8eee4b6c29e88ee92c72da455744e592c6309a0d4c1a909ca33021bed1f5102646ec0348166835325dc59b81b303524b2c2c441a986fa25dc59b81b3068206a407380f9095e14945eb437d92ee2cdc1be947901e50df64bb8b371a1e34641be81b319823574acb8d1a86fb4a7467580fd2af601a41048e052dc64bc47358f81014e0df479e8039264a5ab24bbc97701e6139466081b506c60cb46878ab31a3125de6878d1902e625dc5598881065a1ef46138aa11a364d2c646497792ee13946608d0f13d6345c07e8d19180619dc06286450556029c74a49eb86364e0a4bbcd651a1a12442728d7319d6425c294944f02e6150450b851300d214244f789eb0d424bac9df86dd0196185c84c92cd174e1f2c18587272236313c381897727b207c26b9cd651a1a1a848a94d659aca45cc6754d6582b214242328069266617bc6b1c5130e55343e2728cc113db1d5489949e9a1260fea272c4e513d2346a272c9ed09ca34624f6d1c92cc2313a4f4c9ef13d65b3240bc3330e5e598c184881322b646ec26d924689cb323419889e913da1bec68a84e501e6205c15982ad1a2e2ffc5d344e593da27a437d8d150e6e5c2c59b911509ca05ec18688032cf20c545d3867d04862ffc0fd829b1a2e03ac3438d0c902f205c1998d0f166d205e6469165166e205c6ae8d148df71cbc2a38507227e56ec8b7886b10da21dc38e871f22da455440c876d10c60d542dd861f0df535766ae8d5fae1603ca6aec72f191a0cc43fd8ba7055a0c34033835722b6204c27584db2545343e3fd8ba7061a019cb734d0785f659aa0a7ccf5029d33de343872f0aa2190c1ef8a81107222e4ac84cf3866a234a512c50900da28923d4c06906121ea408c401f8022007c18d80be86fb4df41be4c0d807e5a325fed11f0eb9039607283e717f91c563a8871485ab0b548218fbf05ae413216acc0d1f8a0b5482d4c07aa9646543ae4bfd801600540634be9a1a64ba232ec3710cb92f0e81687538ea640225bdc9830531088e1118fc51f7608a47094223844638cc10e8e2a8447088c9c04b7581aa1e8c3fb4b73a0125634816444d86de0dc422680ce892b0dbc1b880cf092a4d02522c09521ee59f43b0498f812a09424c2c6dd0bc61b82382c55f0e761c143af465d86de197406749838d42033ca5d42ef8022008c0a582ee926705cc0ac929703091f9e00f94b48eb31594ac446518e1a19423abd3290eab026c9c1475384ae3a8a12fc25f0ea61d5412b8ea08eab401c3a9c26504b23a0a3a8c01d001e031a106c20d1db915160a696070a891a1625e96568b5f16bc01382cb0dd9197624a844e8b4742c40c64545a51e1972293d0c92945135e26b86851e76098473444d79e66343c730425b8136480a112ce6d0a8905462af84d681e34e6487d409b81e20c7c18e809b03d22b3c392413d866a3b2a078c31f01360d740fd85f30fce39da04dc31f069e43a404d835d063e07ec11280f101360d7418f8c4b0eb21d543a9825b02a204f2112c239044a049c01a90fc8893095412c8fda827b09541308e8a81e30d7429385a31b561d4c3ac809b25ca0c7c3a8823b04720a5c14c82250b8e1b442f186290cea1ac422380f9089203c49028429027a134ca26475183f6026a2d1c5270ea61d6418f875082a355b404c81cf04760a7c74881508a4f40f429387571f751516499854504ce35922a2ce6f04ba39fa293c5271f763ff412e903c844b08e411282968a4f149ca14809b06ba04748564527863e43e42d3809b06ba0c7442f82cd0be5089609388dc841b361412c8ee682a31d6c7cb862f2916550a04dc31f063a026c0a8885516da592c0a68eff1e5e3bac3aa82631e5505460a8831d2c96053477f415181360c740a8831f178650bc0da81af1866) (ReplayFast.packedGroup 6 0x4e1c49189252d9a2d4a675d1ed18af2c5448188ff2d99115645c874a87c705cc2a785032e02061ca6287c10dde46ec8a09247181e0c348e18b8721da32121d0c4ff2cbe21b488d83a108b647b427f965f10da446c9e08b171632190c9168e5e874313fcb2f886d223647b427f965f10da446c1a7857303760e843498b10874313fc35780eb0eea0e8429c845708a10e8607595090d5e597c4379287069e0d243ba872d0a721d0407d845509e613e41b7839507420e8ca8c82ff16d20b1c39485ef07c60c9c7b743e39ff604bc02f83b7190e0f8c6444bd787e2515259bc49d08e24ef2532d03b17ad29862358c56948703e49fe90a0873f058c7f780e7073e55e444840ab948654840554a398aaa313a02dc05b141f39242c0c53d231d016e1a58163092e16048c793b10a7a016cb1e4a0ba4265712503c47308da33f24f6d41304f5213e8e8884e86cb122c2c5401f803e27b41b249a788be299200fc365003e01ae0d99202803f0d9400f81a923861bbc4d3917317fe065c0798b9f010a02a46ef80c500d62ecc1118273270501ae054898d140e320c5c2849100d5269e00f81a90aa6269c5058ca112ba2d3a505c36523861bbc4c8801f0352282c07980a9131a218464f4a0b86ca27ae0da9328934f0d94289899113d6269c5078a0b1a824e6c3d049a786ca470c377801f035243c446187c5240e269c07949eb86ca144c4cb899b19464e6c4f549a786ca007c0da89a729da2fe2503cb131d6232524d3c1a90cee28e47c8499182e605e4589497781d6027414e43b586160ed24b9c2ab1d2923b63218477132120f62f7944a8fcb455488d929486cb20f41b28ceb107a0d948e9886d2236007c0d48ca111da220457981710fc923b641e8d0f06c922a64bb9202907b4a141b247558a5214e43af43658eae34e464e8a051402007c0d487551a6e365469d8365029a3c74476889b1b4d0d96399817906ca269a3aac73302f2007c0d493871172230c55087c5240e03cc49b8b4b2696575469d8d6518291a660dc8f7a899355442f9951d04960b1c9f9449d82f206321f1c6431cbd0d9619e95012baa305200fc36529d21d5400f836503662c4c0ac8173036a03cc65088810f7a131c550938919290d961f8877f193a007e00f94e9003e13240da81b301e62f8c2ac8b4d0a26427c26390970e5633f469384570bde4dfa00fc49d06ca007c0d780f307e21dfc2648d3707c63054333869919f601a424e8e3f010a20f43ff43e3893a0fc43bf84c91a6e0f8c69c8d5d0ffd0f8e07980a7178e1f1c46290f10dde45cc99c8972803f12741f8877f003e34ec2648d37169606e43ab8b371a720f8c60a449da6520fc43bf801f1a76132469b88ed01360d7418d8d39182a15541f18b4b035e03cc6c187c7118a43c4377917326723ab45d7808505b6088a1f1c5550e6e05e419a934b263e1f2c3de88b9100645fa00fc4c914c253a49c1909f06ba06d400f8a070b49007e0da835d213e156424e83e30eee1dec29c873f01f61a5c68886530022007c4544d118dc2109c6bb842c94c30fc43bf84c92a2634da476c09b029a23b462f44c9869e13246c58da51b5253a404d835d03e20c6c0a685592de203cca7481b3098e427c5308d110baa2d3a530c0cf1a0234ac1768a609b53362c2ac84c90d66427c26394e92de2033c1ae85a49b4b362c2ac84c90d66427c26394e92de2033c1ae8da50b4b144ca619147003216940e6801103961cac30e807f047136960bc809b06ba06d40d98d7301e60aac4ed9031169e0cd46a04d9991d256c4a604d8b87e21dfc6c58d991a7636946d3d2031695369619a833b1ef9366619f83629b170fc43bf84c91b3230540bc86b3013634e4399855511d2276c45c88c301e62a843e281af16964d2c6c58d3a9b330c6c0a6831b1b321e8469d4d99863e0c6c62f88ed1a72281444d8b4b02c60cf48c193e50356441c17f83030a7a050c16680590b5e366449b80f29b3315540bc86cd13ae3b445d782d703be3b22476cd3906ba275c78886ef1e820c2c5d788ed1ced26560c1923b0231132626494e9069e26540f884c9036a03cc155902c94c32454a618b50899326541f8877f0991276e2aa88e923f2571a264cc150d66132469d833f25ca34e43bb8c270c8a1d0483796c30ce51326a9c8737182a13240d78b4b263e22e447487571a71132639b8c1501e606e4053833d03061f1c46288e91a721fec9228f4b175e05342648c5e932b35943ff83f10efe276c4ca8d991a7634e4a9c81af134f226c5a549958ffe276c07989950ab2144c84f84c72386425c85e872b0dde115c0d985ef13ae2d3c67f937f1a5126563ff89db1ae653b41f8877f13b634e40bc81b902c60cf417f830305820b1c530814b10a626543de8243134d298669c80f314c20bd40f181dd175e0ac403394b91c452986160855502f21bbc8ff90f11172230c40087c5062e29840c44d998ab25bc26b2c33f1ac91bee19886fa9b2b0cfc2724d939fe60c4a153c0a7054e56626c8c2050ef258dc14396be9b1f03ec9dd4d8d817a53f2179c3491b1a53f406e82ff05e6078c8594d8d86924624a7e8133025e373c179849b1e7d362e1a1877b184e1ddc9cf86a50d5653942958539019e1dcc5b496c30e4a172c9a64d8382f2571a3bfd2850efd35ce39b87331a813596a808c2691cf))) (q (ReplayFast.packedGroup 6 0x200440685f106293736b808b5d0ff62f041868f569b5b00246d4854f195e1b24b508b8b0ff62c626d4c54f159a2a1cb5091ed066228fc88d87fb102254ac1ab424f849e144c6a9d2ab0af5330639787bd0f8e37321c0c7170701321e943967e870310ac2168381262130aeae995a49453121491b4807829a0acc77f457b8a9e15ea364c30d00ce4a348fa46a5814e30ac474457ba98a495472b424f8012153c1278dc70af632ac6a1836ba3da0cc439b9630849f035c1a781c1001256d41b5824f100e423c436886f2236455494391bb255e1bbc39287270bde14548f68a85190e01a423d9654849f0d3c0e0824f1ef63db42a7830d2d423b6417582dd244e517c17f8a290d4a2b6a1b5c34f03823dec7b68dad061a3b6437782dd244e1c9ca2f851514aa55ec5d2424f82c60d3c0e08f7b1db2072616e9156838f2d6c9e08d4481af035c12781c90d9205e48f683310e6e5b74a6287bd0f82446c1b5880122da450440883150626071c5fbc6270dc6140c2a7876b06aa1df638f877c8d93035c12781c90a9e5c2cb508b1883931cbc2b3854f096e140c5b586f10d9205e48f683312dba374c92f87bd22361f1c267836b100245b440888c503920c5495383571e1e1cc412c871f07ee1882364c54f2d421b24b858b168d93153cb5085132e1633043218bf710c62c4445c88c301d645b43dc88590d92303c33e90a3161933062a785130e5e5a84b858b0f0ab2127c66087c10f8e45044628ee91e1e23a41b9863b2b7e2b92660c54f2d422c3c2818b6b0dde1ca40c180a1198222e4461916d0f7221647748373085610a431d86c907ce483a364c72f0a9e1db498c84eb242a0d443644cc1830602842a796a1161e1cbc47e890113ee2bdc2628f0f11d218ec572842b06e65134774951d10b62b4c3c6830d00c1093e06b8009049e32bcb80970b16b9093e06b85130012153c25b824f195a554c0bc970123da140c5ad87bd0f8e497c3b881b1118a34cc8e2874b0aca5564690424f81ae00246a941ffaa3a01d40ee81fb05920b1c0ff93f527e6093c660829a9aa7153c2818d532e021ccc8f6925f0f8e0dcc4629623270e1d2c31d970b15ea2cfc24f95be9aa7140ca7c8c3905b3140c2a7834f2e162c6c0b9967702b2061c19687c12376491c0b4830d06a2017ca4981fb2a3a0b641938ef681af03f46d480d70af632ac6a98d428af715ec84793c110da446c8f68b191bc30d3c6eac92d142115ee653970123da0cc45aa911b10221fec1ab82af1771035e06b88070af6423c436911b01fa0d3c6a98a11162e24b60b88ddc900f32944968331100e133a06bc72f01fa153c1a7850322a25a846e98dd5211e21b488d85ff22aa28440c18ee91e1e23a40b8851f02ee00c43219445015e1e643cf80d71bba06ec58880eb1d7137761a391ce9ba71cbc6e94dd5962a30cc0b183470ff60bfc5c3830d20a20b747884dd3a3da0cc43de87c70e8237368b688c51faa1db26d4c0091b5236ca6e3ccaf13ba351a6d9ccad13ba35126d8cc8b2676324a6d6d13713ae32a26d4c009069e36a40dd95b51ef60c9c7b282af1b5a2b84b808b8c9b5b1314a8e80751db239cc0a5815f28bd36a61a387fb1fde05c46d4851502e236ae89687269b5344746d3cca91a0a48e45dd4da58e4e43943954d2782e6140c6934bfba24e303a5b5cbfb16d536561578efe9b27190c0304a0b941623a26c5c0fb24fd35de1cb8459108647a22c0c5610b020c8c3af4d659b260d5a38bc66d290d19a638b8669243d1e2e1cb84590f15357682e835120a1349ea10919d24b528e688d9155147134462ac8d0f890a4b1a67ec34b299d33ae01a96b10181315e13d957f04fd0026acb800896c713145fc4b438e4a18043059123236e4c3a54ec503298a395c0bc85ff162a2c6443695ba941f0efcb3548f98d5e033c5b146a5865a23e22b7c56f0d4a0a4c5b18b69035a1ca429b860f2cd507fe5f696d90e5207fc5b44741a8fe0d5a004c3e3001112ce289816306965934af894c2801300241a781c10692309c3bb877b0a5614e43a086ab0d5e5394067877321d62da4b61869f09661c9417f85cb1ede109c16e8a9d1da924b65a99701194924a60e08a0e9183326464496f319211606337921e8013160400440e981d258a2364c5030e964d1446086ef11464ab4364492588c628922c0c34b0b023fba1d0cb87190a0c34aef400996be0e840044923879e37ca004c3e300110bce24f8df680130d3c0dd84c5001205341928ed28013248c0048b5323a621b488d91ed162d0026491850301fa153c17991d310d621b44378843223617fc8aa91bb23da3ba45878b1911fa24041b98377245a2c440c381830e9623a4233851f02ea05dc05080310c7610ac057849b0f3a2c3400496f525e90bce1a494e5069e06ec281854f096e2d544908c57167247b40bc925f0e66275c1bb87bd0f8e0dcc3778b43100223142b296230e962034577863b07ba02eca7e82f3085e5b4429593c692474f049ee834f0376248c262814d1d9605640b9854f030e1f048dd921506a23b32491d70102b205cc281854f194e59dc1a481870f8246ec90a8169061a0d4402f8b8703f60b6476643e386921dec35780cf29ca530a1d0cb5f07420f8c67587c10f8e45044628e57181e1bbc4918b55166624a449693610692183c7b0492398ae) (q (ReplayFast.packedGroup 6 0x24b808caf0dc64f042f882d903a50d4e00480a301ae1ad41a984cf0a262f8c8b992ab0ca1133e281854f153a193c377908f258a21b488d91ed161a2b4c036830d22ed0d4e28180090146035c35a86b30a9e082430b8bff153a1bbc962872909ea517c16084cf211e21ac436886f1086446c2ff9155250e47b4934890111fa2c6458683730de2218c99d8187030618ec587851f014210acae78487145e2c4403494fb0c3e0d4a267cb55099e2c5235acb1b16ba05e48f68503298a446c377886d258a56ec59a85f124722ffc57046519cae450445f92af16662b7c89e8b3c8c9f0d3c0dd84c516aa2b6c2bd830d1da21bbca1c92c5165e50f40368dfc8c7b02a410f45c1acd603e484843ff93060dc431e80ce87db02b455543e184ce398a1a9d1390d16259c917427388ca0e5c97a96fb2b420f8468d40d78146035c13992e10922144c2ad929328f22f8c2b884c52392058c5ff814d010a0fcc3778e5710b61f1c8f68353245229ec89e8a4686a70fb41a943f3819e488c391860b0dae1d6c29a928f00322fc21f6cc81170601a41568dea86a72a6c53e9239149509ce05180d728f2028c5f1851300122ffc0e991732556395c42d91410f8e22fc8f692af1922322489e8b8a83a72ffc5f1851303a6069437794c502f22a241a98c9283a709cc0e983a1a5560d4e05496811cad09ce1a98c92843f1ad40c141d3954a44f452a41a58a264b0a06bc0a30012035c1a781a50716423a0c8c503098a06440a681d30dde395ca62885b0bfe05e43c6886d1872324c6d8954d0612185428a8c9b02ce017c4a841d38a06153c1a79339258a36c40bc91ed24be0d4c88d933b10da31345d2857706123c041ff83fd03a619943ae8e591df609cc10f8ee683a70c8c3da8f4b03a63b8a0c8c5030a9e13141a7870d10ca486499c8707258a13cc3da86512a321c943058db102f247b492f911b13e621b42d9857708ae0fb41a9933b032233e21a9cbab247233c2030c54f098a0d3c1f888e70cc605341a9832304a60e843778e57298a42d442d817908ae1e343e389b1135a30e4184806118122e321d0c6630ac2140c2a7922526724b1429c83a123da497c88d837310da296c21343a18a9e2e34645830d00da059c3d991bb223617fc43781831dd221d405083732b9e2a220d2c34f074206942e082a1098a053432786650a06153c1a792c52672286445a96dd24be0fdc1f983f91dae3c9472c812b038122d6642913d170d193e1a783231e39069615084c5029a0d3c1a98323034a1706377892d29890696129834f06a6198c2b083f102c61d14359854f244a4b1429c853d116a1f048a08e571dd20dcc2e088e3085e070413980bd1dae06947648ecd264a193c6f38893043e18e4a3748b5a44a1cec60b856116ca267445a43538cc645a43ae8ed30a721bbc0e08e5723fa216c0508fe68543153c1a7870d10ca4ce447392c50f6a28543e09141143202b46078c85174205e4198830d05420d4a50ccc8f19da48e45d44a1596ca060c0568c8e900b185428a8bc4874332a40bc94c50dde4b1499c8da686d70284ae740d781ae423c436911b1bc1035e00480a306d60e846538a19142a035a1d0c54f0af61bbc9628163069e37741a387fb02e20bfc16083a1099f0cc4267436b9b8e0d3c281836b2b760e2e436911b1ba90dae6548179298a1bbc96287fb1b4d0c561a78ddc854f0b0440341c788ee50ca051c0a3038e4b8422b91330ab6144c1538009098a0d3c1b5814d100a06dc532831505e6124c0968df507163c8c4fe8b3116762d141d68c10900b13140a68b61100a0d1c3fd8f2106622a1452fcc351712246e184923c900b2d842a78c6d159632b40bc86cd0ff62efa1b5c0a32392071a18acb5b1a4e31b20e3c2a701461d14004854f100a071c48d836b062920164028db2923732949e08b16900b0d3c1a381631bba0bfc0b882c112361cdc1988313100a247e3e291ec92374474652480782f21cdc1988d648a432d9458d40d98a3e14840bb8175288a0362153c2a70146246c8e484c5100d246e15380fd05660d3c0e08f64860f2e341838c388efb0d1c17f8303058e0814076467f96120c1c57042a781460a9c00491330ab6144c262834f0cfe06dc53282f323920e2c0a68f230efa23560bc8daa8efb153c37196a10ed72c341ba8b0e8dc72c6c6938c388cff13145b091c90ff60d1c0a68f210cfe47b4198911b14aa20444c9467f9b2a291a153c2a701461d14004854f062a423c9e0913710da21dc377911b0bfe20648f68a11245a060c7748993163628bc28f80a106e62b4ca2290ed16222c34127933b161d0c5628180090a9e17c4b508b15123e246c0bc91ed2dba0cc439b94c50f7a1f0488d880122da45044088313062a1dac1aa86e30c4e1df22f8cb572e0232a21f7c32107dd0a9e2a7834f054e1fec6ee8171030e446c408886d1326423c52742a78012153c1a780e70ff60d1c6ee8171030e1ef488d880122da2044436908f13262eec5c383310e6e1db446a8314849f15848d440d782f247b4b6e83310e6e53143de87c1223620048b6914110220c545fb83128147028c06b824f159200246558d4906625c048f68b59223620443fd8357055a2ef2051c24f01ae00242a784b71b520acc6d681791b9a159c198873714be56641ab82a70cfe1a1c05480a3101e) (ReplayFast.packedGroup 6 0xd3c192831106b50df625e8d7c86b732ac3648b8a862735243648bc0859b19445668a870e6e0cc43fd8a53061a1d6a162c475054e25d42ab84bd0a2615c4162800f05990c1637791a4859b19444ba8513069e1fec16e8325068e0b34182831186624172182ca5f068e058c2ab82b30622204488d915514724abc37791cb29e225bca03804521220c143648183050a41fc42a431193260d6c1848b6c859b15541668179062651fc188431398da1b345df43118566264c1ad830916fd0b3665686c917190b1623a89750aae12f42898571058a003e5f1920106fa058c1a382dd087259ac50d83050e020b94166800f24810b16328819b02c61fec1a382c506220cc49ca8801109d0c463978555148e236446d8a85061a264c50588111026446c8aa91bb1b263c3a16ec163068e57c43898311028e472a162ca8915962954a3f8992854f00240cd847501e60b74650834f054e0c940a684b3068e35041988f12854f32840bc8a0d1412144c16782a717c6021c0d4837d1a8235cc2a980a9240e34a419887bd0f860f7c22f8801134e028c41d840708160c4c344868b097212ec2de82c4854f328469e82b30966058c1a38d41054e0bfa16ec009033611d416e85130ae20d3c043837d02c62ffc1a384cf064a1972371cca318ca22d45da465d81e6417481682ad176a0cc45c244cf97fe144c8b9872705fe0c0c5cf808505be3554b35437d892203e49dc92ea85bb0d3c16e8325029a00240cd80f308ea12cc0b187fb068e0df42678a43173e02146f644cf81e6133c630891b1761133e0a680f310821b8c0d4865d099e125c78b44cf973e021464183311c690df669f8c6506120df216ec4750a260b740b187fb068e0c0c52182071b490b76004819b01e611d4289880f02c61fec1a382ff06060b04267880705b9133e64f84cf1761201e42082b30352201c24b8c95170a11ac186901c85bb15c4b358b9f010a35546ab8d5105ba0d446b5480f8012066c23a84b30ff634fc5da9563061a40823bcca210f651b8eb748a608cbb01a415996e70d920c243bc456f80ce01a45ff8ba489071554636886118a90df6b7485550a26218415986c923ea06a41be96e7176a203c40888150ab2340402f861b1086446c3d588a30906125c1ec8881030634ac1ca851f25ed11d623a819b00121b8c2b7850f069e07040b1834727ca149432e46e3a21615ba2e0c5c11559160628787132ccd15be1a780f30ade1dfc4968bd0899f0ab440344758336002423a86e3099d0c5618a8580899f03cc93984cf1a76328c0bc8bd0916b05e43664475833611d41a781c1221656d2405cf9b0e5111d60cd800901e622d42678d3b1a82328c054847521ea47920b5c77f01521524845886d2236202c0c48ca102d6327a45ac34f033624a2430c0a902d621820cdd70b0335111619885490e6e58c45b2419b801211140cd46ab8a1e4862222c4450d56442c22248ad8a1e12f48768fe2900757bc3ad44458ade15248e9886d223611123bcc7fb16ed1d6e8ad929906a915be64e817906621cdc0b183470ff60bfc5d782c1061a0c4c401856e8b2b25342208728869b12f4aee90c683375c2c004834d03361654371c4d3266e01141a7910b2a0a37720cdc34d0012066c2ca86ab869e058c28780e7068e3774848852d0cbb501455682fe8b2b34ec9428ca28337066c1a68de50b2a002432e87130a1e0d3c39492c50c16485c4a6465d9a763fc46514595833637941a6834f0b2a17968e9886d223610fa2cacde51a8a351c68f85e519510d369398087069e19741a6834b01f61de40b195f10ae25be428780e71bba44ac848852d280915be4088354869b143c073834d079a033c0b195f10b2a33f417f86ab059215ba339c44f019d19760cd8de5001206a432e87fb23a621dc40c9285073d197669b8d39193a17969c388c30f8a2d92222c34f087f486c6ee439f974e327a0cdc90f03350c56269870b0a1e12f4a02960702764a3c2f28722833700240cd83f1010e0c54267438993c246aa18ac0e7088a197428784bd0ae20d1c0b195f1073e3f8a183c1cd039e0a5a0cdc00903361d141f89273099e53cc269933707120c542a491d310da21dc88d881916ca32b44d787fb06220c1a18ac34f143a3774a82831182c61df20cdc00907e210fc267855d070e244428784bd0ae20d3c18880bb1bba0d1c0b195f102e205f43398325280a34543808aad03350c4600483f1087e133c2ae89110a1e0d3c1938f7b062a05c40be819d0ce6501437783110d6b32a44eb8d468ce700241f884cf235e051c1888a1d0ef910fe073834d21220ddc067834f087e0ddc067834d07e200243bf8d37140234943fd839f175e33ec4c9846310264a1c512443f8a1e0e1c2ae8ddd02c61654af8853d2c6e10fc895930f029246b2328c34d2216309a327d1ab0c3917c68628672899f1dfc69d443f871244ac3c143538a9e2fea030c37300c10b662808459087d0a8619995bd118e040415989e92c71074e39789f68323033c9fa40d79172028e2b2935880c30f7421340098146035c00481d303220d3c4e097011a4e018492882a1186501860c89701069e27042f8806122e636c20c8c191069e27040dd8b6320920a847b6908f061a21b44568ad283230d3c4e08503163617c40bc806125da489c0c841d386a627f41a980a301ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd360a38680860b424c67942a7931a117c18242a181f21a8424893fe84eb02844aa41ff8b3a16b41ff419b8a3e22020b5c36f06e22662007c9810eed0026004800f02d6066c1a78513115627048ba81ff04ea0ccc8b987270dde44ec5d98cff02b24e8c18692a484eb45d45a78ad9061a1c9c37792af118a2064150835483ff144c1a792650a5649fc45589c116a235041f78ab28337003c0b5819b04ea0a9c0ff86ef0e261c2c1ac8173066644ec1a6435987c607fc38582751a92567c559434d873e31aa153c00f02d6066c1a682a70e161c4c13a835906b60ccc0b983bb055e05640ca43bb873e2df21adc35904ea0ccc385871312ea05cc0fd835b073e25fc1998173073e4e8c61b87d314de1cdc46882c10eda234c180867d18b613e442590b286b707ec2ab85131c06503c11c43598e260f8c385835904e909b68e594f1008a09b21accc6f2ac232ba1a6c00f02d6066c153871307c609d4377913b0aae0d3c559832f18720c246fc850914ca322a153d1c302d509d613a83e316b60a9c582830910060c561988b1684eb09d415381ff0e162c1c18483e316ba200c1988b1883ff144c1a791cb29e201140ff42cd89f228a213ac55708720d3c532915d036e232424f8a1b0dde0a9c09683e304ea4abc46187c521de04942aa874512ea486c2ab85130ad60d34166835b204241641578ad6859b144c39587010aae15ac0fd85a104722fb44588315273109d65848b3f059a0c2432181fb20b208e482882751e2104ee2ab91cb12de501c09d8300859b2c24184892f12621554570867f1022204c88d9155237648b43a596211b250a9e38991cb028e53c4289834f03ff07fc8ae426d8aae144c85e81ffa6c223240db82f32335066e0b58513001e00240ff91c90ab60d3c0cd8a6504da2d7cb50817318ca34040ac8309234109b6580830916be2d44150880283ff0024007816b03fe05cc1f1826d156634f46a08159073e461c88b819518c61f343e9830d05660aa494388d1176603cc57186132a3a576465085ef00be33fc6b9920d0a121db427386bd076d09b61978333194507fe5a68b4f03fe0534b098b0083ff0f8c5a8851316260cc43a08b5116260cc44c8872f0aaa245448c82af05660aa46608ad901e62bb40c4951d014259d403a81ff1196517c3b688d309f242cc33e884b1681066e2a085530b0e160c91a81a882d705ac0cd826d0a1e157c38584d3266e4764911836d008a48641dd92c526ce1512136c16b0336003c00482cd06b209b415342cd84da0b321acc26d18be2d2c9408d3b066605cc1848897108e154c28481a91ea233ea136c34f10ca41243da88e7243206a427e89910aa606343de911b154221b42bc8b4b232e32720cdc16b001e0024b25835904da066c153cb5f054d0d660cd82cd869e06ec166426d8336317c5a5817316be34ec199839e833735fc386819b16be09b425e850f266e1ca42038359284a49449298b8c86b315241ac844515a60c342839177113201b40aa83c91619101e26981470a1e1c34394855f08824cdc383932f0c0e5bb42878941097a15246bf8359088a23fc8e985b310da0fa488d921b26350d662a491d310da446c290426d86b2066c5af826d24a249241f7c32f194509b65af8b4d16a22b64150826c86b3066c5af85490efe1c348768a0725ce21b488d886b15420d64928919719450d665b28b1285430cc4589426da3a60abc186835883371aac5af870d1a6e2d2c69d819b175e0abc8b28c9c83370ccc64e91650e6e574415482c107de30520b5c00f0012066c0b582a1069e09b21fdcc690d9a2eea150c2a1221626441fd42a1880e0a848858d388543565c23a910b0aaa280c4ff82a11a7511d688580f2880f442c5a542c58a923ecc936416b82d60b12136c1bd2b6905ae0cd800904da442c0b580f287f70fec079426d8012003c885826c87f72f443bf43f3819e15b4b7c43bb8a1e1c3cb23439f82b25b521adc30d06122b421a8d3c303050c56126829a86271b1c276889f0a3a46e20cdc19b058b003c162431186921dd4a7288f88337442c007819b05890a9e92882a718c90b360a688ee858b0d3c0dd95b4854f0564b84419b801e00240cd82a7069e06ec1628b4f284a3282162c2c51eda3d941a89248858b24644898915122e2c4c8e986fb10da2d448aa8f5516850a9e5a58d39193a0cbc2aa89ff1406280450286b327461f2c3e9915511a20fec69d95271685066e004800f13220a9c3bf819b0efe474ca6682c48337066c5a742c5a3a621dc40c886b1542141c924815925aa465c19680cb1336265c1cf84c917b90a9e004800f04db2d2c69c89f51939066e5a68bf31625003e004834f033611d4007826d05334cdc38589430ab64b842b891c902c642fc21c82990776286a14cc70b070e0c52136c0f325c2115c2ad85130ae249cc1538be3240212440d48553015247240b187fb068e0fcc5cf80852be21c2437f89830dc60b141988ddb1c6a355c136966b05310b166188c83170a0ab43d442a7a4e603cc97085712392058c3fd8347054e0b1419885131b9213ec4598e41173e0efc39542c5993e1b245c242a788ae34fc6518c65176a05e418480670d9a059c2a987b7035220bc24284971a562894680400f833611d415382c512ea155c25e85130ae2003c3288975059a1fec1a382dd0626) (ReplayFast.packedGroup 6 0x2bec03480ef02cf18f400f414381ea144c0b38143147e06d4509819727524714921801f16b22ccc59e8493221a2d1a0a1c92712562d7428980fd038e2d640a1909f167a02a423b81830f7a1f0c41d819b168e122c1cd8c2b28323aa20cdc84308ee02a42a980090d0e0f7c3b78a811cce102c39b8735073218fc19b4143838e2d6407e8b5d0a2615ac599819b00d253a42ac84c70e1e2d1c1ae86870eb6470c351872b09be178c85c8da5028617ca0e3cbe322e6066e59e80a901fa2ccc31e8069003e05de32681758c26377a0b3c0f502ce05d439789f7003e284c8e186ef13ae28ba0bac175033605da0d2cea31d8e0404816419b8e5e27dc00f85572b4a427c2aa82a710c2175458741778aaa05dc26391c30dde275c5878861162d05de2ea8b11161a0fa458b41758e5e27dc00f8a1317c6155c90086130c9a05d48e18bff0dde53d44eb822315a505d677f8df50216396a0b3c5d5163503d60d9915d17f103be5098a2d0a16479c57e864d0c264a22031c0630012310c66f800919c2002439789f719aa143c63c8065a556275a031c00901c203bc57c8b2916561cbc4fb8b2301ea28c40318b1f11562c9c3bf8b2109262322031c00915f2018c84f8b1c80c7002439789f7164603d45188be3164e127c05d85570aaa018c5908d0f0c761d2c46187c516ca2c2a031c5090e5e15540048909120a1a1c23183970dca13ac38e871f033605a402f806500c604c406583b90f7a22e444092af0e9605d40bb86f50bc103d6004872f13ee2c8c2ab80fd036e42f2077c513001203bc6238c490aaa1cbc07a8a6d0ee206c48e29479187e30f4622845d0d0e190c540845481eb0024623855501ea30f44308c4502ce31042bd863d0dde069461d4167801230f405480fd0aae480433d8c3a81eb427c00480fd05a630ea077c5130012059c0a683b319b203bc54b877103624714a3c8cd1198e338c22e910d197612943bb40ef82ce00241d98cd901de331c054863d030632ec3e087c322821eac72b86ef21da06945cd8ce30562019c0e340ef8012059c1d9816313a2274c0a685130ab21d2424283e711d610e495990a5098603bc07a802728864b8a3a4c00917c6338c668846b0872125c3bb43b387661cbc4fb8d5f07661cbc4fb855500121d240d488610152335c0c18bff0f822e548dd83b48e930ecc39789f7029a2f8c3a48497184a002466b8ccb08d61dde1928f168e931cbc4fb800901fa0b4c65a43e9872e1ed20b3c00901c2059c1f4970b152d0fa60b190bf072a155c1d9800907d2331c05481830f7a210c3a490e719a2117c73386872402338a3a4c009198e02a407e8cbb0cf71934309959287d3058c00489d112ea12f4289856b070e0fa421cc00901fa32ec169c069064a1c3a0b3c3b300120384169867b0766059c397970b0aaa002454686430e96230c3e28b6514f1059e2ab800902ce43049008a9482cf00240b3970b1529059e2ab800928f22ffc21c8a8b1492286c185806d0dde1de40b3467b82c625d425e85130ad6002433d838711be1d241f4d2d7092e46ac38083e88e93002433d81630aae144c3a48a8f14f2275c377940502fa0d1c5f747498012058c25e856b086659ac3db8a7885a7058c85f872f0aaa15ac00480e10f520b4c3a488610eee439c65f8c7302f24e544eb86cd0ede1bbc5c8832d11591dde2aa886101fa00243268cb100d20c9471f474981fa0e542aa8009198a353c054882b03061f0c3e3883b118a1d2437794f106e6568c667839b19723d0c284912885a7058c4ba84bd0a2615ac1c382d30eee4b5c24b91ab220a1c04b0383e98e2e16cc1f491e08eef1554004877718e205e436687fb171d1dde07e8163217e0e5425e85130ad60024034847d064a1ddc3da848518ea59ac3dbc9d70dde04ea3dac47d0d0e1b9427591dd03371ec43d988432236066c21e46e58e5e4cfc3b4851f0dca232a169c00905a60e2463d42d3801203f42aa85570a2632e4034832518f605e44eb92910dde0b4c8e59407256a38b23d4c5550aae00245f18bff240210e450d86ef14421d243d988c30f8a060c05489b7137634645c8477f88ba33da3bbcf17256a38e23adcf2d256a392a1d9c00919ce0ecc66d87418a0653e21d9c00919ce00241d9970b15310ece0b190bf072a1554004874119ca2184664909f197a1424034847d18fe2d944eb87c10dde4a1c1d994f08e8303f42ab800917c62ffc85e90971992480496080a90c2615bc6ef470f9e3a4ad471f46fb863e1bdeb2587fe8dc7143c1a0816305fe24dc3fd857106fa501c38086c98d52088a355cc450dee335a34ec0a917211a5e0ae817d034d08e627680911e7208e21f6c0a707d91a469bd82808d131cbc47446818aba580233fc54f0aa606a232ec373099d194683e93551d51193695a8ede8c27142c2ab93f901820d9c4ec45a18bbe1a3a2a2c44d280114862da864c8a3b097454f41ff86de07fa113c02b044d13f620189f889db046c46e44e7868e3fba267c54f1dd112ee0168eae897316e475344b380822092232c6970d221a7406785b2888b0fc48f744078b2e2b021ffc3a72af50fbe870875c8777176c4d5439f92a6359c0828e8086b70254ae142a796762c5c1538b4485d7441417591aa854f02a415343598d8241b21aacf8311750c1e03484650231036e073830701b5)) (q (ReplayFast.packedGroup 6 0x98c8da803d20de15741c395050be1075616a80fd00c60a6478e814d04a61acc81683011f9e50fc0ea8263236a41bc1f8855d0942108c20b90691ef6418c70784811c7d0c061b382532aee010ca8d88f685ab018c14c8f1d05aa0d9c0a6825326263a8c1f683872c7e50fa16ac367029a094c1aa80f5262650fa07ac50b0aae23248ae82f3095204ac07a411584a605341aa8fcf1192115c285836700124c4c75180a7022a099c54c8a97213e479c937906f0aaa4ad45458a95151e106456e8687072e0c4a14cc29905aa026c5fc964b05ab018c129832885a708547ce429980c6094c19140f584a603d212dc59b2e2d071e0e386450c8e331a0e3cce30c92331209dcc3d06ea30ea08ac009014e02b454640f59cea46ccaee843081b705cc06681150f4a1e9c5f3911b0a2e571a032d1991f9d018e031806501b603d45e7817315c60024070815923861bbc8a492af003e22e44618a1315421f1452b9389240e2f2c2638bc881eb002407080f517be04f444d825a81eb0024070817315c61d04440801f0f8e155c28588c5255e1bbca7894071f060b5206dc00901c205640b9818f18422f4c57187411102007c3de87c10aae284c55091bb14d24b348ee8c132b4a3002032c0630276019407a80db18660cd4765801f2c96226c63340db838e4e0c2898173063e30dc19a8a6f263e3b2c16087bd003e470c509915d0e561c0453a835d240e0bf406d8c5281eb0a64031813b00ca03d437d8ca7066a29bc16982c106162af45dc42cda21e4b3214cc063027601940b9874111020a6400f40f5838e0b349c18557217a1bec509835d01ea2a1c8e1833514de1c0416982d12aae1aa47e940f582b20c04509850b0aae15ac8e187012aae2e2c1be830b01e90c069068335263e136c81887b10f7a2f340b441c782e61e1a032c13b00c6019463481c70eae31ba0e3c1c7059b4f7400f41c782b2284c53b850b02e630e49ca8aa127123174464926f0922120a032c13b00c6071c37d8d470e82007c031813b038e143c0328ca884db501c1369404838f071c8e186ef2292007c9c191c30e024574b258a130aae144c2b5835d2aae2f041be86c8838f05640b987411102007c3de87c10aae284c55091bb23861bbc4eb8a892712477464595a5193504ee03180090276071c1668cd52b023b2a166c0630276071c0048c43059a337c2af850f0e16501ca02815f28be2e5c185958105a50b360b980090e82220466a82998f8e23147d992ae838f063c0048299059a311c2ad913325c227040e38a65036e124c6228c411876127c61f910d18790b360048299113630a214cc18f00120a6416683010ab644cc97089c114ca06dc249849f0cfe225c4ae965d18ee31c407796f318e50c060048cd9027a31f2166c0090e82226c63b4299831e002445581c70532338c63e895d0e6e0cd49a58a6f0aa60b4c3e982c1198e0c2c4688b9b0eda33cca2f867d059a3342169c15902e6225caf5851921290a662ab851302e62acc440832d0f8e231495786ef12de501c136c15f05fd04ee031818f0012338409d8ce70ab644cc97089c1038e29940db8493093e339466d8cbd19a64434664413b80123124289815902e6063c3a08ab319b60cb4136830b173a07ec09d87012aa909b6004874119b6155c908850914ca32f212dca672c96007a06dd557213e2f8c2f38da480c7018c06d826d04b61bec577425b80c6036c12d86f684db1d1437d8ae281b7018c00480db18862be400482991882144c46a8c2881b70024070806301b62c94136830100120c2c1694301ad9e157c25e857102c6143c26993370e16501c27d872906020bfc1de84411a0e57cc4a5426d8012018c06d8b25152609b466a854f18f205e436682d38ff62e5a136c06301b600241368b24854f5a64666426d82c6157c25e85710012272c4e3826d06162e5c28784d3266e1c2c87687291f8613eca02871b0c0e252c1d2817d251e4812136c1c11ed9071e385826c8337050c524806d1515050e0348067171d03beb2d8c7481b7002406d8b0b02f2592c9ed8b2281b7002460f830b0532053428992e116c21cac39386ef01b63edc53c40db82c6144c2b58d6f09f60e541df85ef08ae002406d8179298a1fec5ca40db801231c463b850900d2451472b408f8e160532031c06301de036c5818c690ff630cc0bc833d02c6319c39785670aaa25e44bd8b79126e29c403382ff0582050c00f84b70a062dac37986f110a61ef43e087c7100245b440691bb2282231418b808f0c4e05a4267874b295e13ac1fb87eb0fda1da443e868b07c9050e6198c670a1e1b8c2ae8c510e4e02a4377898c81b7018c07780db16aa1fec6538179177224dc56286cd0a82153c371801e81b7018c07780db16ae1cbc4fb801f0a1e019458a40db81b61cbc4fb8143003d065e2ae94068287143c0b1833d05fe1c9c37782e513ae3c4418587fb170d03d60338e3281b703d45638ca90e6627dc00f850f035e287c1a093c90a5a036a07ac55501ea35144308d1f0e82007c65486b510a60e2437787c11a0a1e0c94391bb0a1201a423e83732606477207acca90d6a05e4377933907f503be07a8143160e2c240778a2d036a284c5fc40ef8aaa144c0778b0510c22bf484f84c71bee2bec57f84570a1201a48e1872b0dde17bc957937924ad03be5f18afd22e6) (q (ReplayFast.packedGroup 6 0x24200810d20d20f9483886fb074e0f1483183511d46042c351879709f90d46086906900121d0c10983e520e21bec1e29063005a16f41d3804d10aa09a48048623057e3b1c223811f09620fc41bc948d10390afe0829476821b0134109874300121b0c0888bb70c9a0afc83887f50df604341a84401a0de40b43a1821310aa00247e7827b09b21f543eb90c90fe6579c838828d293a3b1a1f6d07107cb1ae432643bfa05a41bc35983e520da1b8436c85dd0b6a085c2f485f71d8e22148648ab5077e1d9414680c3201247cc75143e5a05a41bc00486150e86084c42a876b1c7e1d2436a906907da3a8c13f840105720f921f6d069205a41bca8a8ec705720fc41f6476b8c2a084c3a186b30c9a41c436a906902220afc3fa87f30c72112c410883f09b212ec7e7906319ea0fc4413949e818702040614765a05a085c83780091f9e098c42a827b051a3b1c3add0c31f511d26837902d0e86215435980090dba41c41e796bd1d8e10e4a8a803905011d0e129826504c63a8ca3e8fce838b430c0e246a3809a1a8a39ac50f0a2a33ba38ec52b0ec91c6e29693528e1f00245cc46fd8012337237dc5cd21991bdea71953c8deb1bd483083af1c6d1bd61d483ab1c751bce77182d11e051b962ee85b90bee4fb4a354107820e3af2371c1cf0c6a2ff2365c6af019e073c1458f608d93072ca4146b5a59206b22fcc5f91c7204246f1463f8c7e3ad2351c02900dd19ee082810b1c9d068e0d181be8c9b430caf3463f820a37fa31bc26320d5189e1d384ae8003189c4478893219218e40e186cb1fd60004a4446278b7e5aaa309c3a7071d17e608881051d8117c62ef8e79294517867939062821b0e9c410879309fa043483183c520d116de2ee86c50b6e0ea42fc8885110e432440f81f900020de22eac1211ef516ee1469008877313b476341f582025182040d06f20da0fc404085bb025216d481686c107e207d47f682170bba0f6c804824584d20a2c12241f580720154118807c810341bc836902d20e202047f685bb042e14840fa888e810304a401c906f205a01541188081074e0ee42ddc2530f9223da1dcc3b90775168638091088873014421c44db879e136a109c21320a10f6e31189352d4d0ae6361810907b60ae486588268907082c13185bf2d52223c44990c90c72522400086ca80673f3c019906f205a098c2df82351fda082c36587d50fb6432455a87892d5641c42419009295e0014a474483851a5254763423580aa08d4241452382220fc42118dcb20c608241d5852320da1b14b0e92628a830a443b94523805a08241198fed009a01bc3c787912192207c1bc858d03f11466b5595e70a4216f42dd8fed20da418c8398233008e0f14aa3871326a109168168d5d06c2038205ac41b20c600b42de803f03960fc4b55888f1126432455a88212bce0de49318fed074e41b42f382330b9a3034a3e861d016a09a42439009019e3a14763824500b20a3c01382c712c107d686481f48a2f133478e44df8806418c1e28cf489b71b5420b44c7824a3dea25ac6c517d112b62dc85dd1f4a221444390c90fae07e40009084884b38fc8318add005a16dc29993d1293107de1048035025256a480481f720da0ee6115905083ef188c09483cf090612d4256951500aa1acc36a84331d8e3fb48388e8527161682061d02d006a41bc094946720c616f4ad4900911ee0ee41d383cf018641b476386c11d0a07dc3f58ab51fda22243f89499056e41c41488d5c877304a483784b5095a10cc2128ec72b5e1acc11b84830daa01541dc4483806a04a4a59448187fa1efa061d06f20da16d481686c1007e024408f80c304d2402431184551fda0a4c83886d92932176c258888508661f7a22ac5dd0bf221a4b534441851a41c2091c123264910e6091808088630874828442580720144a0882370101105e2f182372561089e1298226881708a482843eda0d241bc37083fd07d90fee2e8934687db1be483143e982563dea1f0c0a120de0a0420183e0878f10042019069078e418a1f2c28d1d8d0ece1d9906c87c333d483143bf838a38fa1dcd0711fda187c74343b39f523fb21ccc06707310e9656e906c86cb14441b2439980d22e821c4c76b16250df60e18fce86ab15444314315862a0df4acf8ce4865f0d54664832f19250c56593831516b50df6199833518f50d9e19a833318f90d56199833518e50cde0bd959486531b042da971c85d319143248d2085cf0ba41739602863f18dc3a1430b8012154c2aa8cc6841b08346fd8d8485ab0f7c343845d00c9099e42f95da80c312dc26780610a45062e25b81790aaa4e1c45c88c3101a1f1442c818b07f2133a09fc4b70aaa1ef43e087c7101a450446283dd099e4dcc3a540658ace1ebc42288cb149a10f2031c06304a60a6408a87451b8a370413382d50616053438d9607098a157c07a897d00ca46d401e83f1191a301ca82813f1f9e411418f8423084a418c3a780330dfa41ca18fc25320de2914b65430b85323c72133c1150532018c1298f1d00ca00f40a48c07027e4562032c2531d460194abb943e80cb094c837875d04ce0192180cf591cc6098479a41d59eea0f8479a411585324e0c0ea829900c6002462181150ffe03d6129835501e9045608a8f1c83ab0a646e08dc500c6094c78e814d03aa40b41808fcf287e) (ReplayFast.packedGroup 6 0x1bfc1f7408b8b9e5b02040d11f0e4d00a688f92f8800300040fd802900020a0c000802901160d84143808104d23a8c129800920de40b483886b9016a2e6414282831d8e040415d87f50fe6208441f80bf20da08b42908e3f07e20f1c1f040bfa0ba37146e085e70b9a18743bd83a7062a13f40b183c920c50206004906f205a41c435c80b517320a14070887f1d8e1d0c132906d1d4608b470b8e3f2c560204667843720d102d6837902d20e21ae400486d90dba0a143a18ec701c209a4751810105761fd43f9844b107e248c71f851907e2137a045c08b03f60002045cfcf20de40b4131802900020a1c83886b90116215414080a1016a2edc2a4902d04c616fc14390710c3e1ae40048dbf1b860adc32587f3171220fc0bc8733178e5aac3de83f5070902d6837902d0b7e098c14390710d72002405a408b81163f3a05ac6d90dba0a1425982351d8e418c71f810510e5022e218902c8053002483780012012188c01486b3011640b447b86c30d821ae4834906d20e2136c11986fb052638fc1d383c51d8e012c831808d1d0a0afc08285bd005a1fac3f6822910421e8c27e837b1266034a045c0292012002483780011f9e0974816827b0d720384838829106c1013e3fa863928e100a69c1800103f64024004906f0002013c81688f701c209fc01482931d8e3a1455a87f1056e0aec08281091c7e41a426d808103ed00a6027800911ee038413f900920a200fc00480e1205a37146e08001039a022c4e78b99045608a48368e3f0bce173430e805529720f0c7fd815f0051022e838803f205a41bc00086d90dba08d471f8229016a17b41f494171d8d013e004900920de3f3c12e827b01c100ce2fc81071c4500a62e68abe800b002c00a80be800304347f68001000a00cc837902d1d4600a413280090412013c0f990de806740b40048fed20de0824019906d0d82022c763823904760ca408d828d07da38fa11cc2091fda40b483686c101163b1c12984ed047d022e0048be90eb6041408482531c7e1f248344033812a40b4837820901161ae4361907120d218d41468ec70186091481684b320c600247e781c30fae1fcc7bd82b50256041471f8fa30065030e1298250811740b4200802985123b1a002d02d001241bc0868209201223dc31180051d46022ca2e851d28c62ad47e7810b0fe238fc15b823706b1001647b9009205a00247f6906f021a0824002906d0bba16d436080290eb60f6c71f8bd71d8d0016002827b1fda40b447b8001001241bc0868209046e38fc1b0843907ca3b1c14a9070800b23dc81680091fda41bc0868209000a41b436080290eb60ee471f400591ee40248168fed20de043400286c320d212cc83180c31d8e071608f8238818723dc80482090872206c71f87d5046e0df2002c6230012082415b84010fea1fc43f98ec70c72112c55a883f09da02441238e3f000a13640fc8fcf104e00fc1f880c680033fb4837810d0412000483685dd205a1b040618ea304ca002467440c3800241b4837902d0d8200247f6810d0412071422080c30dc241a437e845504d20ca427680fd17d23b1a22ad06f205a1b042da85dd201223dc31183db08da1152220c001047604320e2c00120da41bc81686c10b6a3fb408682091c7e0134b8e4029a0de40b4360800911ee0712000c00920de0434104861b205a000435c907108823a8c13280e1050209fc11b828d1c7e3b1c33d8029056a1fcc3cd966f07e20f82220d06f205a000436190690d7241c4086861b0c22181c30b8209088208dc71f848108723b1c08f93a089030ca470b863509121b2c3584439a05a0024837900911ee188c15f4001a05a0434303861700123fb48378209139e1bf44e680011d460994070828104fe077411b8e3f0c9a41c4371863519c62fb42d086ab06d1000630d80090c2e32e48168fed20de082420080011d8e08dc71f843906520a3408f907120d2187c23085f0887301348168009087111062599063205a0024837810d04123f3c13181c30fae1fcc15a8f7b01fa070221cc8f703e60ada000d06f1fda40b42008ec7001208247e7826301c209ec21c8e3f28aa0fc414690710002120c25990688873098c00483e5088110060048209009e10047e782371c7e04140f982bc8803002413185bf056e1fd43f98639089620fca3781c3292238fc831882707e23e6a1dfcec504b23aea1ddd0d32bcd0d4640d90da865302541348f38820f041c81242b98c7e3d62109c009152904368378fed205a0efc086906d0d82085c109832900720d4442a82b91d4609fc20081f51d8e0a3421c9071074e0f1c1dd4401a05a085c751906f0d8241a4087946114a2175476342b9a05a41b410b8855077e41bc360821306522edc2da80c304d241a480482b90c460e9c22a43519fda04348368213205a085c837832904a623dc13287d91d46418c0618e1720d20fc42db4329a05a085c83786c100123f3c1318855050212b415b83a70fea54542258fa91d8d084e8168e3f042e0134194906e821b3fb41df902d20de084c0868e3f06a2100436186b920d2136c838440180124e0c5cc4351821a38fc837902d0e860efc10988551f9e0a041a89069079e04a42598ceb20c60fc401943518e861b0c5db82b9074e0f2c240906285731b0c5d1951508da0ae4763410d877e40b4109906f0e86)))) (q (q (ReplayFast.packedGroup 6 0xafe0048727225e31f215ec5130ab2161c0db82478a26058c123872684cf05cc0ac8266857728fc09e8a86856b4cc4457405780ae42ea016c54d00590a562858e0300a601fa144cc9919421a1c460405380a6015c85f42778a0605a2133c5032c32496a12ec5090ff9095e0048b2284a3002458e424f80122a2a124c17322f5091e16f9156848b17d44168924847f140cb0c8852845b05cc58542278556029c76682671cc108561ca843c83f32b54a528b8083b7339c1b38b28838b481c66341c3ae162c9a0cac15902e6467a026c54f009905b6182934a81a711f40348e2e809b01340c340818696058c14990911b2101be32282a92bee065428d958680c3190c1aa404f8f821f1c8a088c5216e0182026c7c10f8e4504030404b8a963d6a016c551035100a60ac833306ae204c8dd816d26b900069c18e3f000240b401480fd021604140888ea301a63b1a014c02d0052012c7f6829320e240b49c18e3f0012563c2058b9914922e74075964080974e0c00480291c7e40b410a8a49172e2e64016804b20d2119c0758b92809700242638a48805b00a481693831c7e00240008ec7009600b4026906d045a2e6435d90710c520a1c2f5804f0ba6372c1448ea30ea61ac421983ba809b40b471f840b009a41a40168029205a4e0c004800117322e5c52486bd08ce04c483880811725013601480010b8e00b42f3861d1d8e40b471f840b005240b49c18e3f0012000452482bf0576126c3ca8dcb1c621fdc751875321bd00b671f8ec7009600a48169383001200047f68215173200b48368fa90d8a1aec2ee87e320d241c40fc879504a60de420e8dcb06563f3c2e8802b15ba01ba016ce3f205a3fb410a9383001200a4763893b127a012c00085c7049e18a42f190e3047e0a2c01682570ee500a681693831c7e0004014804d01fa042c0888ea301a741a47bd841d037a03e4258404d809a034c834902d20da1b149c180091c7e0ebc37b8cb8809b00a4104804d046641441428fcf205a4e0c71f800916e6471c44a80010386076c83190730846145a026c0010b8e034c8348029041240b49c18e3f00123fb41be907106f603842dd804d0012000415a81f90fea1fc42c685910c722ad4a38945d1f9e09dc75140d3805240b49c1800901a60a4c83881c520da1aec2638a94838b00a4069828501a608cc0148001270600248e3811f083a0d62069c029041240b471f80011fda0134069906d047a17740e283511c61071600481f904a61d4c048811f1e71034e71f8fed009a00048078029041240b49c1800901a641c42ef81f904a60714317809904a1071612981c50ea5034e31485e3088e0a34358829504ba091446f811f238d00a681693831c7e00240008ec7020a00a483680d320d21b141d78cdd152a32e409883d508461d1c662839b2a6d034e014906d205a38fc7638105009608249c180090002091c83886bb084a176c66e82bd0ba210643fa87f10c722ad43cf8867044e4024312808d04921a3493d80d2848f0c5471f8ec7050e17ac0008629205a04140258209009e174c123843305121ac218ac02920da40b471f8ec7020a012c104800900023fb48078be9096a177435d906903f241c41298351065500a6104802903f6093a15dc001009e18bc2e382bb083a09c433a42bb9f9e00ac816810500960024751943f0112437c1dd87f50fe610cc3c9879b057e52ac057424fa05a3b1c83880010b8e38fc082804b270600246e28dc11fda525c18a85df0fc6432483481f90f2a1e8c3f88253057e0af4127862f234e19d42b0841d1d460a7c044832d01aa034c9248f970d0e1ce4670424f8002402415d808d083a0ee2014ce3f1d8e08240148fed04660a1c027cfcf205a0414004900916e651dc15a858f009d00a62f180010c52171c8168e3f1d8e041402582090052043411f81cf079216cc05a85fc847f178c0008629205a002480482bb049e094c5b985fd039608fa127c1f90b2251da014d02d0bc6000431485c71c7e04140258209270600240168385039e0f242fe8b670ac2107420c8029019e093c47043c980120004129827104d607e415a8ea31f9e1634b1787f4870b40b410480010576091c20e8384878f056428392d4844f00043178e310cea089c7e743bb81122dd486f4247a05a00240009009011a03543cf87f1056a1d4c1238b72877303541c2c433095507e63ee81f886f3094c71f8ea3287e5a243ec8adc84af043428a8629214a0e6c227832b28a60f4c3aa82570e160e4c207402d874e041410a800900020f1415f90630f1e1e443ca802d2192207c3fb9491056a1634129837907e22d9a1bec11106290dee816800104a60a341958b730a461d4a1acc4b101f21a621a8c3f10832178218ac6bd07750afe1d383c50a6600b48314247883a091a15dc00920121d4c1a8423b8dea08ea15bc597056d095e88f8754810318a412b85eb039a020487142b78b3e19e2040c48f0a2a043404042898bd607343578540847f174c60d823f0b65097635782950ee5095e31491fb017617f2123d6351835091631481cb0ba61dca11fd5a707dd08ee8328e39075a417a11cd28f0dda19620fbc2571d3907ce28787010e45057600489c682370574b4d410d86de0dc43394015802a255a083c26b0b8e185c0f5800d2ad902fe1e5803b0c3a13c4a288406816b) (q (ReplayFast.packedGroup 6 0x7eca8e834905fa0b2418888f9236e42b4009812308990d4602d914916290d0e9cf8343019e258a182c00919bd0ba625b854d0f5d045e1a481168227155408942478aa224fa0dad0f1270e1bbc3408c048313079c7c840db8142036a0b3c17102f24f2458c411783f64a848564113a11a21b488d9155189d036e9e18188813759648e9405b87c6016a035c6af2b1d016e2b9829901b6091c0b3915d003e12dc02d867f2486026c182806b0636044c249811706ea0af45ae8b1b15ea2d24399817906cd045e123805b013601ac2898359167d044e12380db02ce457400f809b00d6044c15e863d1481044e12380db00b6059c8ae801f0136044a06dc5730532091c0b3915d003e12dc02d867f2486115c04d830500d60c6c52e80db022e124c6788d0b166a322c67c80ad0c9205cc3998aea81b7059c123831b14ba457400f84b700b619fc921845701360c14035952501b606d45208acd154a2a240b9864906ca1ccc5758ab8836b059c123831b14ba036c02d809b24860c1403583510cee111417486471a91036e0b3924308ae026c035805b167e2ac4678917306ca348406d8d1282cf15cc14c8167048e06d404d834f00b60c6c1c281f1003e549410f8167048e06d404d805b0227044c5584167848e06d404d830500d6059c2a9837907720eec0b98357159a2a945658a770c86220416687c10f861f1c06591411076231461581d91572007c22e83df080a0dcca788a890dde50721abc1730aa6144c0548eb1240e1ef43e187c7154220ec46283c906ae11dc321864125561d321abcd0906ae34ca1e4cd0b06ae34d21ddc553036a29045ae8b5b161202a423b864303061f043e187c7228220ec46281d9081219048be801e8773154c2899173166a2a9462681730d9a45d45d2437982ce091c0da809b060a01ac1a7851300b60c6c1c280c503e2007c1bc867706b229045ae950d2ae22d6a1bcd173166a2a942b7826682cf091c0da809b060a01ac02d8b3f1a462ac467881730aaa45cc0b3831b18aa1b349af8baa82cf34845588d231816031433b952505d225ca04dc5730532091c0b3809a857b05cc1a941678a260d6204dc3b92486091c1c2801f096e026c18d82bd02ce0c1403583bb06ea154c267885110ae216c8a0884310761f1c45f83c92cca124c1ed837900c22bc21edcb591af62d1a1e4c553147e0de451543bb8aa62c345198b3302f259942498b31127e2cb21dcc247070a007c04d831b057a059c035834f0a2606d40f880ad06b2087c51942bd8ae60a6415e8167048e016c1c2801f265206d41ed42bd82ce01ac123805b13d628d20b3c3b9057a15cc14c8247070a059a1dcc2bd0136091c2b98113003e0ee414c42bd813601ac12385130ae61c9c37782bd05310e866bb8838857717bc643411380d6144c02d806904ce2354587409b848e045c2b383c90136490c8ae836508ae007c08982bb0e5e0e8403088b90316308c53f43a18576044c123809b22ba007c2819173022e01ac51e83bb02e63dfc53942bb8226026c8998247022e0aea089c2470136457400f83c90a260e8204dc113048e026c1e48117069e15cc1f082bb00c2018c461831b070a1f14a6881f0857715cc14c806b048e0e1415d801e87c3044c2b98299077701ac8b98247022e28f41c28a85027a007a089c247079245cc08b851300b602a41dd95a51856454c1cd848b0aae032c1f09419003e060c3e087c322821eac26783732b3a0f4402f80510c36044ca8183fd1cb10eee1e4855307ca21841e483e508ee091c04d855300d60eec758895d19310eee5a3868707762c621f2c3c9048e154c8b9851307ca05cc758935f06b22eb43668c5887cb01ac8b983c9048e026c1f480a90aa6159c2b98b4507be0fb41f2801e87db12dc0c187bd078a2c5a1f4cd311d622d621f0c08b1e6d0f262b9829900b601ac123811707c2457400f83a70a260c6c1e48a5c859b05cc16643e18ae60f841f2c38505310f862b98299048e007c08b806b069e144c02d831b03e20f261e48a3507b704f453e43c9814e060c3e091412556395a1e2c73302f22032035c06b048f091c182d1c906090eee39b8442848f0c940048247070a0eec66d43858e260e141dc43bb8a260afa123c573048e0a621dcc7130a26016c2ab8594870b2324a7883c50e49091e12385130e4e1bbc02d830b070a0024281914916d62ca21c2d10b04ae002466c85130e4e1bbc02d830b22cd0afe39386ef0af60afa025c50100950df69b587210e490dee0338069173e074c5b84379815a1924206818c86cf02b422c80a31072429a1aec3750b46133a1abd2cd019630aa1a8d29d09222cd47588cf880b7016c28982f2862b002466843138012338a0d9c0091651003e1a4800e80b71564289858700b60d745f1909f24de033c2d2809b0ae60c5408a909f17c6156428985870366026c1a8858308ae49bc18d835706260d66393910b0dde452400f4313948228dc51f8a2b0d0e0e5c2aa864522620c4a1abcacb15922a1444d8a3c86a32a8c5528a33113629ea18ac05b0ab2144c2c3835d17c6427c93780cf0b4a0c54034809b0ae61c9c08a86ef22160b7c00f82ff0a9e055486e43158ab2144c2c3809b0366427c28985730e4e1bbc08a82bda216007ca62914902f22c3202dc5590a26161c2c181b700b60af4182c5730531) (ReplayFast.packedGroup 6 0xa9a1b5c22f06a202f41ab81b500120f94070435780b60c6c1cc83b917bd0d46129832707c20d440c7835686a30f840c780bd045e016c8859173003e0f6c4ce899f190a0d4415e86ef06d6323a1edc555066a4c7c3de88b9178e218c13283da87cb05e402d822f07ca1bbc38994d919a90f9602d80bd258a32dc1a7805b24b60d4c3e08cc322821974471439980b60c6c577893707310f8611780bd00b6094c19383e107322c5451d81b9034e4ce439283ff0c2a2cba1ccc05b02c60cf48b982ff1b020b7c16d9339010a088c52783991be90f8602d822f017a094c1938937162a05e448e89210aaa442c8b98b4b165e140c1ae8b6b16721bbc1b543db934640c2139c009165508be139800f045e4f1458d80bd001e442c8b98ca31916452413386ef00da0f82139c00904e608bc9e280bd001e0f6c1f28b0b14f2056428392d502e6492406580cd17a20cbc98a8c7487cb0c6c52c8ae502e605642838bd125aa2f6406580cd262a2f6a1edc22f04e6094c193835780b60d5a139c273045e4f1405e83e522160f6a1f2c31b15ca442c92481f129d509ce129822f278a02f4193833f0a8e423c436911b0bfe45543f288630c7609ca1b5c4a1079109ce349836b161d08be9e2800f04e60f945448009278a02f4007822f17ca029c2a3917319162ba443a43e5801209cc00793c5126e31fa1f0d339171909ce004910b07c24f1405e83e500b607042a386b31316261c63b832714f244dc8e982530de22bcc435886d10de31cc421911b0bfe45548dd866724b6060c267886302e202841b9842b090e126463a8c7123ba505413943e5803e13fc3978547211e0e1443686ef22aa218c31d911b0636480c19e81f11d5a0b6cb05836287c302f49e2893707b50dae267818306e60daa1edc54718ee0c9c8e9886d223617fc8aa8183099e218c201837311c631ca1e6c2530b8655b426b4363989620d4a11431789421b7436f86010ca50b0623091392bca4b9a121d10b003e0cec1b18179034e284491387251d5a1ef43e08d810c160b0416382db059220048a083171306133c121829d06e604749fa812100910f2619d87251d5a180430582c91306194c36e435783724ca2091c6a112ee551205ec05b024602f4653805b024602f4182805b024602f40078d4706ae0eee5aa83b9827a0cfa1abc163067a360402d8123017a0c6c5338d43126e2b141558efe817b048c007805b017a32a4007805b024602f41ab800919c10d5e091805b001e02f418d8c211a8a1ccc0d788e8849358ac66640bd8246092405e81b4869f442c66a42bf80122c9205ec123017a092402d800911362c92124c249024602f402d8555194a25745a94249863602f4091805b057e2f7c58a855504921a2215fc0bd02460afc19fd10b003d0afe18d805b057e04f457742bf8d12247c46141b580b604fe0048c78817b016c09181b5001231e402d8123036a1bf4193817900b600244e589c70e5e159c0b1910b0efa335492d818b1986377405e852d027d06d602d8123036a329418d8c1d0aaa05e449b8ac32b8e1ef440087c7118a069c02d8ca50636307491381790aaa1cbc431863b067a3ab46c082c105b63bfc2248316836b0c6c397812300b606d45ef89370d4a2a0a0dac31b069e048c02d82bf12b6257c49b8a6310a61f1c462834102c61fec3be8d8110aa06d415881f11d990afe34481af93be230a0d5c00919cd048e94281ab0246002463e41ab8246003c0d58d49195615240d7895d16b106be09181ab0a9232ac18d8a6723a621b488d89371b062b220d5c12303564a14b768b1882cf28440c18167014e2a1a0d5c33d02c60bfc16d82df1b02048c18d8a670e4e14541b181af0ff602141118eff0556294a091c12303564a140048c7a8357048c2a381ab23a621b488d82bf150a24dc8ef8b16857f0c6c4f78be08357442c1dc4123867e4a14091800922161cbc2a38c7723a60afc89b886d10de1454377911b0bfe455494391bb18e21c945088183099e218c03084790bde147c05083730c7631ccb2a9445085601a463a848914f1048e397834f0636048c2a381ab23a621b48aa868923be2b920d5c163067a460c29281ab220e0c0c0b8805906ae447400f41238636442c0f88123003d0ee600f836589fe06521abd51907e6160219fc009001e4a14106822f863631fa106c547195a2f94322894f23a5069e377871329b2007a0cad6912b7505ee8e990a90d11003e004800e8247150c3229625211d02063498b16801f020418d835725b617f419f94e525b60d5c885831b001e1c4434f85cd1cee36041438363041a07c2040c05b06ca31e4acb805b06ca0204592817b02b2048c5cb89cb19be06ec2aa81a719aa0654133806d045208bc65b83111ebd069e02d89cb172e01ac1888cb70a1201b43fe408180b60d941e68ccd0aca058c4e389cb0efa003467e820526560b241a58cdf0e66337419381a70a5a14f42c09323010233540c58cc2870b151c89243798a2a1ca4188c34929ca0c421b2d28506ca0d9e8e9886d22361a4c5854365a3a615241acc86d2236016c21f4343adda06ca188c60f0f020c42091c123067e53941a14357867e1c9439582df2ab5048e0919307069217cc27a82df0e5101ae3898948801f003c03580ce86230c44381930e8247048c1a494e48247184430d8607064e))) (q (ReplayFast.packedGroup 6 0x36494283b50ff62e2a06cc5491fe230da052d1d310de46ec02680a50232061c94283690e820ed457986ef01b2007a0c3c0a50232474c436915505d6013418d832522e60c1c042814d06f637d208cc32105d601345358365063902961a091d310de46ec19380a5250a0da43a083b515e61bbc00f804d01b3143c1a081630ff60bfc0cb8b82814b013418d8341064e474c43b87ad10de46ec436911b0a0e01340c785490ff6065461a896d12d22db423f82b100ce30bc08c96f5014a03640c34327a3a621b48aa82eb009a0c9c94283690e822a14377801f02c60bfc2879407151201842ae8a7c864f141c0ca8a6a864b0fac99c4323a50a2a1a190c04d0e820c76183801e8637141c61c819518dd0c1e0b1833d097a15c428782ff22e60c0c2e09108860b04b41e842f5a3a621b488d80092dee30a2175c93705d50bc667a869085df14b48e042eb8a9215cc2f2404d8ae601341c591d285cf0b2417f42df802a4ce206cc54901b10b6e2aa83c4859b1174611421184221b92160c05b20d9058608681608533002c14c40f580b603d2153c00b2ae90a96005956a81cb002c177400581ca0012151c00b2a7d0a7e005836084af007c12b427580164822124c05b13cd090e00582f4845f002c178422780160c8a10bc00b064907fe21183fa83db16c40ff41c980162a9a0dac00b2979069e0058d7881a30334068417da9ca251a0b3d5190ef905460b58bd482470cecaab41138b5a16ba062c2170bd102f602d902c8137002c0f182f5007a09e2026c00b03d9012630d86f6802b1bbc3899137003d003e8e9886d22aa026c08986891511002e00580bd250202f4005831d001e016c0048c7902f20c840708ce10ace1cdc00a804d152607040538049198603142a9849d1ab21ef440680a307ba12346664049802a02f424c8048809b0054005831d001e016c0048c7919c21cdc2b380bd02f20c8407084a710f633340248cc30aa612741ef87bd101a12dc66a87192589012600a800b063a003c02d800918f2338439b8567017a05e42b0866305d6013466a40158012002c18e800f00b602f465b81230092016c007800b063a002465b8a9300d20c8407080a7038231e40bc8cc3018a0d746e88cd5002a157c17341238012002c18e800f00b6338405e8c79064203840918b2526961f2c88d849d0092330a091c05b001e002c18e80090246330c005831d0012003c02d8c7902f20c84070835d069d048e05e800b063a003c02d815d06620c842b086630942039c2b8805b1bba0d1c29b853d02fa1c6c6468205052e3ffc14f40bd80162d7c02d800b063a003c37e800918f20c840708ce10246330c24e87bd0f862a84451934b164a02f465b851500161c3402d831d001e1bf419080e10c8e37740b190ed0a6e2e5c95982a52a0e333205ec00b063a0c8400480e1001e016c63c849d0f8620ec32380ad02f20d742378cd508121c641b980bd02a1048e02d800b063a048c0dd800b0e1a15c418e805b1bba058c1a392190ff614dc29e893909e61c943348abe82470024005831d001e016c67086fd0642038409182eb19aa059c1138a9282cf003c005831d00b6002463c813d2e062c92091c00b00120c74007805b19c21bf463c812315265c0c59282a726961f4c46887370eda234c33e824882470024005831d00b6003c65b86fd0642038405382ab00d258b44ca400f8012003a05ec16303910126473800a801f4a14007800b063a0d9a007c00b0a920c741ac91d28017016c0da800b060a0cfc024805b265206e400581b5017a0c6c5628ca702f2003c6a3873714ce048c8b98d028247496c3e187ab0f8246ec2b3854f096e1ef4406916d014e016c31e8d1d18320d44696404980b6002c0da8ca7001e351c49b83ba80170024007800b036a02f4673831b195e299c2a48049159a360c88d886d10ea45cc6854049801e002c0da8ce7017a003c00581b500922d742a4831b195e069c99c872516ca2f042f786150f7a342c550806d058251b469a832d0245012600581b5001e01240d5400b801206d40b385490016477c594400b836a059c4e889d3017a016c1a381631bba1df418182ff064e31f4296817102fe002c10382c90e6e16049ec8cd92dee08bc3de8cc7100236320b3c1b5017a016c18d917326520cec885801f0a8601240dc812302ce2c646448c9902e6099c15e82cd08c248fc02f8c91019609d20b3c0bd06760c6c02d9329009206e409180cf29ca1cdc1214049817a442c00f854309fe0ceca7281b50636299c8b9818f126e058c3fd81ff22c63604042877d05be0b6c02483c908ae15dc436911b0546059a024c37d018a0122151c33b29ca07fc885801f0a8613fc1e48457250508bea6c933b0dde4b1465d41b5801206d4007805b045e33841518b57195202f40d393390e4a2eec30a8d0500da099c19f42a3836a003c02d822f19c206d4007805b045e1554654831b184202f449b8ac7014e360c0d387c326721c943d58bbb0c2a019c1518d05166e0c1c68f8c191a5d0d5e33380bb09421c6a173c2e707990d46b7f91dd08764db2198c00913950a9eac08331164906d6004822f017a1acc02d835106ae06d41b5834f00b605e400489c5139215543978567096e04f42bd86f124b62c943de87c10f8e45b41e29141118a133c431873107ee188438f87690d16) (q (ReplayFast.packedGroup 6 0x46ec8df81688303054400489cf03020c6e18d83310afe013400a890a86370544067836d002600944ba959d029626d46f7847d299612146f8427f9cea038212fc25f04fe0382183c271211107c616485f283c3129cb1d40e58c220782070c3070012038407282992705039600480e101ca00240f8932901c10c1e004800f01c10c160048cc285fb00244e642f5801225c2178c00912750bae0048ad485cb23ec7a942df80be0052007c757001d0b5e16b8f9485a73e0c25095cf0dc218349c942c59cea43f455d411791f2045a161c30507ad03c67c180f085470e1c327429f8bfe446c0c29605099d0a4e22e82cd0d0e2274363428988de09b62fa8f4c832303ac0c84195832a4e8a0a8c75702a1083e9479408841b0b1c17e420b80d2390a0efc569066e51b20ecc6bf204d06e61b7836d07a1065e02d938282a34e0c00587a102a1036638b80d8832b05643e691bb04ed05ee88193ce82ab4d2432c4151801e018a091c04d00c5044e02282f081ff044c07f820f05a5044e07f8e130416386207fce2b041e3eea068c419180500562838159237a4fba007d28501fe034461b804d1632003c287801522ea0e0c5c54015a50a03fc65580ff250a013458c8549002a324423992e710d60cec43791bb10da446c55080d1186e05cc007850702b24b34a2d8169031a032c5c5805f14ce52a4aa881230be608040ef824b0e021bac08940d1a216003a00ac0150f424a140aa8151002a0344007855d0a1e03f48b991750e4e16845c586a90676088caaa8e032a610546942815101a2003c2a48155195632bc23f92e710d621bc55088432376228464c833b02f644148d5961b214a0b9414982fc82f74a140a880d11912055e0ac91dc82ab53fc0a840ff858a003a00ac04d01a215cc07e81b900290346068800f01cb442c3d040d181a203fc007850f02a249ec072815922ea2e2c885945b186d039693d81730e5e003c28791730e4e0394377850507090546007850f009a4a1458c92ab06d1034606880ff81fe05cc94293ad195d03fe0268b1b278a2d72068c0ff24f60344007855d1222055454389a90a0e49240ac832d25aa032c0a88c370272516c3808123171505461c3850f0e2646bc1a6806b099246ac0a290cd02a10556a7f80fe8273143c13640ff81a201349428a2f163202ec0268b17001e157402691d310da45543978549275a218c28f863b288a573458840d181a24a141068cae81a35bb406840e5a75a3222068c04d250a2c6458b817b15c900c6140827f03ca43fa007c757003e4f0400f800f13ba0b3c0184089a7b2002c0f281e3130616cc0a8824d16f609fc102885c801f007c27f800f0112423c057c86f237621b488d886b154205cc0ac92cd01fe0612044c01f009a0224583836515ed0226007800b0ae6013407e81b92a71020601c80370485003e007801f250a4f04026808116361e84026808105462c6a040c04d0eae2c6427f894515ee0a7c19695bb05be45bc4378ad309d646ec8b9816900da2c32018c04d15ee49dc58c400f80621e8400740318546003e942800f003e05349e0804d211e21b42ff8af703b22c646868ed8802b002ca9c400f8eae007c27f804d001e03444ee908f10d621b44378aa10bfe46ec00a8b1902b24b34267936902d2032c050805f02621224247932c802b007c02680d113ba423c43791bb10da17fc88d886b1542003c27f84b70a92158c00a8b1b02e6056496684cf030a05a4065922d0142017c406813107f212246494015803e003c06889dd0102094c847886f237621b42ff886b154210cc27f84b70a92158c3978015099e03940b992cd26d22034b7a808900620fe405740e5809a423c43685ff01ca133c1b9886f237615b427f890302720fc41c485150736037c876848f0f9e01dc1e8805f00e6009c302860f02d2130c0aa8abe82730134847886d0bfe133c1b9872f22aa15245878489017642dc21540d1803e13fc0268139211e21b443885ff1146065406883f108b6055c58c8cab195e05cc00a84cf0d0e220c1448403107a1b1a0abc04d211e21b488d84ff096e055c58d8173245a464a0abc4ff096e01340ab872f162e05cc8c94195809a423c43685ff09fe158c0ca8c9b1622326464b84cf02e61cbc239888307f20ba209cc01f09fe12dc0268179032e0344847919310da1cdc399911b0d262d72007c04d0ae606e409c8a2f150e2a14007924906be296209cc04d06ca28fc93d8acc81a3007c026854913ba0bd4129813901a20baa09cc04d211e21b42ff911b10d62a840048b1b02e6492496684cf030a00c4b37879910120ce2068c253009a423c43685ff223621ac55082cf060e26944d08b17226e133c0b992cd02b25214378803101a259bc09c82c30f390c1e3978549288a147c88e42f5809a152404082eba3be2c62040c00b041a007c847886d22aa446c004808103e254e2040c04d0d1202020cac4ff009a423c435886d10de2a842ff91bb032a094c0cb8b11099e4b349b480892dea00c4057c0af09a203520cbd08f10d601341b28b47263e34d20cad08f10da45544ee8c9b1932325c3448bda830f1c441214119ade653243c540d98016345a052c9ed0501013617580a5009a00248e9928510de29e48dd83b50ff62e02026c0a5009a0bd2052c04d068a22a4175804d014a0c8c8e9886f2376) (ReplayFast.packedGroup 6 0x174c0f583b482ab577413e413982b24372016c15102aa00b408a8009005a338c02694ff164d00b6004802d009a04e4a068b26805b002417e802c827300240aa804d164e58442af870b02710bbe0b1834705de0cf20aac00907160bf40aa8b270732110c016c389008a00b2221d27b18f50e661c5800919c60e640aac009009a0e2416e802c81c30554070425384a6263a12dc25304b51106129942a822f094c08b437986f20382169c25305a503c612980f0858b094c16241138226038206cc0d901c10dbe1b780e0814b029407040d181a20382044c08901c10ade12982b68137026c070443f84a64cf21abc35701c105be129816e847308e407040b584a602d221dc25326250a9e15380e086bf0d7c07042a5854a03821aec35d01c110e662b80e086a30d44070443184a62b9a212c2530e29103e1298750881b094c3f3440b93e20382002c253000910261298a44880f094c3f4440584a6175a201c2531e71100612984ec87ff094c7cb43fd84a63fe21fdc2532ad905f60be80e086770cec07043f984a62b3a195c25306550fde129882287eb094c7c143f3a60a03820f4c25303d10c9e19380e087df094cb3e43ed84a64652124c24901c10faea8e80e087d3094caa543e584a655221f0c2531b3d0f6e129947c87af094c9b243cd84a646621e4c2530fb10276129809c878b196c07041e383c603820f7c25303dd09a613480e084e309c4070426b84d60382126c24d01c1092e12580e083bb077407041eb84a607aa1ddc65501c10ed633380e08577094c33b427d84a619e2063c253018d09e613e80e0847f19b407042278cd60382109c66101c107960f280e0838709e407040b784a6089a058c0b101c1013e05b80e0805b0e2401681510426070c1da838b06261cbc2a785590ace08fc63d8179009e214a11fc457092e32e463d806913ae214c11f86ef0f82144c15d8728877319bc07043b587120d568e48062805b05441c4802d0626472402d87fe805b0544109802d001205440e1838b198a02a42818c7b0e5e12dc2b38179178e22343de87c7101a23141fb835482ab1cec3a78154808b23242ab850b00b6134c38593370e0a05743ae80450e7a10649bd81551149004e00980e08427002466b41df8e6e077a0e1c151042600240a8838919ca018c0e191c919c50e661cc8b268387070c1ccc89b18f502ee05d80e0806300c4070438b801233921c4c1510df90e1e5548026870b366c6d082551b0d0e068338fc904c640921bdcf751e6a098c7ac420f86420c0a009c013041d0de6009838082ab004c0aa40d980260362018c01300610dc6009954086df004ca0d436d80265702044c01301110dae009877c8623004c188436780260de218bc013062d08e6009823886cb004c364436180261ad21afc0132bf103b600980ec86bb004c38b42dd80260b720b3c01302cd0d66009858086a3004c264434f802632321a2c01309c90d060098aae867f004c55b433d80264c820bec01302f90cee00993d88673004c8b8433780264fca198c01325910c9e00996d8864b004cb414321802642ca18ec0130c650c6e009860885eb004c94742e580262da216bc01324150b4600988b08503004c8db427f8026224213dc0130b65009e009802684df05cc8a142179f9618dc813420b850209fa0f6c009163d06fe1d3861c837357f465b8ccd08c633720d1c151042d06467b682d71e7906061728f6482bb016c8c641498cca0382011c151001225c40ae85730396008c00881d10a0e05240268549120e06ec7678ec905a2493a0aec15d00b60604b038f0a8303054417a815d00b6581c0e581d10de505760a8815c82d7073c0e5840f23660382086c27b15760382067c15100123112057c52b27d501f60048c42804b03e40db401b8ab65692009c1510036033c03e84890b62004c012810c80fb00241b6816b266e02bc198807d0036033c1b889cf137a270c23993a710da17fca878c0f136904360c8810c82d70024057807d0b3a16a43388331139e26f44e98643009a06ec7c840af84de006a03ec4950035008614f87ca8037008400d81510661006e0578013003601f418e807f02a2033c1b68be30922232400489b5137a532c10540af82a20602010c07d02a202bc01088e1037207b446b402180fa07b403e831d02a205ac4da847b00d215cc009801b00fe033c0df8e01090e00820b5c0af02a215cc009801b00fa0c7403f81b903da06fcabe890c815f054405788f500fa0c744f285730026006c03f83212af902be057854700fa05442d685b10b3a356c232845702d61dec065832d25ce21ac550963900120c6a057c07d019e02bc0d188f524ea23ca0d1c0af0ae601f4192801300360c7403f80cf06da068c99b927513e6138c4f241a38026006c03e831d00fe05442d685b10b3a289c4f184652afa05ac0d1877a864b033c1b6836f0d064e9451340af801202ba191c86501c10c860f681be863b033c1b68804815f02bc03e8151063707b448540af8a0e01f40a8836d037223844e99337182e270c4de80af2a5d06e628383330fa252fc467876d0cfa11340b5845701963dac2be407d82a201f40c0c00911c101f600d8013030201f40a88009139e24f4033831a83030544067856d002612fc1b7801b0302017c03f85150c3606e422b848b066215fc283857710de))))) (q (q (q (ReplayFast.packedGroup 6 0x2ca164425801650fa11dc00b04750f3600583cd084a50fa0dec00b037a0c02213c00b16e50fe61fc8b72884b0fe400583cd16e50e1600584c1070a073c317827a87f318bc12940f18016157c34284ef034e03c46c443e5801637021dfc00b1b6d0dee005906886c3002c1df8ebc856f002c7b9427d801623da12dc00b213a109a12ac00b1ef5082e005837a819f002c10540018016000205bc0b70017033c0a8800a84873d4c79e82551ec9023e026838880b706ec04f81c08017002c02d81bb17f2023c884422f8ae60f8c031415d85ca0b24117401380b6358c4ac801281eb106c02083e4807b008c02d803d02ba1c242ad86ff06c2144c98e403d87f22f8c011805b007a096c15b80f50ba209ec31781c30726222c0ff40f597c600f412d83f900b609f40e18243222203d4b8a424397c653c4212824284fb2f8c01e85130c5e448413e403d87f2016c086820b08f600f423a447b812a2f8c063447580b63c72121c05b04850fe62898bff07f207a4391408b8c5e39745f1808a816f02dc816447399a2331c66f88e5197511c6129820a816b195c05a870d0681076623886c303b111c683286c1204909967ba8f5904ca398a1a5c03907d108b6ac5873718f9085633e821483df05e411641a3807e17340f740cf8016048c1a591810345003e00780ce816f071405b8ea2838b099405b906e82af1a7452440cd82ae0c5466f804d036603341e3415799be01340d98549038a32ec43a886f2376055a0e2ccdf062611fc02681b302e61044435886d1542446c96680cb214a0712149c72f0c860a4a202c0b7080a097a230c009172d03863ae80e10ebd004e2ad851300b65b4c8e186ff00250aa695484ce80ff0aac154807e88b70abc158807e88ab072c0e7810c867f107415d41c78012071a079c31508c60cfa03fc455059e116c079850f00fe28c40b9844d152649241c193ad065a292454b85f30abe1c2ca03445b88b611362b9844d022a11565368a9908aa2a5c03f8a31113629e222aca9923922a4c03f854908a9116e5498a990a8601fc22aca3124f229e203fca7908b6115403f445b87c601fa22ac455089b11348994455a38615cc0318a970dde43c446188591cae11d2226c1b703822a6422691c90a26442c54b8d5301e511363b3812283f307e4a4982ea86e30dc42a24449807e10fa223ccb108be32ca0eac1c103a90c7618e8a48839300fc0e44427845e003a20bc00d03d50e8e0268b968743408c71190271e4e3f7a1ccc6350c5204321b7c00913a10da633e8da2803f007c63b4339840a0dba119c23307b50c7e18f800b1b810c7e7d38d691f4e35b40a8805b0a6e37740dd408b811609f20fbd00303ee4092121c2431e36003a0f3c1e71dad03de1d180f7089d017627984f500b90a5618f8b7282df1074b8a407d812a05ba007c00f00fa4e0a0bbc6d7041504ee06583c6801f002419c8009001e2f8c61e80a902ee124435088c922a6310461d813b08e219420bbc009187e05dc0048be3187a003c22f807d2402128c2ab814d1e2d05de0048c3b187e003c5f18c3d015203f4034804b02ee3102010c17300424e8a007c009001e0a5419ccc43009a2be46c58c4924f606e214ac3392cca0a5219cc339001e15cc02681ba8673362c031431f91ee306c5e14295801229b4007cd8f001e018a130c557052900be130802e841f539410740d98022036213cc607294d0916375831e80b3073402c4225844a09e20e1d1b3038507460e886e904f508e62318244844f089c11c416782c6059a16cc45f06ea0b6408581050742429a0aec51300b605743ae92230e760ce21b0c33905ea1d8216cc2d90202012a1abc0091965066e07e800903350d0e12f8403021901461f3855900a104561678114867f002465d409d84a602742cc8d96852f0a2c36d410f9b0e36e41318da082070a5c0818e4d021e3aca081c10902050c664788f5d1d6e0414700429989221a8418c8298866338f471182631c150c765c7847117210c6607c80eb02a206dc50b42b587f609aa14cc45308a213cc9dc40bf877210aa02cc09100b2009a05bc151016d01fe0268a9280af172c05f405180a20ad403f405180a2015a047c0090dde002c02d8151011e0afc8a48cd50e16337c559832d184e0a62047c15106321bbc005831d011e3b6218ec3690685032635c908281070e9c041402f821e00bc2e2800901910c6602d82fd82a206ea14bcf5d1cca040475b41fd8d660024b078467197d075e0fd861b063101f60eb805b0016054403e41d7809a5bb40eb411987be27ec31d811883af002c0eb800b00b6003c58141d780122be2015c02b03ad06e60048c2881d318d4061409f813e243c016804d053203a40dc848907ce46c40009069082e41b4362902c8373002449b890f013e013414c81cb01ce000401c8163068e000418e827f025a01cc0dc906881d324dc487809f005a00240268ce101d20a6483840e98cfa1a1c0748ccc813f027c1ab84e6839315841e481eb039202bca96409f852e0e6425080e70886072c143809f06620a441b0827f0a5a14ec0fe83c905fa109a04fc0b302fe027a14bc4a10396039c2218297003a05fc19f429787321a5407380c3068e0a5a222c6170db50e6625080e708861fec1cc4443807e00e4098439985fa07ac2e686da871700240268cde85fb) (ReplayFast.packedGroup 6 0x54400d84611726009422b83a315aa15240b98021149204ec0a8801b074606ec56a817308c2152406d8132804b05445c9801b07462b54230841110d62a8496680cb10de46ec436911b0a9205cc0108a49037605642839485014204bc02f81688043056423493e72711006e0a8802500120084524801b172612448b98143010a02ac723401b82a200240108a490036050c04284b480370544004802509462f8c5c880211492117c1ef801b173607d42b3848d0ac60b6c9ca404b8f7a060a012c1510012006c5cd81f50e1e012c012848b092e2e4c0a98b90804b054400d81f50ece012c0048573173604545b7870f0e5e008452482f1004a2e4c23581530d0e36645c88559257a06dc0b1834712720bfc173833906f100960a8804b0042038495e8025214903860a8801b00122e6c3878021149223b45c8404b82a2002401080851492050c25a401b82a200240108a4905e2006c0a18085009601146fa91c90299012e0a8800901c22e4c00d8b8f004229240a182f117c62e440ab804b0ae22e52070c1510012008400d80ab010a29240a18b8f04222b540fa87670ae60bc472384851722123403191f1172a1c64af68147028a0bba055c151171e292423e831d17c62e6200dc01b02a207d43b392930e1e00240108a490ae60bc45c9868725c2011424b867f17220f7c05580e100c508460a88021031e5b6a010c151001200842ad8211173212a484b421182a200241088b910042156c17886b325c20114b4f8493172a2e3c8868b928423008424f92e08043054400480210ab2127c2c481b115aa05440fa80091736226c5c0402182a200245cd8b910422490c0a8800904262e545cd81f50e5e1d9c2b381b115aa07e4010421382a200245cd88c9042305440fa8009094a124c2548b8f17265a5c38741f582a200241f18b9c81c3156c28992e10e1a0c8c07084ae83e71b5c2ca41bd89e2136c1d58542823f00d401c80ce822705441c540c582a21272043c52d07fd00f60a880cf0cbe073c5f1873f08ca0c5c04381bc805f113417b825a8007047c0f9800317c6160c20582368007000c08f803d02ee185435984ab018a130c1bd84250a3a00bc2a38113089900f600181f3023e00f4062c4ab0a3a0874256403d82a2002430a86f901422e3c5c880c50a2600f40fa821f172907d6464855729e21b5c254835b087103160a88553001211841d1846d0a0a09bc1754003823e160c0a880c5076a07cc08f86b3045e12ac260851d044207d4243800309121a8436983b306f5031608f80c483e7185c104811f00461acc28e84ab0982031412a821303ea121c0018489130607cc0a6844c800716e486b8885110e2ad43eb949b0006475a0fac5b904e2130c25c82110fb612fc434828721ae1222062c4c10a3a16e425586b309021b64143828d097e0314258411f8d660b4c1f4844308821b6437081f504be09a4255847b090e08dc118811f096109a616983e908821b6435981f508721c920fac269050e0a3425584c1098612fc0fa84b08883185c22043e987d2110e2898bff0e56110681b844c87d30b4c1f4826b02a2557c11b8581068e039c14e86d308850fa60a887fb0b010b4e16981f187d200341fd81f085a707c405b8e1706520b4c220410b8956042c26145958a8e12d41d5837a846f054411b459182a216022c7c151009a0c122c6c151001257fa2c3c15119be213459443cd889a096e1e6825a8b07095414ac4ab052a14720eccdcb0311002e00581d888e3002c23840b5801602d22c0c00b243911560058454821f002c08741f7801607da1d0c00b0741038600580e08733002c1cc41d580160752180c00b060105de00581768067002c019433180160cc21a1c00b068510260058408874b002c1d242ef80160bba1c0c00b0701102e005840a87e7002c1f942178016085a0b5c00b02d50b1600582c48227002c0894031801600c2052c00b0149034600580d08573002c15c457f8016375a2bec00b178510e600584388af7002c616425f8016097a10dc00b043515c60058e068adf002c4b5456d801635822b4c00b1b75070e00581c28ac7002c6da455d80163a7a2a8c00b1d35152e0058ebe8a8f002c83145438016408a2a0c00b0ec514ce005875c8a4b002c3b04523801636f2290c00b2055147e0058f768a3b002c7e7451b80163f1a28cc00b1e69145e0058f668a1f002c6d0450180163c5a27fc00b1b7d13f6005902689e7002c7ef44f180164092277c00b1d3913b60058dd889d7002c73144e780163f22272c00b1eb1138e0058dfe89bf002c82744db8016388a26cc00b1d85135e005900289a7002c7a444d180164012264c00b1c3d131e0058eb48987002c75144c1801641b225fc00b1fd912d60058e3e8963002c763429584c611ea0f8c00b0529045e0f88116895b002c82841a580160692255c00b205912760268cb6893700240268ccc892b002c7b8410d884e0432246c00917010ce618182c7067112260059070890f002c804444d80163c72225c00b1ed10fe60058d74821b002c1dc810c87670024a3d425580160fe4a1f4237838209520cbc19707c61132118c00b04123a142f687eb1c7e112c118823707651136004844c8907002c01f828d021910fe20d8041087d1206005810c88ff0f6c13441d18b92074223dc00b20dd0996005826488eb)) (q (ReplayFast.packedGroup 6 0x3cc07a810b052a03a411982b7004a00f400281970572052c24b802081eb00f4002810b08365c52079c10b052a03a4119803d000a065c128843f083603d41b08105075903a60858295007a00140cb971506520fc420d80e907b6186c23d8217000a065c034802481d3042c12883a0807b00140cb847b021600cc048803d08060f5c1a183310082120c08885430a4212ec142881d01fe149c279403d821600140cb8033012210ec280400588f6042c04a803d0426023c064800b03ce02e405982630b965aec2108005034612041cc8470800b11ec00580c90bc6191422a83590e2600141c080f309e2096407484d684c7025410985950049079e01e808f0426009404a847b0216079c1318cf50d8606f21c0c2f5243d084e04a803d042611ea131c47b09e20e0412c8e1709ad084e000909f0a224f540e3403d812a042c0a5803d0b2a160c1098024842f136c12c84c88427084c94583da83cf009408583310702098c1d786f9042d025604a84a10297042c2c18e1704f9025604a8001094a127c1cf4095821612cc095847b07460f3420781c7012a4cdc0a54095818e02540f343a3821600fc105439f804a11ec085808f0746385c67a839f056d0e8e23d82170d8212aa131c33108f60eac0de410b816e042c2be41558a5618ac17a81548217042c1d182630216000424f8e310849098e1f2810b07d2129c13180250b0633d40f943e982620a3436f43a3874604c21f2c5c70c5e042c1d181310dae5adc1e6c49f00010e8e04c83fa8217065c08583a2876715841f785408747029c276426388321b5c1d1425181fa084c1319715083a11ec198825904a10eb623d833104b258cc264426381fa084c1e68001075a02441ea841d213e11ec012826308060eca1eac0fd2e290eb61e68001020a03f42a584d9075a009484f9714879b03f410983a3074b065c25584b50b06041422484b0874712641d28024873f096436084d0856f136c1d184fc84a30ca4264424380420992045c08b04d5003e00782b105660942081c1330206065a097c12f073e065a0ecc1d90485032606486c30d6e1482064c0c909e108ae15b822b08950ed6114844a87670cc410b83ad0a350eae1c082630756146a1d1c3ad0a8507ce0f983a4870f046c1c34237873600920cbc197046d0e261f5801a858b1444012423bad3a0092047c02d07c60024047823b2dda0e22052c2c5014905ee288839b283205ea1c5c63d04a505460a8849a80b7054402d40f182a203c2066c151019908b60a8822c83df05440f7437982a211ca1b7c15108b501fe0a8807e838f05440e340f382a203ca0eac15103a90d8e0a8836e835705440d5413f82a204fa0f6c15103d90afe0a882be83fb05440fe41b982a206e2182c151060909ce0a8827286270544189431582a20c520d9c15103650d6e0a88f4e83b705440ed430b82a20c2a197c151065d0d5e0a8869681df0544077433982a2562a191c151137d0c7e0a88906863b05444e3431782a2332217fc151197d0bc60a88b1e85df05444dc42eb82a2332a16dc15119a50b4e0a88b2085a3054466642a182a2336a140c15119a909be0a88cd084d3054466f425b82a23362129c151198d09460a88b6e849f0544639424782a22622122c151188d09060a88c42847b05444ea423b82a22c9a118c151161508660a88b2a8383054463f41a782a231f2087c1cd0396086411e801a810f0704012403d807a14dc298853d021e108c0d380870385069e1e486170e6a1caa087c10f17c6069c0a880cf00b609920d3c03d0836069c36e8481012603a20d3c3c90836111434a825302a2043c5f1805b0311043eb6b803c80930c84173403d847600f4024815107ea0c7c0d387ba809300f40878230807b08ec12a823b083e106401e82410092185cb2940498a5e012467781cb0e6a4ce498e82d0809301ec024424197c608da11dc10f016d00f608783c9007a1064067403d821e0f2401e82318ada0d8c1f287ba807b043c1e481c30e3a198c01e82450799043e08784230836108411881cb0bb20f2411d824105ea0a042978535088a18c4373929e84831a6c11883c90c06106c21186da84771cd4118c10f0846120404a83ee821f108c118831f021d08c62118415084214fc0a881a707ea15a2110c151009a338210fc2e50e51084e11d821187aa00920fcc151001231d20fac5290a7214920e0cf8d1f120ea47c041bba57a00920c9c1730a92507c0c984dd09d225942bb41b7a23648b43ac419ba74606543e583ab0bfe133a0c1c24708ba158a0abc5590b11050e0a88ddc822f054423184591989039612f81c30ba619c2055c2bb01550386321847a818b039408b40a3861a019c014402580120092042c151036d009606283e30ae6018c06291c9010a05440708b1d018a0094a3c824e804b05440708b1d068e05440628be3196202a40708b1d197615541508025088e31c40bc8733178e26343de86ef0146469425b8cb4810b054465c814302a2038458e8a8b018a0f8c3fd801b0336021422d84da8287054406280e12e162c72070c1511976054406283e3197a054444d8c70818b054406282512dda038209dc1dd048103860a88009196d036e3fd801a8157192423d402582a20d5a010c1510381006e0048151003611841d18ad524920cb4010939d02a22b540fc92488043) (q (ReplayFast.packedGroup 6 0x3604a809304be033c22a8087006615041f7800d013a042c00e802500a203d42e682f50c0e07aa028c3a900a10076049825f006615041f7800d0e761cf4067845501220072052c07b000102462e6831b03d50076043809304be15fc019854107de003428a8455019e025404e801d094a4b8200ec2c309f200740968000803b097c00e800d08aa1354048808f05fa1b6c145833c813b1cec39e85d9071e0f2417a831b00f6080a04ac093019e021c01980950a821ce438e809f093e0bf204ac1f5019e00cc2178f630129024e0668087810e024c0c44091814a037c0484093810e024c04e8e17041502760008087015e0a5404980b9016604a40e4807b031200cc1f78275013902be04980b9010e02cc0578107076502be04980870066120420283f50a820304057410787da082a043c093010e02cc1fd8087012602cc0008401020e04346e5833702364bbc2c84087812600040948035060e109c2e98dcb00f60f84a348086820f00fc206409384ca0c0408383f901260602083c1b503e1024e31783010ba605ac01983ff01261cec3a78340820b067c0d0827e81cb1c340f4409599de1c641fa403f8396073c0864033807e157c2b080e517d6025408281070066009407a83a9021715440e2854281eb13f40e2855c8067158404a80e5007e041400080f50a52156c08382650242097c22b852d00f600cc17e92fd035a024414b808e820f00fc2b080e5000203d470b81270311041607280fb87c2000207ac03f0ac2156cb8a8242807f03942b0803f00fe15f201fc0e50ba6158404a855b0a5200fc218809708ae023c19584510121039612a855b0ac20394b8a81d481cb031406780cd824e0002062c25504150296012858d08de0c1204ac561012a0294b8a40c182520002052c00102520dea04ac561016e15f4212807f812e38c2028c4d5025a025200ac00900a200540d58269022606cc2a49279034d014600a80a5062601fc06080510a260294062848b019a0394850852907ba0c2c00a81ab001243040d981a703b6483427081de8183014428980a5018a122c06680e5220600241298313032e02a423b84ef02f65c3406040e58d4e0e6c075828d28320392066d15300a1031602880c5036630940528313002a01fe03f8314818b063c028849702ae021402880c523aa0c52028c009034e031418a80510ee206cc00a81ab019a0c2c4ae40cd818a0c540288771036600540d583350e6e124c1f3934b0fa60da45fa4051801202941898025032e11f4062831500a2094c054838b00d2096c13096ef02e901460cb8025090a01448f540c5814a0c4c00a807e814b002414c8be3062a0c2c1299173004a03140cb8003014a096c1ad837d05b240d2062c00917c6094c012845909520dea052cbe30a26155c88987132402051c50d814f2bba029204dc0a90552568a00ac09b01f6002412283e3022606cc134854906c6362c3ba95b90626033433e831508ce065c0c980cb018a0de41c1801b260e0bf40b2815f069e005402f812e818b0f8c00482690136362c0668197048a044c0d981d70706006a04dc00901360f8c134800906220d9c03586ef226e096a04dc09b06c60d241a2409b86920024012809b06260f8c13485490a0a15e44379287022606cc1b180cd032e0ddc18a83c7124a032c00d835103f6031204dc00904a600241f18269004a0c4c23c85490a0a15e4436911b022606cc0b98363013603d417e8587065a0804389810727c20412083c18d054d04161e380cb02e615240a28015240e017c1af819681eb009400d83130bea002413484790a9214142bc886f23764a1c03691e2813700241f18269004a1524282857910da17fc12d835b099d01fe07a81970ae6026c03f8062813706ac00481b303b6056a03fc0f500fe04141b18163068e0dac49c809b03c603a4172410586c603d40cb81ab00fe0934082836f01b504160b183470d0e1fec181801b06d624e4143806705ca0204714407f80fe02f207ac1ab001204140d880f4820b06ac004970301eb06cc0b681a681e707ec0ee80e9064e09e40ae40f189160092074c24d0059031ea7f8314812f025c3868002812f14cc0a48583012e15f40838724812f306c8248dca81270ad420b826a805f002413994ad062d00b62d3859f0b3216ac1b6848101260e64a5881c3012e0a6c14e81fb005e00d4a3982fb0e56167c2d585a709020cec016835d038600d4a39801b012e18b41cc8599046a187422883c3018e13ec2b580911fad031e2cf85ab0b4e120419d80e9005900be0e1803528e60bec240859f0b320e146ce802f09f64a6c0e1803528e61caa04bd45508020f12049d4a90083088c00d403d9f0a3e1c35c8f5c806713e427a83c907c20f42002c32f03d9000608580050002010421181ff0ba20e4c25e850d081a031c1838093012e00f401984f7073a0ef40aa83f709961ca201ec2bb080e0bd407840338216001400084232e2a07fc1c9850d006618643a383db04a900ce0858005000207fc21184a70749000601e8033000103a628783bf1d221af4291409183fa0c1422e800905a100ce01e8033000a042c048812b22660cfa048c513000a00cc01e82f327aa0aea01ec033000a07cc0f08024806700140858197007a00cc048840304a900f6002816f0215001601e810b052a00fc00283d6807b) (ReplayFast.packedGroup 6 0x4ec05a806f1c8e01943778713003e140c09c9345018218ec32180c3262e0272032c3e3016e1cbc2aa813b00ae01bc723806529e2007c0508573022a06e4040816680df012c23b847d08d6030c0fc815707ce08dc967808480cb015c289872900765134072805301f9015e289813b00960f8c05b8573013e047400a8065003e155c071858502aa03040ac805703de04542aa81b90e2601aca78825d01c9015e28983e3016e012c04f811d002a019400f80e30aae16140aa80c102b2049c359856b016a205c19981b900de1c4c88994f100d603cc02b406587c602dc04f811d0096144c09d806500ee01ec039801b03020584157830d0052026c0604161802a06242a683e3016e1cbc02580b5014205540738157070e030c27c8161022207e42f782928143140c25b813b07c602dc2b380c103de05640b487b10f66203488d829f07ba061406180a11445060604f806500ee04740c084c50a2602d4a26818d219e165c2cc821e831b027c262944d023a00540c4854d0a2604ec0ab815501821ca4377813880cb027c08e8015031213140c680c30ab2055c0aa812700ca10a4216803b0ba20462032c0c1002a153425b83e3016e1cbc02583dd07ce07e4343839708c610f4032884903de23341999614831b027c08e80150312153428184c500960f8c05b83f10c860dd423788bd03f2062c0c6867d01d640cc22884530d760f741ca83b0831b027c08e83f100961acc23780150c860dd40c484c5031641e4aae81810a2602d483d862905ca47ec394418b8076044a0c4c04b07c602dc011815f02ba030c45e81f883030f8c05b818903710476899812d25c1027e09d809f023a05346fa413b80960f8c05b805f0302007c09d811d03720624970802302be0574061910d03f106260e980148277019c00d80690302007c02f8001010e061c00a8741027606e20c3c3e30ae60d520c0c05f0302030c04f8069006623220c0c50b00be012c1f180b7016a011400a877f03f2027c034806701e208dc00d80870049027e1f180b5008a00542b9811d022a06e204dc155031501f600083888097012c047910b0005012e047829903f22f8c061807d08be0f7c00f863d013602a4162807f06e6012c42180fb0dbe0854088407d811e0a640fc8be301860f7c1f180b700fa159c004815b0302007c281809f058a162c9ea8155002a03040f781591efe1e140dc87b304ee017c08e4181811e056c464412b825611ea0a4cbeb030e433a04cc6290131047608e910b003f002400f40e382ba057c0fc877f0185037606e80e305ad047600080090712140c092811d07c602da08ec503024a153c25b8567023a023c0ad8be3053201f492180c303f205541ef809f03de203407d88510cba0842092c13f009a063406082fd014206041e3411d832603040f78189023a0494011815f0512030a092c5130002153c28184b725c200fc0a480a101762234061837306ea0b54086823703f104762b380cb023a049496692e10f9600540a485ff05d20a7c26783dd01860dcc5114189832e032c07592cd03f21f2c0db8188832f0004281812f026a028405d8023111a0dd4061419380020554073812f026a02ec22b802304da030a0c6c04d26d203020c5c0e72a150626061815f02ad028e15680a28303032c0974137807e04dc07382fc81f303e496c417d804a545c086417b819a021c3944175846e113a07ec0fd2e2505be07e862682cb03f47cc402181fa0082042c0fd010904de09b8196826704cc0cb4135826a065a083c107032d01de03b819680f701ec0cb407380e6065a05dc0bb032d057e24f819682bb124c0cb4125824a065a08ec11d032d056e2548196825b04b40cb407580ea065a075c0eb032d039e073819682ab06c40cb407180e2065a071c0e3032d02c60588196809f013c0cb4127824e065a06ec0dd032d048609081968137154c04d414f83b20602055c3f10155052e00681c6822b1d1408a41498ece08b2009c00d002502fe00680be808b15c40224131801a0fca095c00d057504a600683b8823700340a44119874e0e42089c3a7071900961ec802482230f44012410d87a60092085c37f0049041e247802480ef01dc01241058782009207dc615004901ee03d802480f301e401240f587860092072c3cb0049037e1e7802480e701cc01240cd8a2a0092061c009049d030600482308173002418b40b78012070205ac009048d02ce004823c815f169c1b240a58e66062a04fc459023100c622a8030813b058c1b54099801a0ff204ac00d02f9024e19981590002572402f93b51025024600481a90282007a043c61b0049008e01284a5032d004e00991c9004501fe251802480fb1cb43978015001a0922019c4970049002e005847a803b2fac3858033003a011c99787e0803b2fac02385d92882580c0198cf503960034170801d0a821814113401d99ea00cc2ec81cb003900ce5f5803319e900fe09881968067143445b400d801a00cc01f840904f900fe05b800d801a065c01f807d0c5e030c04c81a480fb15f401fc001001a01f4000807f007e198c086834b016a372a03fd715001b021c066842500020034043812d25c10036006808705fa15f4939809f00fd01460ce8104803b181417a400d8126007400680cf014a039200ec093019e0254043802519ea042c02880fb01e9)))) (q (q (ReplayFast.packedGroup 6 0x44c15280130496009c023804d00960cb40fd820c809b002412b953305e1012e0038009032a0a84970889b0029011e004846f05e206a4002819a80830b1411b817c8057000400484e7037a2254015400f800e003c8998014801f001c020815f001e011c024c3e3000d011e003804703521c4c88994f1028e466c035404780120c5c01082f1027a004a007c007008205740048003000e01040ad808f00460574007910d0087023c003800905d60f8cb4b82a0801f001c020815f02b6003c00385570a161d1401b808f03ba03a42ba80e08083490c003403980120bc413381a8806f052c09540358216531a014c00701f6043c0164021800e00840148035011e2ffc0b280fb1ac500d600383e3005200848e48015002605e4004833902c654644ed82dd068e059c49c8039006a020417286ef049a43c411288c3078a1f1492d80908053026c00340218002058ca8c80210036088c0f1809c804300040b1951901e5001e003804d0b21001e02482bf0ff6006c01480070042019c271400780920afc00481430a5a001c1a383570ff6006c0b1801500520c740738037013a03b41208063040a373c02e874101fe0b8ca038280806f002400380150052000402482bf028614b401b81e3008e010c12094d70e820a0201bc7fb008100a601b806100b204b40938049057e0024073831d068e058c0a18357005214b40b8853b02fe012c01d94d708520a041a9858e8097058c0048347063a03b402a820e806f012415f8009063a00dc0a1809d2a09007612582a4800f012415f92730012012415f831d02461c3400380810139001e028801b000e002402482bf02460884030870d00b6163c025801d00c9012e2a98009012e023c009873702f24cdc14084b705120b54066804b05a1019602482bf02460194067834702c61c1c04a40658012012415f812300c2003418e804f0139016e006805b017604c4068813680a3012415f8123001a0fac02c800900920afc030831d00e201d4028814280c3008402cc007003601243fd82be8093063c2c840038ae60f8c031804900260f8c16d872f00b20b4c04d8003011e0c8c0bc814113b60bfc04e834702c624e417380d880b30f8c16d803d0093472413740038006012419180590a262f8c0ad82ff005a23242c582eb02aa0af41694059812e0b440a880c705a5012604b826f00920b440a894ff05a501261918be305fe00b431e806905d61c4c99c8165096900f644d8012805b000c289807f01f61b8436f86290d36087a007c01b000f26cc039800f005a0824003968f07c2179c01c81cd08fe5abc141824b009200c2003c20900e6003c01683f9007a001c269403dad1e06d41f085e70b9a073416482c705ee0be404481bf01ea2afa016c06509c9003e27280730bce00f424085c7039a0824030805900ee00b413d81c3006a01540a7806f000e074416582c90322009c00780b080df3d1c10e8f3080b301cc01e84810b8e070c104814f0bce0734147806f005a0be40e8827b03220b9c165800f009e0162030c073007a12042e381c30412053c2f381cd046a1b5c04781bf0562041c06680b1009e35340308321141d01866a582291ae100f603985e704120a1401e812f0206018406f403d807a56b4062828704e201cc11a86dc807b0314143827100e6023c1118235007a1b0c35e8f8e80ef0c6409a407384561392032c3b509c5001e037828f0522053c27282070af6145c22584c70456147c114821d011a189487984e30a321fac3f687ef0b9a1fe43d18879000e097c03284ea800f147c6e5823508f61254064843702121a3c06a8593000d01be2b7801280cb040409980df0dae06fa030c0cf02ee015e2e381be809708dc083810c808b12141f38be301323442019c033047500a603b807304fd00961f381748027004c09f804d0182152428382df0249007e00680bb017d004e1f180b700ae007c012850900260c3400d802901261fec0604029803e004c186801b005202d4079401380ae012c009802501a6028410481648053012c02b802508fa007c00981b90612137a012c0570096007c1598013004a006c186806f2039009602b8013004a030c0ab87fb0109009602b804b003e0acc1f180b700264b8400a851307e211dc54881f9046e0114014830d0036021c0bd8025022201ac2668079029100a602b804b003e0acc1f180b70026144c09d856b005236bc95f80c0808b004c970801500ae012c00f82b307c602dc0dc83092a460182009c0570096007c15983e3016e144c09d856b016a0194061801301e207e40cc8a91018200540b18045239205346b78df5020a13ea009c0650186012c00f86b3016a027c00d8013002a02ac050830901e606e2050c01f07c602dc02b804b056604ec01480db0181027e00f83e3016e015c02582b300ca1acc0b780c308ae04ec051830d0bea030404f88a70d9e18ec32180f90436005204fc7b9106247da032c0570096007c15983e3016e00cc24281f903321a1c060823901b5007e00f81870029007e1f180570ae604540dc801f0142019404f83e300961acc019848503f203bc1f5801b056208e2050c45707c602dc397804b0d66366432280ef090a04aa032c3e30ae604540dc805700ca027e06188ed0095019602b80b5006603cc0b2401f87c615cc02581150372155405b872f00ae) (q (ReplayFast.packedGroup 5 0x4600e801f0776006c00382090022056c36f869b05ca4d82008c0190022020c087401f800e007c8e48014803f023c003801b002e249441585ff003e470a00ec01b0016005c0078009003a045c036837b025a12d200fc00b002e10cc37787131cae010c0d4401d88aa006c007800702b6261436e8695003e033c093801c803f079413d8513015d0076240828701fd006e00d81dd0016005c003800f0042002403e805f024e04b4038807502d6033c0e1863b0496004c0f7801d0cfe007c2ad80150e661d2c01c84ff01ad007e84b8006803b142c2ab95dd05ae184ca63400b800e0f8c00980070016009405d815f02d6007c285834d2226007406e803e803b1c4c0298325003a020a00fc0250176001c00b8be3011e00ac2b2800b08c6007c0af8027023200ec01f402b8b2e166c11f8030803f05e4003855902be002400f8429085600541ee863b0aaa0ce43a58563106d009e0128021001e001c00b8be3011e002c231815f059e032c0908e47006601b41b9801b03ba00aa005c0250176001c0af80170042002c0248013007e032c0b5803500660dcc013842a806b037401a4033800e2f8c047803304ae133c42d87c725c2214c00a403382da4b3489a80328017001c01280bb17c6023c0af80270856039400540338012133c1504027825200542aa863b00261ccc0d7874a804b001c5f1808f0ab2057c00b800f001a000400a81270c8a11ec0128463006500960068475011607da00bc007001e00840048049002e155c013815d0532023c01b8041063e0094178804501624b843898359002a53c407b841301c10116075815d007e142c389880b29e10096075815d0aae009405d936f007e0d6400e804a806f001c14c815d000200dc0908127008a589a020c00702ba004c00392e1002a15548898147028a1c4c14c808f0012226c42980b30f8e0dc446286ad00d6588c9c380f305460c5a013c0070012000a00bc0070012000c0248021000e057414c80eb011e009c00b8001007e02ec027804100da011c723401781d6001c0ae8017058a08dc9dc844e802f003c093816b00be08240038299011e03ac0ae80210bea012c01b818b00a2020c00b85450cfa1ab4026863b019e07940df82c0809b00240098047009a1b1c0ac889d114e4c7c3dc805480a3062c0038299006e023c2fa850900be008400481e3023e070c0098047009a05640288453072a0edc4148833263e1e3402ac2770541014610486ad050e015c2fd404b8ab24dbc1f392df0105009e075800705320574024800f003601f402f8075024e01ec038816b004e1564b1383e7258e0114214823f0231009e0478021006e) (ReplayFast.packedGroup 3 0xf8c18b9133007a0052000c0070002008c46480070002008c970801507c60014005801700420024014808f001a08640a982f0801b001c00b800b07c6000401192e1002a0014014808f0aca002400680b905420294009400d82da004a002c001000e008c9708021001e001c00b800b002a049c0b58001004600241f1801303de00b40478183000900060058017001e00840048011001a0004185805f024e04b400c82f102e6056412e4019815a116427740118016007431d801f0236005418580110da2563c003815b002e008400481ef06720062002c00905e206a40028eca803315943a5837b09fe122445c84351019))) (q (ReplayFast.packedGroup 2 0x8404280070012003400183e32266117c1ef8015092a01fc047802f061e1cbc1668838801b0a64078808f08ee1252002c0010042021400380090a26001400688eb0006002c176800080170084004831f00150036002800905de002e000806900420214079816509c500160108009000e000404281bb05e2) (q (ReplayFast.packedGroup 1 0xc0028be3011e0aac05e4005800600041ea80a70985000e002800b000500160018001000a02a42a9817302b242bc8ee400380020014054855307e2) (ReplayFast.packedGroup 0 0x1045e001a000c0070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36516 : (runProg 6 (evenMask 217) (s36516,get4 s36516 0) p36516).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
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
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h10 h12 h14 h16 h30 h64 h76 h78 h87 h88 h91 h92 h93 h124 h128
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36516 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z3 1)⟩,⟨(R u91 Z970 91),Z4674,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1959,Z5480,Z1959,Z1959⟩,⟨(R u124 Z2659 124),(R Z6773 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z190,Z3773,(R (R Z7839 u64 64) u128 128),Z190⟩,⟨(R Z1147 u88 88),(R Z4853 u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2075,(R Z5717 u93 93),Z2075,Z2075⟩,⟨Z2790,(R Z6961 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z356,(R Z4211 u93 93),Z356,Z356⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),Z5241,(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u43 Z2244 43),Z5806,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2975 124),(R (R Z7238 u10 10) u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4464,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1769,(R Z5363 u93 93),Z1769,Z1769⟩,⟨Z2479,(R Z6304 u88 88),Z2479,Z2479⟩,⟨Z3321,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),(R u65 Z30 65)⟩,⟨Z1002,Z4714,Z1002,Z1002⟩,⟨Z1987,Z5502,Z1987,Z1987⟩,⟨(R u49 Z2687 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3828,Z247,Z247⟩,⟨Z1212,Z4872,Z1212,Z1212⟩,⟨Z2091,(R Z5741 u93 93),Z2091,Z2091⟩,⟨(R u87 Z2823 87),(R Z7005 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z384,Z4236,Z384,Z384⟩,⟨Z1563,Z5270,Z1563,Z1563⟩,⟨(R u45 Z2311 45),Z5834,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3021 u27 27) u60 60),(R (R (R Z7271 u10 10) u64 64) u128 128),(R (R Z3021 u27 27) u60 60),(R (R Z3021 u27 27) u60 60)⟩⟩,⟨⟨Z753,(R Z4537 u93 93),Z753,Z753⟩,⟨(R u107 Z1827 107),Z5385,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),(R (R Z6458 u30 30) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3384,Z7412,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R Z7693 u92 92),(R u65 Z68 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4783,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2020,Z5611,Z2020,Z2020⟩,⟨Z2746,(R (R Z6862 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,Z4893,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5762,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z7139 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),Z4292,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1606 87),Z5292,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨(R u109 Z3145 109),(R (R Z7308 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4564,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1870,Z5417,Z1870,Z1870⟩,⟨(R u49 Z2530 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3454,(R Z7445 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3735,(R Z7777 u30 30),(R u12 Z149 12)⟩,⟨Z1107,Z4807,Z1107,Z1107⟩,⟨Z2054,Z5639,Z2054,Z2054⟩,⟨Z2773,(R (R Z6920 u16 16) u88 88),Z2773,Z2773⟩⟩,⟨⟨Z331,Z4012,Z331,Z331⟩,⟨Z1341,Z5207,Z1341,Z1341⟩,⟨(R u43 Z2217 43),Z5782,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z7192 u10 10) u92 92),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4354,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5316 u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u109 Z2363 109),(R Z6068 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3208 u128 128),(R (R Z7339 u16 16) u88 88),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z924,Z4608,Z924,Z924⟩,⟨(R u45 Z1904 45),(R Z5460 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2600,(R Z6732 u16 16),Z2600,Z2600⟩,⟨Z3501,(R Z7504 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3606,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z989,Z4685,Z989,Z989⟩,⟨Z1966,Z5486,Z1966,Z1966⟩,⟨Z2664,(R Z6781 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1188 87),(R Z4858 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2079,(R Z5723 u93 93),Z2079,Z2079⟩,⟨Z2801,Z6969,Z2801,Z2801⟩⟩,⟨⟨Z363,Z4215,Z363,Z363⟩,⟨(R u12 Z1425 12),Z5246,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5813,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R u124 Z2983 124),(R (R (R Z7247 u10 10) u64 64) u128 128),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4514 u93 93),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1775,(R Z5369 u93 93),Z1775,Z1775⟩,⟨(R Z2485 u128 128),(R Z6316 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3328,(R (R (R Z7387 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R (R Z7656 u30 30) u88 88),(R u1 Z36 1)⟩,⟨Z1006,Z4768,Z1006,Z1006⟩,⟨Z1991,(R Z5598 u93 93),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R Z6826 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3842,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1216,Z4877,Z1216,Z1216⟩,⟨Z2095,(R Z5746 u93 93),Z2095,Z2095⟩,⟨Z2830,(R (R Z7026 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z392,Z4246,Z392,Z392⟩,⟨(R (R Z1570 u78 78) u93 93),Z5275,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2315 109),Z5841,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u123 123) 124),(R (R (R Z7282 u10 10) u64 64) u128 128),(R u124 (R (R Z3102 u92 92) u123 123) 124),(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩⟩,⟨⟨Z774,(R Z4546 u93 93),Z774,Z774⟩,⟨Z1849,Z5392,Z1849,Z1849⟩,⟨(R u113 Z2516 113),(R Z6486 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3394,Z7419,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z87,Z3684,Z7728,Z87⟩,⟨(R Z1068 u23 23),Z4789,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,Z5616,Z2038,Z2038⟩,⟨Z2754,(R (R Z6880 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1284 91),Z4899,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R Z2178 u10 10),Z5767,(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨(R Z2862 u64 64),(R (R Z7173 u10 10) u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4329,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5297,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5871,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7323 u16 16) u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4571,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,Z5435,Z1877,Z1877⟩,⟨(R u113 Z2550 113),(R (R Z6626 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z7455 u30 30),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3756,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u12 Z159 12)⟩,⟨Z1127,Z4812,Z1127,Z1127⟩,⟨Z2058,Z5646,Z2058,Z2058⟩,⟨Z2777,(R Z6928 u16 16),Z2777,Z2777⟩⟩,⟨⟨Z335,Z4026,Z335,Z335⟩,⟨Z1351,Z5213,Z1351,Z1351⟩,⟨(R u43 Z2223 43),Z5789,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7200 u10 10),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4425 u93 93),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5325,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6170 u10 10) u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z931,Z4625,Z931,Z931⟩,⟨(R u109 Z1924 109),Z5465,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2613 113),(R Z6749 u10 10),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3519,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3615,(R (R Z7633 u88 88) u92 92),(R u65 Z22 65)⟩,⟨Z993,Z4692,Z993,Z993⟩,⟨Z1972,Z5492,Z1972,Z1972⟩,⟨(R u124 Z2669 124),Z6789,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1192 87),Z4862,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2083,(R Z5730 u93 93),Z2083,Z2083⟩,⟨Z2815,(R (R Z6973 u30 30) u88 88),Z2815,Z2815⟩⟩,⟨⟨Z372,Z4228,Z372,Z372⟩,⟨Z1477,(R Z5261 u93 93),Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z5821,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z2987 124),(R (R (R (R Z7256 u10 10) u64 64) u92 92) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z738,(R Z4524 u93 93),Z738,Z738⟩,⟨Z1781,Z5374,Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,(R (R (R Z7394 u16 16) u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3658,(R (R (R Z7666 u64 64) u88 88) u128 128),(R u1 Z42 1)⟩,⟨Z1018,Z4774,Z1018,Z1018⟩,⟨Z1995,(R Z5602 u93 93),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z6843 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z276,Z3855,Z276,Z276⟩,⟨Z1220,Z4882,Z1220,Z1220⟩,⟨Z2099,Z5753,Z2099,Z2099⟩,⟨Z2834,(R Z7055 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R Z402 u88 88),Z4251,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1576,Z5281,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z5848,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3113 45),(R Z7294 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z812,(R Z4551 u93 93),Z812,Z812⟩,⟨Z1858,Z5404,Z1858,Z1858⟩,⟨(R u113 Z2520 113),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3432,(R (R Z7424 u88 88) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u65 Z115 65)⟩,⟨(R Z1093 u93 93),Z4795,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2046,Z5627,Z2046,Z2046⟩,⟨Z2762,(R Z6902 u10 10),Z2762,Z2762⟩⟩,⟨⟨Z318,Z3886,Z318,Z318⟩,⟨Z1309,Z5195,Z1309,Z1309⟩,⟨Z2203,Z5772,Z2203,Z2203⟩,⟨Z2867,(R (R (R Z7178 u10 10) u16 16) u92 92),Z2867,Z2867⟩⟩,⟨⟨(R Z510 u78 78),Z4334,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1630,Z5302,Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R Z5990 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3191,(R Z7330 u16 16),Z3191,Z3191⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4582,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1884,Z5441,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z6715 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3465,Z7464,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z173,Z3761,(R (R (R Z7795 u30 30) u64 64) u128 128),Z173⟩,⟨Z1131,Z4833,Z1131,Z1131⟩,⟨Z2062,(R Z5708 u93 93),Z2062,Z2062⟩,⟨Z2781,Z6935,Z2781,Z2781⟩⟩,⟨⟨(R u87 Z342 87),Z4042,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1355 u92 92),Z5218,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2227 107),Z5795,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2952,(R Z7223 u10 10),Z2952,Z2952⟩⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5343,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6254 u16 16) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3237,(R (R Z7364 u16 16) u30 30),Z3237,Z3237⟩⟩,⟨⟨Z936,Z4644,Z936,Z936⟩,⟨Z1943,Z5469,Z1943,Z1943⟩,⟨Z2635,(R Z6758 u10 10),Z2635,Z2635⟩,⟨Z3545,(R Z7567 u88 88),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R (R Z7642 u64 64) u88 88) u128 128),(R u65 Z26 65)⟩,⟨Z997,Z4703,Z997,Z997⟩,⟨Z1981,Z5497,Z1981,Z1981⟩,⟨Z2673,(R (R Z6805 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4867,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2087,(R Z5736 u93 93),Z2087,Z2087⟩,⟨Z2819,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R Z379 u16 16),Z4232,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1492,(R Z5266 u93 93),Z1492,Z1492⟩,⟨(R u45 Z2300 45),Z5826,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R (R Z7260 u10 10) u30 30),Z2991,Z2991⟩⟩,⟨⟨(R Z749 u16 16),(R Z4531 u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),Z5378,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2507 113),Z6420,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3372,Z7405,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3671,(R (R (R Z7677 u64 64) u88 88) u128 128),(R u65 Z64 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4778,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2008,(R Z5607 u93 93),Z2008,Z2008⟩,⟨(R u113 Z2726 113),(R Z6850 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R Z1224 u23 23),Z4888,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5757,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z429 u10 10),(R Z4272 u93 93),(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R (R Z1594 u23 23) u27 27),Z5287,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),(R Z7302 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4558,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1863,Z5410,Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z6586 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3437,(R Z7432 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3713,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u65 Z126 65)⟩,⟨Z1099,(R Z4802 u93 93),Z1099,Z1099⟩,⟨Z2050,Z5634,Z2050,Z2050⟩,⟨Z2769,(R Z6913 u10 10),Z2769,Z2769⟩⟩,⟨⟨(R Z326 u23 23),(R Z4005 u93 93),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R (R Z1330 u10 10) u30 30),Z5202,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u43 Z2212 43),Z5777,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4349,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5308,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2357 109),(R Z6037 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3204,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3204,Z3204⟩⟩,⟨⟨Z906,Z4592,Z906,Z906⟩,⟨Z1888,(R Z5456 u93 93),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z6722 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,Z7484,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z183,Z3765,Z7819,Z183⟩,⟨(R Z1142 u88 88),(R Z4849 u93 93),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2066,(R Z5712 u93 93),Z2066,Z2066⟩,⟨Z2785,Z6942,Z2785,Z2785⟩⟩,⟨⟨(R u87 Z346 87),Z4194,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1400 91),Z5237,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2239 107),Z5801,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2968 u60 60),(R (R Z7230 u10 10) u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4449,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1754,Z5347,Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6260 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3261 u128 128),(R (R Z7368 u16 16) u30 30),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z960 u27 27),Z4666,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1950,Z5475,Z1950,Z1950⟩,⟨Z2651,(R Z6766 u16 16),Z2651,Z2651⟩,⟨Z3557,(R Z7574 u88 88),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3591,(R Z7599 u30 30),(R u1 Z4 1)⟩,⟨(R u91 Z971 91),Z4675,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1962,Z5482,Z1962,Z1962⟩,⟨Z2661,(R Z6775 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R Z191 u76 76),Z3792,(R (R Z7841 u64 64) u128 128),(R Z191 u76 76)⟩,⟨(R u87 Z1185 87),(R Z4854 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2076,(R Z5719 u93 93),Z2076,Z2076⟩,⟨Z2792,(R Z6962 u30 30),Z2792,Z2792⟩⟩,⟨⟨Z357,(R Z4212 u93 93),Z357,Z357⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),Z5242,(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z5809,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u124 Z2976 124),(R (R Z7239 u10 10) u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),Z4466,(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u10 10) 14) u16 16) u30 30)⟩,⟨Z1770,(R Z5365 u93 93),Z1770,Z1770⟩,⟨(R Z2482 u128 128),Z6306,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3322,(R Z7383 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R (R Z7653 u30 30) u88 88),(R u65 Z31 65)⟩,⟨Z1003,Z4716,Z1003,Z1003⟩,⟨Z1988,Z5504,Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R (R Z6820 u30 30) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3829,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1213,Z4874,Z1213,Z1213⟩,⟨Z2092,(R Z5742 u93 93),Z2092,Z2092⟩,⟨Z2827,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z386,Z4238,Z386,Z386⟩,⟨(R (R Z1566 u78 78) u93 93),Z5271,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u45 Z2312 45),Z5837,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R (R Z7277 u10 10) u64 64) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨Z758,(R Z4538 u93 93),Z758,Z758⟩,⟨(R u107 Z1828 107),Z5386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3388,(R Z7413 u92 92),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3680,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u65 Z69 65)⟩,⟨Z1042,Z4784,Z1042,Z1042⟩,⟨Z2021,Z5612,Z2021,Z2021⟩,⟨Z2748,Z6863,Z2748,Z2748⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨(R Z1276 u27 27),Z4894,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5763,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,(R Z7140 u30 30),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z449 65),Z4296,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1607 87),Z5293,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2330 45),Z5864,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3153 u93 93),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R Z5432 u93 93),Z1873,Z1873⟩,⟨(R u49 Z2531 49),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3455,(R Z7448 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3737,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u12 Z150 12)⟩,⟨Z1108,Z4808,Z1108,Z1108⟩,⟨Z2055,Z5641,Z2055,Z2055⟩,⟨Z2774,(R (R Z6923 u16 16) u30 30),Z2774,Z2774⟩⟩,⟨⟨(R u87 Z332 87),Z4016,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1342,Z5209,Z1342,Z1342⟩,⟨(R u43 Z2219 43),Z5784,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u49 Z2902 49),(R (R Z7193 u10 10) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4356,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z5317,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6094,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3209,(R (R Z7341 u16 16) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z926,Z4616,Z926,Z926⟩,⟨(R u45 Z1905 45),(R Z5462 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),(R Z6739 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3505,(R Z7506 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3608,Z7608,(R u65 Z19 65)⟩,⟨Z990,Z4686,Z990,Z990⟩,⟨Z1967,Z5487,Z1967,Z1967⟩,⟨(R u124 Z2665 124),(R Z6784 u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3799,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1189 87),Z4859,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2080,(R Z5724 u93 93),Z2080,Z2080⟩,⟨Z2804,(R (R Z6970 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z365,Z4216,Z365,Z365⟩,⟨(R u12 Z1427 12),(R Z5258 u93 93),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u107 Z2269 107),Z5816,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2984 124),(R (R (R Z7248 u10 10) u30 30) u92 92),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R (R u14 (R Z696 u10 10) 14) u30 30),(R Z4515 u93 93),(R (R u14 (R Z696 u10 10) 14) u30 30),(R (R u14 (R Z696 u10 10) 14) u30 30)⟩,⟨Z1778,(R Z5371 u93 93),Z1778,Z1778⟩,⟨(R Z2486 u128 128),Z6318,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3337,(R Z7388 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R (R Z7657 u30 30) u88 88),(R u1 Z38 1)⟩,⟨Z1007,Z4769,Z1007,Z1007⟩,⟨Z1992,(R Z5599 u93 93),Z1992,Z1992⟩,⟨(R u113 Z2712 113),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z263,Z3843,Z263,Z263⟩,⟨Z1217,Z4878,Z1217,Z1217⟩,⟨Z2096,(R Z5748 u93 93),Z2096,Z2096⟩,⟨(R u87 Z2831 87),Z7032,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z394,Z4247,Z394,Z394⟩,⟨(R Z1571 u78 78),Z5276,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2316 109),Z5842,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R (R Z7289 u10 10) u64 64) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z775,(R Z4548 u93 93),Z775,Z775⟩,⟨Z1850,Z5396,Z1850,Z1850⟩,⟨(R u113 Z2517 113),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3395,Z7421,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3686,(R (R Z7729 u64 64) u128 128),(R u1 Z89 1)⟩,⟨(R u87 Z1071 87),Z4791,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2041,Z5623,Z2041,Z2041⟩,⟨Z2756,(R (R Z6882 u64 64) u128 128),Z2756,Z2756⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u91 Z1296 91),Z4900,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2198,Z5768,Z2198,Z2198⟩,⟨(R Z2864 u64 64),(R (R Z7175 u10 10) u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4330,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u91 Z1617 91),Z5298,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2334 45),(R Z5966 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7325 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4572,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,Z5436,Z1879,Z1879⟩,⟨(R u113 Z2551 113),(R (R Z6669 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R Z7456 u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z160,Z3758,(R Z7787 u30 30),Z160⟩,⟨Z1128,(R Z4827 u93 93),Z1128,Z1128⟩,⟨Z2059,Z5648,Z2059,Z2059⟩,⟨Z2778,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z336 87),Z4028,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1352,Z5214,Z1352,Z1352⟩,⟨(R u43 Z2224 43),Z5790,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R Z4426 u93 93),(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5326,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6186 u10 10) u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3234 u64 64),(R (R Z7358 u16 16) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z932,Z4626,Z932,Z932⟩,⟨(R u109 Z1925 109),Z5466,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2614 113),(R (R Z6752 u10 10) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3521,(R Z7532 u30 30),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3616,(R Z7635 u88 88),(R u65 Z23 65)⟩,⟨Z994,Z4696,Z994,Z994⟩,⟨Z1975,Z5493,Z1975,Z1975⟩,⟨Z2670,(R (R Z6792 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z225 65),Z3813,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1193 87),Z4863,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2084,(R Z5731 u93 93),Z2084,Z2084⟩,⟨Z2816,(R Z6974 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R Z375 u16 16),Z4229,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1489 u30 30),(R Z5262 u93 93),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z5822,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z2988 124),(R (R Z7257 u10 10) u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4528 u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,Z5375,Z1782,Z1782⟩,⟨(R u49 Z2496 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3660,(R Z7667 u88 88),(R u1 Z45 1)⟩,⟨Z1019,Z4775,Z1019,Z1019⟩,⟨Z1996,(R Z5603 u93 93),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1221,Z4883,Z1221,Z1221⟩,⟨Z2100,Z5754,Z2100,Z2100⟩,⟨Z2840,(R (R Z7056 u16 16) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z403 u88 88),Z4252,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1582,Z5283,Z1582,Z1582⟩,⟨(R u109 Z2322 109),Z5849,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3115 45),(R (R Z7295 u16 16) u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z813,(R Z4552 u93 93),Z813,Z813⟩,⟨Z1859,Z5406,Z1859,Z1859⟩,⟨(R u113 Z2521 113),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3433,(R (R Z7425 u30 30) u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R Z7744 u92 92),(R u65 Z116 65)⟩,⟨Z1095,Z4797,Z1095,Z1095⟩,⟨Z2047,Z5630,Z2047,Z2047⟩,⟨Z2763,(R (R Z6905 u10 10) u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z321 u23 23),Z3906,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1311,(R Z5197 u93 93),Z1311,Z1311⟩,⟨Z2204,Z5773,Z2204,Z2204⟩,⟨Z2869,(R (R (R Z7179 u10 10) u16 16) u30 30),Z2869,Z2869⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4336,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5303,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5992 u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3193,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z894,Z4584,Z894,Z894⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z6716,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3467,(R (R Z7467 u64 64) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z174,Z3762,(R (R (R Z7796 u30 30) u64 64) u128 128),Z174⟩,⟨Z1138,Z4834,Z1138,Z1138⟩,⟨Z2063,(R Z5709 u93 93),Z2063,Z2063⟩,⟨Z2782,(R Z6936 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u87 Z343 87),Z4044,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1357 u92 92),Z5220,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2228 107),Z5796,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2963,(R (R Z7227 u10 10) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4432,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1731,Z5344,Z1731,Z1731⟩,⟨Z2435,(R (R Z6257 u16 16) u30 30),Z2435,Z2435⟩,⟨Z3252,(R (R Z7365 u16 16) u30 30),Z3252,Z3252⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4648,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1944,Z5471,Z1944,Z1944⟩,⟨Z2640,(R Z6761 u10 10),Z2640,Z2640⟩,⟨Z3546,(R (R Z7568 u88 88) u92 92),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R Z7644 u88 88) u92 92),(R u65 Z27 65)⟩,⟨Z999,Z4704,Z999,Z999⟩,⟨Z1982,Z5498,Z1982,Z1982⟩,⟨(R u124 Z2674 124),(R Z6806 u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3825,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4868,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2088,(R Z5737 u93 93),Z2088,Z2088⟩,⟨(R u87 Z2820 87),(R Z7002 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z380,Z4233,Z380,Z380⟩,⟨Z1556,(R Z5267 u93 93),Z1556,Z1556⟩,⟨(R u45 Z2301 45),Z5827,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2997,(R (R Z7263 u10 10) u30 30),Z2997,Z2997⟩⟩,⟨⟨Z750,(R Z4532 u93 93),Z750,Z750⟩,⟨(R u107 Z1815 107),Z5380,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3373,Z7406,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3672,(R Z7683 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4779,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2012,Z5608,Z2012,Z2012⟩,⟨Z2734,(R Z6851 u30 30),Z2734,Z2734⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R Z1225 u23 23),Z4889,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5759,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z7098 u30 30),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4274,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5288,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2326 109),Z5856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),(R Z7303 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4559,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1864,Z5411,Z1864,Z1864⟩,⟨(R u49 Z2527 49),(R Z6588 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3439,(R (R (R Z7433 u64 64) u88 88) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3715,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u65 Z127 65)⟩,⟨Z1101,Z4803,Z1101,Z1101⟩,⟨Z2051,Z5636,Z2051,Z2051⟩,⟨Z2770,(R (R (R Z6916 u10 10) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z328,(R Z4007 u93 93),Z328,Z328⟩,⟨Z1338,Z5203,Z1338,Z1338⟩,⟨(R u43 Z2213 43),Z5778,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2889 u88 88),(R Z7189 u10 10),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4350,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5309,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6040 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3205 u128 128),(R (R Z7336 u16 16) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z907,Z4596,Z907,Z907⟩,⟨Z1889,(R Z5457 u93 93),Z1889,Z1889⟩,⟨(R u49 Z2576 49),Z6723,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R (R Z7485 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z186,Z3767,Z7820,Z186⟩,⟨(R Z1143 u88 88),(R Z4850 u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,(R Z5713 u93 93),Z2067,Z2067⟩,⟨Z2786,Z6944,Z2786,Z2786⟩⟩,⟨⟨Z348,Z4196,Z348,Z348⟩,⟨(R u91 Z1403 91),Z5238,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5802,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R Z2970 u60 60),(R (R Z7234 u10 10) u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4451,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1755,Z5348,Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6272 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3262 u123 123) u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4668,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1953,Z5476,Z1953,Z1953⟩,⟨(R Z2652 u60 60),(R (R Z6767 u16 16) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3559,(R Z7576 u88 88),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,(R Z7600 u30 30),(R u1 Z8 1)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4676,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1964,Z5483,Z1964,Z1964⟩,⟨(R u124 Z2662 124),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z192 u76 76),Z3793,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1186 87),(R Z4855 u93 93),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2077,(R Z5720 u93 93),Z2077,Z2077⟩,⟨Z2793,Z6963,Z2793,Z2793⟩⟩,⟨⟨Z359,Z4213,Z359,Z359⟩,⟨(R (R u91 Z1412 91) u123 123),Z5243,(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u43 Z2247 43),Z5810,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R Z7240 u10 10),Z2978,Z2978⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z4468,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨Z1771,(R Z5367 u93 93),Z1771,Z1771⟩,⟨Z2483,(R Z6312 u92 92),Z2483,Z2483⟩,⟨Z3324,(R Z7384 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R Z7654 u30 30) u88 88),(R u65 Z32 65)⟩,⟨Z1004,Z4720,Z1004,Z1004⟩,⟨Z1989,Z5505,Z1989,Z1989⟩,⟨(R u49 Z2694 49),(R Z6821 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3830,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1214,Z4875,Z1214,Z1214⟩,⟨Z2093,(R Z5743 u93 93),Z2093,Z2093⟩,⟨(R u87 Z2828 87),Z7012,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z388,Z4240,Z388,Z388⟩,⟨(R (R Z1568 u78 78) u93 93),Z5272,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),Z5838,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R Z7279 u10 10),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z772,(R Z4539 u93 93),Z772,Z772⟩,⟨Z1833,Z5389,Z1833,Z1833⟩,⟨(R u113 Z2514 113),(R Z6462 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R Z7414 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3682,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R Z1064 u23 23),Z4786,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2022,Z5613,Z2022,Z2022⟩,⟨Z2749,(R (R Z6868 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1278 u27 27),Z4896,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2155,Z5764,Z2155,Z2155⟩,⟨Z2859,(R Z7141 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z495,(R Z4325 u93 93),Z495,Z495⟩,⟨Z1608,Z5294,Z1608,Z1608⟩,⟨(R u45 Z2331 45),Z5865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,(R (R Z7320 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4569,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1875,Z5433,Z1875,Z1875⟩,⟨(R u49 Z2532 49),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3456,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3739,(R Z7782 u30 30),(R u12 Z156 12)⟩,⟨Z1111,Z4809,Z1111,Z1111⟩,⟨Z2056,Z5642,Z2056,Z2056⟩,⟨Z2775,(R Z6926 u16 16),Z2775,Z2775⟩⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,⟨Z1343,(R Z5211 u93 93),Z1343,Z1343⟩,⟨(R u43 Z2221 43),Z5785,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2904 49),(R Z7194 u10 10),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4362,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),Z5321,(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6097 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3210 u128 128),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨Z1913,(R Z5463 u93 93),Z1913,Z1913⟩,⟨(R u113 Z2604 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3506,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3613,Z7628,(R u65 Z20 65)⟩,⟨Z991,Z4687,Z991,Z991⟩,⟨Z1968,Z5489,Z1968,Z1968⟩,⟨Z2667,Z6785,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z206 1),Z3800,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1190 87),Z4860,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2081,(R Z5726 u93 93),Z2081,Z2081⟩,⟨(R Z2809 u23 23),(R Z6971 u88 88),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z366,Z4220,Z366,Z366⟩,⟨(R u12 Z1430 12),(R Z5259 u93 93),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2270 107),Z5817,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z2985 124),(R (R Z7253 u10 10) u92 92),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R Z4516 u93 93),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z697 u10 10) 14) u16 16) u30 30)⟩,⟨Z1779,(R Z5372 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2490 49),Z6320,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3339,(R (R (R Z7391 u16 16) u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u1 Z39 1)⟩,⟨Z1008,Z4771,Z1008,Z1008⟩,⟨Z1993,(R Z5600 u93 93),Z1993,Z1993⟩,⟨(R u113 Z2713 113),(R Z6830 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3847,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1218,Z4879,Z1218,Z1218⟩,⟨Z2097,(R Z5749 u93 93),Z2097,Z2097⟩,⟨(R u87 Z2832 87),(R (R Z7033 u64 64) u128 128),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z397,Z4248,Z397,Z397⟩,⟨Z1572,Z5278,Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z5845,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R (R (R Z7291 u10 10) u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z776,(R Z4549 u93 93),Z776,Z776⟩,⟨Z1853,Z5399,Z1853,Z1853⟩,⟨(R u113 Z2518 113),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3399,(R (R Z7422 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3688,(R (R Z7732 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u87 Z1072 87),Z4793,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2043,Z5624,Z2043,Z2043⟩,⟨Z2757,(R Z6885 u16 16),Z2757,Z2757⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨(R Z1305 u93 93),Z4903,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2201,Z5769,Z2201,Z2201⟩,⟨(R Z2865 u64 64),(R (R (R Z7176 u10 10) u16 16) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4331,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u87 Z1618 87),Z5299,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2335 45),Z5972,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3183 u30 30),(R Z7327 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4574,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1880,Z5437,Z1880,Z1880⟩,⟨(R u113 Z2552 113),(R (R Z6712 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,(R Z7457 u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3759,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u12 Z161 12)⟩,⟨Z1129,Z4828,Z1129,Z1129⟩,⟨Z2060,Z5649,Z2060,Z2060⟩,⟨Z2779,Z6933,Z2779,Z2779⟩⟩,⟨⟨(R u87 Z340 87),Z4032,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1353,Z5216,Z1353,Z1353⟩,⟨(R u43 Z2225 43),Z5791,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2942 u123 123),(R (R Z7215 u10 10) u88 88),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4427 u93 93),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5341 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6198 u10 10) u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3235 u64 64),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z933,Z4627,Z933,Z933⟩,⟨(R u109 Z1930 109),Z5467,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2617 113),(R (R Z6755 u10 10) u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3524,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R Z7639 u88 88),(R u65 Z24 65)⟩,⟨Z995,Z4701,Z995,Z995⟩,⟨Z1976,Z5494,Z1976,Z1976⟩,⟨(R u124 Z2671 124),(R Z6794 u88 88),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3817,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1194 87),Z4864,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2085,(R Z5732 u93 93),Z2085,Z2085⟩,⟨(R u87 Z2817 87),(R Z6978 u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4230,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1490 u30 30),(R Z5263 u93 93),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z5823,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z2989,(R (R Z7258 u10 10) u30 30),Z2989,Z2989⟩⟩,⟨⟨(R Z747 u16 16),(R Z4529 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1784,Z5376,Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R Z6412 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R (R (R Z7672 u64 64) u88 88) u128 128),(R u65 Z62 65)⟩,⟨Z1025,Z4776,Z1025,Z1025⟩,⟨Z1999,(R Z5604 u93 93),Z1999,Z1999⟩,⟨(R u113 Z2720 113),(R Z6848 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨(R Z1222 u23 23),Z4885,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2101,Z5755,Z2101,Z2101⟩,⟨Z2841,(R (R Z7059 u16 16) u30 30),Z2841,Z2841⟩⟩,⟨⟨(R Z404 u88 88),Z4254,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1588,Z5284,Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z5852,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3117 45),(R (R Z7298 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z823,Z4556,Z823,Z823⟩,⟨Z1861,Z5407,Z1861,Z1861⟩,⟨(R u49 Z2523 49),(R Z6577 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,(R Z7426 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z117 65)⟩,⟨Z1096,Z4798,Z1096,Z1096⟩,⟨Z2048,Z5631,Z2048,Z2048⟩,⟨Z2764,(R (R Z6907 u10 10) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R Z323 u23 23),(R Z3930 u93 93),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1316,Z5198,Z1316,Z1316⟩,⟨Z2205,Z5774,Z2205,Z2205⟩,⟨Z2872,(R (R Z7182 u10 10) u16 16),Z2872,Z2872⟩⟩,⟨⟨Z512,Z4346,Z512,Z512⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5305,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5994 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3202,(R (R Z7332 u16 16) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z901,Z4586,Z901,Z901⟩,⟨Z1886,(R Z5454 u93 93),Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z6719 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z7474,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z179,Z3763,(R (R Z7802 u64 64) u128 128),Z179⟩,⟨Z1139,Z4836,Z1139,Z1139⟩,⟨Z2064,(R Z5710 u93 93),Z2064,Z2064⟩,⟨Z2783,(R Z6937 u30 30),Z2783,Z2783⟩⟩,⟨⟨Z344,Z4048,Z344,Z344⟩,⟨(R Z1359 u92 92),Z5221,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2230 107),Z5798,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2964,(R (R (R Z7228 u10 10) u88 88) u92 92),Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4444,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1742,Z5345,Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R (R Z6258 u16 16) u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3258 u123 123) u128 128),(R (R Z7366 u16 16) u30 30),(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4652,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1946,Z5472,Z1946,Z1946⟩,⟨Z2647,(R (R (R Z6763 u10 10) u64 64) u128 128),Z2647,Z2647⟩,⟨Z3547,(R (R Z7569 u30 30) u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7646 u88 88) u92 92),(R u65 Z28 65)⟩,⟨Z1000,Z4706,Z1000,Z1000⟩,⟨Z1985,Z5499,Z1985,Z1985⟩,⟨Z2677,(R Z6808 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z239 65),Z3826,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4869,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2089,(R Z5738 u93 93),Z2089,Z2089⟩,⟨Z2821,(R Z7003 u30 30),Z2821,Z2821⟩⟩,⟨⟨Z381,Z4234,Z381,Z381⟩,⟨Z1558,Z5268,Z1558,Z1558⟩,⟨(R u45 Z2309 45),Z5830,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u43 Z3011 43),(R (R (R (R Z7264 u10 10) u30 30) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z751,(R Z4534 u93 93),Z751,Z751⟩,⟨(R u107 Z1818 107),Z5381,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3375,(R (R Z7410 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3674,(R (R (R Z7684 u64 64) u88 88) u128 128),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),Z4780,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2017,Z5609,Z2017,Z2017⟩,⟨Z2736,(R Z6852 u30 30),Z2736,Z2736⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R Z1226 u23 23),Z4890,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5760,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R Z7109 u30 30) u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),Z4276,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1604 91),Z5290,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2327 109),Z5858,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z827 u78 78),Z4560,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1866,Z5413,Z1866,Z1866⟩,⟨(R u49 Z2528 49),(R Z6590 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3451,Z7440,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3716,(R (R (R Z7775 u30 30) u64 64) u128 128),Z139⟩,⟨Z1102,Z4804,Z1102,Z1102⟩,⟨Z2052,Z5637,Z2052,Z2052⟩,⟨Z2771,(R Z6917 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z329 87),(R Z4008 u93 93),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1339,Z5204,Z1339,Z1339⟩,⟨(R u43 Z2214 43),Z5779,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7190 u10 10) u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4351,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1654,Z5312,Z1654,Z1654⟩,⟨(R u109 Z2360 109),(R Z6062 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3206 u128 128),(R (R Z7337 u16 16) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z920,Z4600,Z920,Z920⟩,⟨Z1890,(R Z5458 u93 93),Z1890,Z1890⟩,⟨(R u49 Z2579 49),Z6727,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R (R Z7488 u64 64) u128 128),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3769,(R (R Z7822 u64 64) u128 128),(R Z188 u76 76)⟩,⟨(R Z1144 u88 88),(R Z4851 u93 93),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2068,(R Z5715 u93 93),Z2068,Z2068⟩,⟨Z2787,(R (R Z6945 u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z353,(R Z4209 u93 93),Z353,Z353⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5239,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨Z2242,Z5803,Z2242,Z2242⟩,⟨Z2971,(R (R Z7236 u10 10) u88 88),Z2971,Z2971⟩⟩,⟨⟨(R u109 Z657 109),Z4452,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1756,Z5350,Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6280 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3318,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u87 Z968 87),Z4672,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1955,Z5477,Z1955,Z1955⟩,⟨(R Z2653 u60 60),(R (R Z6769 u16 16) u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3570,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3596,(R Z7601 u30 30),(R u1 Z9 1)⟩,⟨(R u91 (R u87 Z980 87) 91),Z4680,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1965,Z5484,Z1965,Z1965⟩,⟨(R u124 Z2663 124),Z6779,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z193 u76 76),Z3794,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1187 87),(R Z4857 u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2078,(R Z5721 u93 93),Z2078,Z2078⟩,⟨Z2795,Z6967,Z2795,Z2795⟩⟩,⟨⟨Z360,Z4214,Z360,Z360⟩,⟨Z1424,Z5245,Z1424,Z1424⟩,⟨(R u43 (R u12 Z2249 12) 43),Z5812,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2979,(R Z7246 u10 10),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R Z4513 u93 93),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u10 10) 14) u16 16) u30 30)⟩,⟨Z1774,(R Z5368 u93 93),Z1774,Z1774⟩,⟨(R Z2484 u128 128),(R Z6314 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3325,(R Z7385 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R Z7655 u30 30) u88 88),(R u65 Z34 65)⟩,⟨Z1005,Z4732,Z1005,Z1005⟩,⟨Z1990,Z5508,Z1990,Z1990⟩,⟨(R u49 Z2700 49),(R Z6824 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u14 Z261 14),Z3831,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1215,Z4876,Z1215,Z1215⟩,⟨Z2094,(R Z5745 u93 93),Z2094,Z2094⟩,⟨(R u87 Z2829 87),Z7023,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z390,Z4245,Z390,Z390⟩,⟨(R (R Z1569 u78 78) u93 93),Z5273,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2314 109),Z5839,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R Z7280 u10 10),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u92 92) u123 123) 124) u128 128)⟩⟩,⟨⟨Z773,(R Z4540 u93 93),Z773,Z773⟩,⟨Z1837,Z5391,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z6464 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,Z7415,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3683,Z7708,(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),(R Z4788 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2032,Z5615,Z2032,Z2032⟩,⟨Z2750,(R (R Z6873 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1283 91),Z4897,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R Z2177 u10 10),Z5766,(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨(R Z2861 u64 64),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z505,(R Z4328 u93 93),Z505,Z505⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5296,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2332 45),Z5868,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3179 u64 64),(R (R Z7322 u16 16) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4570,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,Z5434,Z1876,Z1876⟩,⟨(R u113 Z2549 113),Z6616,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3458,(R Z7454 u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3741,(R Z7783 u30 30),(R u12 Z158 12)⟩,⟨Z1114,Z4811,Z1114,Z1114⟩,⟨Z2057,Z5645,Z2057,Z2057⟩,⟨Z2776,(R Z6927 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u87 Z334 87),Z4024,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1350,Z5212,Z1350,Z1350⟩,⟨(R u43 Z2222 43),Z5788,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2924 113),(R Z7198 u10 10),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),Z4364,(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨Z1678,Z5322,Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6099 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3211,(R (R Z7344 u16 16) u30 30),Z3211,Z3211⟩⟩,⟨⟨Z930,Z4624,Z930,Z930⟩,⟨(R u109 Z1918 109),Z5464,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R (R Z6748 u10 10) u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3517,(R Z7526 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3614,(R (R Z7629 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z992,Z4688,Z992,Z992⟩,⟨Z1969,Z5490,Z1969,Z1969⟩,⟨(R u124 Z2668 124),Z6788,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3810,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u87 Z1191 87),Z4861,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2082,(R Z5727 u93 93),Z2082,Z2082⟩,⟨(R Z2810 u23 23),(R (R Z6972 u88 88) u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z369,Z4224,Z369,Z369⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5260 u93 93),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z5819,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z2986 124),(R (R Z7255 u10 10) u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z724,(R Z4520 u93 93),Z724,Z724⟩,⟨Z1780,Z5373,Z1780,Z1780⟩,⟨(R u49 Z2491 49),Z6342,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,(R Z7392 u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3656,(R Z7663 u88 88),(R u1 Z41 1)⟩,⟨Z1009,(R Z4773 u93 93),Z1009,Z1009⟩,⟨Z1994,(R Z5601 u93 93),Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6842 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1219,Z4881,Z1219,Z1219⟩,⟨Z2098,(R Z5752 u93 93),Z2098,Z2098⟩,⟨(R u87 Z2833 87),(R (R Z7035 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z400 u88 88),Z4249,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1575,Z5280,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z5846,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z811,(R Z4550 u93 93),Z811,Z811⟩,⟨Z1856,Z5403,Z1856,Z1856⟩,⟨(R u113 Z2519 113),(R Z6546 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3403,(R Z7423 u88 88),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R (R Z7735 u30 30) u92 92),(R u1 Z100 1)⟩,⟨Z1078,Z4794,Z1078,Z1078⟩,⟨Z2044,Z5626,Z2044,Z2044⟩,⟨Z2760,(R Z6892 u30 30),Z2760,Z2760⟩⟩,⟨⟨Z315,Z3885,Z315,Z315⟩,⟨Z1307,Z5193,Z1307,Z1307⟩,⟨Z2202,Z5770,Z2202,Z2202⟩,⟨(R Z2866 u64 64),(R (R Z7177 u10 10) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z509 u76 76),Z4332,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1625,Z5301,Z1625,Z1625⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5984 u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3189,(R Z7328 u16 16),Z3189,Z3189⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4576,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1882,Z5438,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R Z6714 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3464,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z164,Z3760,(R (R (R Z7793 u30 30) u64 64) u128 128),Z164⟩,⟨Z1130,Z4832,Z1130,Z1130⟩,⟨Z2061,Z5652,Z2061,Z2061⟩,⟨Z2780,(R Z6934 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z341,Z4036,Z341,Z341⟩,⟨(R Z1354 u92 92),Z5217,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2226 107),Z5792,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2946,(R (R Z7218 u10 10) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R Z4428 u93 93),(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5342,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6230 u10 10) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3236 u64 64),(R (R Z7362 u16 16) u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z934,Z4628,Z934,Z934⟩,⟨(R u109 Z1931 109),Z5468,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,(R Z6757 u10 10),Z2628,Z2628⟩,⟨Z3525,Z7552,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R Z7641 u88 88),(R u65 Z25 65)⟩,⟨Z996,Z4702,Z996,Z996⟩,⟨Z1979,Z5495,Z1979,Z1979⟩,⟨(R u124 Z2672 124),Z6801,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3818,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4866,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2086,(R Z5734 u93 93),Z2086,Z2086⟩,⟨Z2818,(R Z6980 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z378 u16 16),Z4231,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1491 u30 30),(R Z5264 u93 93),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2299 45),Z5824,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2990,(R (R Z7259 u10 10) u30 30),Z2990,Z2990⟩⟩,⟨⟨(R Z748 u16 16),(R Z4530 u93 93),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1789 43),Z5377,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z6416 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R Z7399 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R Z7673 u88 88),(R u65 Z63 65)⟩,⟨Z1031,Z4777,Z1031,Z1031⟩,⟨Z2006,(R Z5606 u93 93),Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z6849 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R Z1223 u23 23),Z4887,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5756,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2843,(R Z7062 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R Z405 u88 88),Z4256,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5286,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),Z5853,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3121 45),(R Z7301 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4557,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1862,Z5408,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z6578 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,(R Z7428 u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R Z7764 u92 92),(R u65 Z118 65)⟩,⟨Z1098,Z4800,Z1098,Z1098⟩,⟨Z2049,Z5632,Z2049,Z2049⟩,⟨Z2768,(R Z6911 u10 10),Z2768,Z2768⟩⟩,⟨⟨(R Z324 u23 23),Z3984,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1322,Z5200,Z1322,Z1322⟩,⟨Z2206,Z5775,Z2206,Z2206⟩,⟨Z2878,(R (R Z7184 u10 10) u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4348,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5306,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),Z5998,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3203,(R (R (R Z7333 u16 16) u88 88) u92 92),Z3203,Z3203⟩⟩,⟨⟨Z904,Z4588,Z904,Z904⟩,⟨Z1887,(R Z5455 u93 93),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z6721 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,(R (R Z7478 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z180,Z3764,(R (R Z7814 u64 64) u128 128),Z180⟩,⟨Z1140,Z4837,Z1140,Z1140⟩,⟨Z2065,(R Z5711 u93 93),Z2065,Z2065⟩,⟨Z2784,Z6938,Z2784,Z2784⟩⟩,⟨⟨(R u87 Z345 87),Z4192,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1397 91),(R Z5236 u93 93),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2235 107),Z5800,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2965,(R (R (R Z7229 u10 10) u30 30) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4448,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨(R Z2457 u16 16),(R (R Z6259 u16 16) u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3260 u123 123) u128 128),(R (R Z7367 u16 16) u30 30),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨(R Z959 u23 23),Z4656,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1949,Z5473,Z1949,Z1949⟩,⟨(R Z2650 u60 60),(R Z6764 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3550,(R Z7570 u88 88),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7650 u88 88) u92 92),(R u65 Z29 65)⟩,⟨Z1001,Z4708,Z1001,Z1001⟩,⟨Z1986,Z5501,Z1986,Z1986⟩,⟨(R u49 Z2682 49),(R Z6809 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3827,Z244,Z244⟩,⟨(R (R u87 Z1199 87) u88 88),Z4870,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2090,(R Z5739 u93 93),Z2090,Z2090⟩,⟨(R u87 Z2822 87),(R Z7004 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z383,Z4235,Z383,Z383⟩,⟨Z1560,Z5269,Z1560,Z1560⟩,⟨(R u45 Z2310 45),Z5831,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3016 43),(R Z7268 u10 10),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z752,(R Z4536 u93 93),Z752,Z752⟩,⟨(R u107 Z1819 107),Z5384,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3382,(R Z7411 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R (R (R Z7687 u64 64) u88 88) u128 128),(R u65 Z67 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4782,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2018,Z5610,Z2018,Z2018⟩,⟨Z2737,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1227,Z4892,Z1227,Z1227⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5761,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R Z7138 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4280,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1605 91),Z5291,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2328 109),Z5859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),(R Z7307 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z828 u76 76),Z4562,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨Z1869,Z5414,Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3452,(R (R Z7443 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R Z7776 u30 30),Z141⟩,⟨Z1105,Z4805,Z1105,Z1105⟩,⟨Z2053,Z5638,Z2053,Z2053⟩,⟨Z2772,(R Z6919 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z330,Z4010,Z330,Z330⟩,⟨Z1340,Z5206,Z1340,Z1340⟩,⟨(R u43 Z2216 43),Z5781,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7191 u10 10),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4352,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5314,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 Z2361 109),(R Z6064 u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3207 u128 128),(R (R Z7338 u16 16) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z921,Z4604,Z921,Z921⟩,⟨(R u45 Z1892 45),(R Z5459 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2588 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3500,(R (R Z7503 u30 30) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3771,(R (R Z7831 u64 64) u128 128),(R Z189 u76 76)⟩,⟨(R Z1145 u88 88),(R Z4852 u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2069,(R Z5716 u93 93),Z2069,Z2069⟩,⟨Z2789,(R Z6959 u88 88),Z2789,Z2789⟩⟩,⟨⟨Z354,(R Z4210 u93 93),Z354,Z354⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),Z5240,(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u43 Z2243 43),Z5805,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2973 124),(R (R (R (R Z7237 u10 10) u64 64) u88 88) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u109 Z659 109),Z4462,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1768,Z5351,Z1768,Z1768⟩,⟨Z2476,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2476,Z2476⟩,⟨Z3319,(R Z7379 u16 16),Z3319,Z3319⟩⟩,⟨⟨(R u87 Z969 87),Z4673,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1956,Z5479,Z1956,Z1956⟩,⟨(R Z2654 u60 60),(R (R Z6770 u16 16) u30 30),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3583,Z7584,Z3583,Z3583⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36516 ok36516)
