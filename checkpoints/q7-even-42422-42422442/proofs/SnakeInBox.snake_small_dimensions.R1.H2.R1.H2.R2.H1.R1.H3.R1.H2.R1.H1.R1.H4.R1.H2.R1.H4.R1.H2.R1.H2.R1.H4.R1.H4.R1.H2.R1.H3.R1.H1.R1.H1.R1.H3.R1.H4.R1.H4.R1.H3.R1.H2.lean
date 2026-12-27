import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1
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
private def s25638 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107215269134364) (lf 57349) (lf 57349)) (node (lf 8707709974640019669132) (lf 1062972117002059788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 936838893184614436) (lf 15101206729) (lf 15101206729)) (lf 1657386792662138960)) (node (node (lf 13490069641) (lf 1080980471888609364) (lf 13490069641) (lf 13490069641)) (node (lf 134702322458773) (lf 1004407183125233724) (lf 134702322458773) (lf 134702322458773)) (node (lf 16711885001) (lf 6789203550022498926628) (lf 16711885001) (lf 16711885001)) (lf 1121531563521933528)) (node (node (lf 14027071633) (lf 1080973869248479260) (lf 14027071633) (lf 14027071633)) (node (lf 139100905971885) (lf 747685508469276684) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892547) (lf 8560226096787239862322) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 1466531) (lf 139654620758136) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 7231970431693979353102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8255283307) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 12080930868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817453) (lf 14966489108) (lf 16174817453) (lf 16174817453)) (node (lf 1744981) (lf 936842191719497770) (lf 1744981) (lf 1744981)) (lf 16846315699)) (node (node (lf 15944059559941) (lf 1116971880478375952) (lf 15944059559941) (lf 15944059559941)) (node (lf 1405189058732695604) (lf 16376389748) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 2056415) (lf 104464611000356) (lf 2056415) (lf 2056415)) (lf 17114816755)) (node (node (lf 14295408787) (lf 116559775957036) (lf 14295408787) (lf 14295408787)) (node (lf 12953575613) (lf 90169349013516) (lf 12953575613) (lf 12953575613)) (node (lf 7852564549) (lf 8781505966376422457404) (lf 7852564549) (lf 7852564549)) (lf 3178789)) (node (node (lf 1368229) (lf 9298113875234985246772) (lf 1368229) (lf 1368229)) (node (lf 15906513093) (lf 130851414065166) (lf 15906513093) (lf 15906513093)) (lf 68727060930661) (lf 3228009))) (node (node (node (lf 11074117765) (lf 15033983072) (lf 11074117765) (lf 11074117765)) (node (lf 31339638579221) (lf 1728672) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 1062950677867495480) (lf 729111) (lf 729111)) (lf 139104933028069)) (node (node (lf 5301739535) (lf 8265006115321614434320) (lf 5301739535) (lf 5301739535)) (node (lf 16845873323) (lf 846764700003172360) (lf 16845873323) (lf 16845873323)) (node (lf 15101305045) (lf 129753513033766) (lf 15101305045) (lf 15101305045)) (lf 139105067180221)) (node (node (lf 14563942549) (lf 116561118134336) (lf 14563942549) (lf 14563942549)) (node (lf 14295834821) (lf 7674692288364302270476) (lf 14295834821) (lf 14295834821)) (node (lf 16040927463) (lf 130854501072956) (lf 16040927463) (lf 16040927463)) (lf 3277113)) (node (node (lf 10994736873683535806474) (lf 9298276011418640646208) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 61028331806735) (lf 9002749779680795328532) (lf 61028331806735) (lf 61028331806735)) (lf 16980484325) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 1116999921515298860) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 1071979318001647654) (lf 64325524299797) (lf 64325524299797)) (node (lf 1630359) (lf 13959954512) (lf 1630359) (lf 1630359)) (lf 8523817079)) (node (node (lf 1225023080250834952) (lf 16107044892) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 68723839311925) (lf 8781496930589865377800) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585320401457348688) (lf 107763548586026) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 140204310388927)) (node (node (lf 10478164980977407000588) (lf 136353267253326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 81373390077966) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757368004680) (lf 134154378182736) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3424585)) (node (node (lf 12684992683) (lf 9372081013107238862932) (lf 12684992683) (lf 12684992683)) (node (lf 62128917192783) (lf 7010609506107596963860) (lf 62128917192783) (lf 62128917192783)) (lf 140203773485263) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 123156241842204) (lf 1138821) (lf 1138821)) (node (lf 7449600043) (lf 116009215311886) (lf 7449600043) (lf 7449600043)) (node (lf 15101206673) (lf 801732003874881574) (lf 15101206673) (lf 15101206673)) (lf 16175194349)) (node (node (lf 2885787659) (lf 1080987068958376032) (lf 2885787659) (lf 2885787659)) (node (lf 9002857884217955877012) (lf 1071960072789844028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 761883) (lf 97867541135396) (lf 761883) (lf 761883)) (lf 1121531562716496056)) (node (node (lf 10403094675) (lf 1008922871206674460) (lf 10403094675) (lf 10403094675)) (node (lf 8523358271) (lf 846764700271607820) (lf 8523358271) (lf 8523358271)) (node (lf 1925283) (lf 134152364916786) (lf 1925283) (lf 1925283)) (lf 3408145)) (node (node (lf 10773348923200854310916) (lf 9150593961442522431532) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1663051) (lf 9002857862773317533710) (lf 1663051) (lf 1663051)) (lf 16040960235) (lf 3440993))) (node (node (node (lf 2483101701) (lf 12886237248) (lf 2483101701) (lf 2483101701)) (node (lf 16174817425) (lf 122606956314666) (lf 16174817425) (lf 16174817425)) (node (lf 102762974726248130400632852) (lf 11409817642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 68727597867093)) (node (node (lf 9887652997286160605194) (lf 109960827043856) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1515701) (lf 7674476113383164837896) (lf 1515701) (lf 1515701)) (node (lf 1728667) (lf 114360215797796) (lf 1728667) (lf 1728667)) (lf 2056427)) (node (node (lf 954862087049461892) (lf 138550008840236) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953559201) (lf 6789167508031340363788) (lf 12953559201) (lf 12953559201)) (node (lf 16443580645) (lf 8560172059089269456956) (lf 16443580645) (lf 16443580645)) (lf 3309861)) (node (node (lf 1515685) (lf 9372026952319524274228) (lf 1515685) (lf 1515685)) (node (lf 15906513037) (lf 765699907515662356) (lf 15906513037) (lf 15906513037)) (lf 13429788193594314358828) (lf 3244397))) (node (node (node (lf 13221798021) (lf 16107724912) (lf 13221798021) (lf 13221798021)) (node (lf 64325524299827) (lf 1004406082002976804) (lf 64325524299827) (lf 64325524299827)) (node (lf 1777875) (lf 936852087324147772) (lf 1777875) (lf 1777875)) (lf 136905641205941)) (node (node (lf 927820697673220230) (lf 9298059812248247402512) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 16845889707) (lf 1062937482117349384) (lf 16845889707) (lf 16845889707)) (node (lf 16980353237) (lf 8707664936990316838954) (lf 16980353237) (lf 16980353237)) (lf 1139548161054703836)) (node (node (lf 828750302433935496) (lf 138551351017536) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15369674949) (lf 104463000387596) (lf 15369674949) (lf 15369674949)) (node (lf 16040911015) (lf 130854635290686) (lf 16040911015) (lf 16040911015)) (lf 3408193)) (node (node (lf 1417261) (lf 9371900862525073948744) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929432590) (lf 6936741465019331723284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9298240007368016167084) (lf 3473785))) (node (node (node (lf 9740205138888510980100) (lf 1116999922052169780) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716973740197) (lf 1062965521945559082) (lf 101716973740197) (lf 101716973740197)) (node (lf 5973385289) (lf 15839002732) (lf 5973385289) (lf 5973385289)) (lf 17114800375)) (node (node (lf 9731956873) (lf 954857684640038940) (lf 9731956873) (lf 9731956873)) (node (lf 33538661785629) (lf 127552476479496) (lf 33538661785629) (lf 33538661785629)) (node (lf 1013431976714764448) (lf 114360618450986) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1148553160883421374)) (node (node (lf 10478164998020038557708) (lf 131955623329876) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 57729259970569) (lf 846764700405825550) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 134156257230956) (lf 136904835915977) (lf 136904835915977)) (lf 3440975)) (node (node (lf 95119232770189) (lf 1004380791624548364) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750363153) (lf 8560226080294565445652) (lf 53331750363153) (lf 53331750363153)) (lf 1080995317913796814) (lf 3506559)))) (node (node (node (node (lf 1138823) (lf 136352529055772) (lf 1138823) (lf 1138823)) (node (lf 7449403407) (lf 950362884998135822) (lf 7449403407) (lf 7449403407)) (node (lf 132506252353681) (lf 1044926383753330726) (lf 132506252353681) (lf 132506252353681)) (lf 16175177937)) (node (node (lf 13624254603) (lf 1144037463741677664) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570687510) (lf 14161510460) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1007643) (lf 9002839860469435924516) (lf 1007643) (lf 1007643)) (lf 8389615731)) (node (node (lf 1220629) (lf 1135030259721961500) (lf 1220629) (lf 1220629)) (node (lf 17047224511) (lf 10738565132) (lf 17047224511) (lf 17047224511)) (node (lf 8929278100447367282850) (lf 103366441533496) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522835)) (node (node (lf 15369347237) (lf 9298023803242437673012) (lf 15369347237) (lf 15369347237)) (node (lf 15772278987) (lf 107761669537806) (lf 15772278987) (lf 15772278987)) (lf 16846282987) (lf 3539297))) (node (node (node (lf 2483200005) (lf 13422362691) (lf 2483200005) (lf 2483200005)) (node (lf 7717953587) (lf 116011094507580) (lf 7717953587) (lf 7717953587)) (node (lf 134704470204565) (lf 1044932980823097394) (lf 134704470204565) (lf 134704470204565)) (lf 68727329300565)) (node (node (lf 11610988683) (lf 131951059927056) (lf 11610988683) (lf 11610988683)) (node (lf 16711688377) (lf 7231763262812585050120) (lf 16711688377) (lf 16711688377)) (node (lf 9224371956932425629850) (lf 130852890460196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050675347548)) (node (node (lf 1237139) (lf 116560312827956) (lf 1237139) (lf 1237139)) (node (lf 1614019) (lf 93467883945996) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 8707800054874742849596) (lf 15906676901) (lf 15906676901)) (lf 3457327)) (node (node (lf 15637880997) (lf 8855337980866691924032) (lf 15637880997) (lf 15637880997)) (node (lf 15906611341) (lf 1062937482922655764) (lf 15906611341) (lf 15906611341)) (lf 16980484331) (lf 3408241))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 33538930286629) (lf 1062965521542905892) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777815) (lf 1098981673909780540) (lf 1777815) (lf 1777815)) (lf 139104664330421)) (node (node (lf 113259295359110) (lf 9372026932528314974224) (lf 113259295359110) (lf 113259295359110)) (node (lf 1126004373065187498) (lf 7231862342004387381256) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1040479) (lf 7231970447087142141994) (lf 1040479) (lf 1040479)) (lf 9335178535360133824700)) (node (node (lf 972878685320429704) (lf 123158724870216) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1630279) (lf 8707800028486463782924) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 127556503011396) (lf 1908841) (lf 1908841)) (lf 3522881)) (node (node (lf 33538124898317) (lf 9298113889528636407886) (lf 33538124898317) (lf 33538124898317)) (node (lf 8191291231262545068174) (lf 7674647256766074994708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584211023) (lf 3219847))) (node (node (node (lf 9731907719) (lf 1008911880586788928) (lf 9731907719) (lf 9731907719)) (node (lf 134702322573477) (lf 14966669354) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901705) (lf 91270471270436) (lf 8120901705) (lf 8120901705)) (lf 2039929)) (node (node (lf 14026940559) (lf 900825483422728220) (lf 14026940559) (lf 14026940559)) (node (lf 11658900736126696718380) (lf 720654015100207116) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 106994141370981130044981282) (lf 130853293113386) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 123158188531856) (lf 131956428636256) (lf 123158188531856) (lf 123158188531856)) (node (lf 99135754527527676485877768) (lf 1071944681774759950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712016101) (lf 3244369)) (node (node (lf 11611185293) (lf 950350790235832332) (lf 11611185293) (lf 11611185293)) (node (lf 14027448521) (lf 127553281785876) (lf 14027448521) (lf 14027448521)) (lf 1974385) (lf 864780748316999696)))) (node (node (node (node (lf 1204363) (lf 11544059948) (lf 1204363) (lf 1204363)) (node (lf 1581229) (lf 1071979316391034894) (lf 1581229) (lf 1581229)) (node (lf 1745107) (lf 801734202898137130) (lf 1745107) (lf 1745107)) (lf 7852679219)) (node (node (lf 13624500363) (lf 9663905808) (lf 13624500363) (lf 13624500363)) (node (lf 4362543157) (lf 14966833214) (lf 4362543157) (lf 4362543157)) (node (lf 1810635) (lf 8560136017098110894116) (lf 1810635) (lf 1810635)) (lf 17114833147)) (node (node (lf 46732801187861) (lf 98967589650476) (lf 46732801187861) (lf 46732801187861)) (node (lf 1441187619047702584) (lf 6936714439023520940044) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258149) (lf 114361557975096) (lf 7047258149) (lf 7047258149)) (lf 3440925)) (node (node (lf 1368103) (lf 9298086853637220974644) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 9002947934765865107470) (lf 15906463941) (lf 15906463941)) (lf 15772246187) (lf 3309923))) (node (node (node (lf 10000343173) (lf 14228676692) (lf 10000343173) (lf 10000343173)) (node (lf 1089970077883973778) (lf 129756533358700) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9002984002601856041108) (lf 846777895753318456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641320661)) (node (node (lf 774698310208405636) (lf 8855211853688846254096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819341467) (lf 747685508200841224) (lf 12819341467) (lf 12819341467)) (node (lf 6510321693) (lf 7231970444888118886438) (lf 6510321693) (lf 6510321693)) (lf 114852565098911132447113276)) (node (node (lf 12416376981) (lf 138550545711156) (lf 12416376981) (lf 12416376981)) (node (lf 46734143692805) (lf 6936804511016068513804) (lf 46734143692805) (lf 46734143692805)) (node (lf 9003074085041038983332) (lf 8781695117560772362300) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506485)) (node (node (lf 1908873) (lf 8265096213702441074752) (lf 1908873) (lf 1908873)) (node (lf 1062970472298791052) (lf 6567779561946705330196) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 16175177957) (lf 3506545))) (node (node (node (lf 10134610055) (lf 17047249022) (lf 10134610055) (lf 10134610055)) (node (lf 64325255864357) (lf 14966620196) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827015) (lf 1044942876427747396) (lf 1827015) (lf 1827015)) (lf 9150688575524852891828)) (node (node (lf 44531361898505) (lf 13422362652) (lf 44531361898505) (lf 44531361898505)) (node (lf 1126004372394033306) (lf 93467615510536) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843297) (lf 9002857878166480322602) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 1269907) (lf 139651399532616) (lf 1269907) (lf 1269907)) (node (lf 13490512007) (lf 129751768203276) (lf 13490512007) (lf 13490512007)) (node (lf 62129454227529) (lf 9003056057440805912656) (lf 62129454227529) (lf 62129454227529)) (lf 3227973)) (node (node (lf 59927477723173) (lf 9298167936022699835476) (lf 59927477723173) (lf 59927477723173)) (node (lf 1712209) (lf 6936804515414115024916) (lf 1712209) (lf 1712209)) (lf 132507192090831) (lf 3441021))) (node (node (node (lf 9731907717) (lf 1116999922857476160) (lf 9731907717) (lf 9731907717)) (node (lf 134702591025317) (lf 1004406083345154104) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777877) (lf 7674611236765148987428) (lf 1777877) (lf 1777877)) (lf 13872496543863466033208)) (node (node (lf 114909770817677) (lf 1135012667535654940) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685058221) (lf 78074720927756) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 9002839868166017318962) (lf 1876163) (lf 1876163)) (lf 3178761)) (node (node (lf 417827) (lf 136355548954736) (lf 417827) (lf 417827)) (node (lf 128107668906181) (lf 6936741461720796839950) (lf 128107668906181) (lf 128107668906181)) (lf 16175145161) (lf 3473749)) (node (node (lf 15906218125) (lf 1004407179904008204) (lf 15906218125) (lf 15906218125)) (node (lf 123709085573321) (lf 765702107344224292) (lf 123709085573321) (lf 123709085573321)) (lf 62129722695761) (lf 1335324))))) (node (node (node (node (node (lf 90117) (lf 109964249595932) (lf 90117) (lf 90117)) (node (lf 4228210727) (lf 1071979316256817164) (lf 4228210727) (lf 4228210727)) (node (lf 16174948553) (lf 1062939682751217700) (lf 16174948553) (lf 16174948553)) (lf 1657386792527921232)) (node (node (lf 1646729) (lf 1117009268907638868) (lf 1646729) (lf 1646729)) (node (lf 6936804533563976614036) (lf 1004417078730031164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777865) (lf 6936777502612443775012) (lf 1777865) (lf 1777865)) (lf 1121531563521933496)) (node (node (lf 7674566190327676371080) (lf 1008919572671741980) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1135012671898681516) (lf 765699906978791436) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1892515) (lf 9002947954557074407474) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 7674692289463813898254) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 7315742795) (lf 3318163))) (node (node (node (lf 1089541) (lf 12080144436) (lf 1089541) (lf 1089541)) (node (lf 1581201) (lf 116009483894820) (lf 1581201) (lf 1581201)) (node (lf 64327135043605) (lf 1044928582776586282) (lf 64327135043605) (lf 64327135043605)) (lf 9224480056519836713138)) (node (node (lf 24740957921293) (lf 94567664025616) (lf 24740957921293) (lf 24740957921293)) (node (lf 12953526453) (lf 720652915320127496) (lf 12953526453) (lf 12953526453)) (node (lf 1826971) (lf 7674728330355460833316) (lf 1826971) (lf 1826971)) (lf 17114816747)) (node (node (lf 12147925125) (lf 123156845821996) (lf 12147925125) (lf 12147925125)) (node (lf 12953575609) (lf 6936723446222775697420) (lf 12953575609) (lf 12953575609)) (node (lf 7852564517) (lf 9002866895261339729980) (lf 7852564517) (lf 7852564517)) (lf 3195173)) (node (node (lf 1515687) (lf 8855446060660679245876) (lf 1515687) (lf 1515687)) (node (lf 14027366541) (lf 134149948997646) (lf 14027366541) (lf 14027366541)) (lf 68727060930605) (lf 3309929))) (node (node (node (lf 13221601413) (lf 16107044899) (lf 13221601413) (lf 13221601413)) (node (lf 64325255864371) (lf 1826976) (lf 64325255864371) (lf 64325255864371)) (node (lf 974919) (lf 1098979474886524984) (lf 974919) (lf 974919)) (lf 139104933028053)) (node (node (lf 113809185431691) (lf 8855301925681393827856) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819259563) (lf 882793497022201864) (lf 12819259563) (lf 12819259563)) (node (lf 1843421) (lf 134151559610406) (lf 1843421) (lf 1843421)) (lf 139104664527069)) (node (node (lf 12416360585) (lf 123158187999296) (lf 12416360585) (lf 12416360585)) (node (lf 15369576645) (lf 8707709956493916209164) (lf 15369576645) (lf 15369576645)) (node (lf 16577798375) (lf 134153036005436) (lf 16577798375) (lf 16577798375)) (lf 3277117)) (node (node (lf 11611234443) (lf 9372081002112122585152) (lf 11611234443) (lf 11611234443)) (node (lf 100949364644900102929465414) (lf 90169885884436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127590573) (lf 3408249))) (node (node (node (lf 1122313) (lf 878307492533633076) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 14161330214) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023575) (lf 1062977066146562152) (lf 2023575) (lf 2023575)) (lf 991351)) (node (node (lf 79724190736521) (lf 16643981340) (lf 79724190736521) (lf 79724190736521)) (node (lf 35738221912093) (lf 103363220307976) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585320401457315920) (lf 8560226092389193351210) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1148555360443678942)) (node (node (lf 10478164998020038606868) (lf 138552290541646) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1646665) (lf 738678309348737038) (lf 1646665) (lf 1646665)) (node (lf 13282196226605860044872) (lf 129757942218856) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3457353)) (node (node (lf 11611234445) (lf 9372026976508780085344) (lf 11611234445) (lf 11611234445)) (node (lf 53331750412305) (lf 8707709960891962720276) (lf 53331750412305) (lf 53331750412305)) (lf 140203773452495) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 123158389325852) (lf 1204357) (lf 1204357)) (node (lf 7449436175) (lf 122606285078542) (lf 7449436175) (lf 7449436175)) (node (lf 16174948497) (lf 828753601639153702) (lf 16174948497) (lf 16174948497)) (lf 16175194345)) (node (node (lf 9597722763) (lf 1117015865977405536) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424645268) (lf 1071972722408276028) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 680011) (lf 6936804524210208047140) (lf 680011) (lf 680011)) (lf 1121530463204868280)) (node (node (lf 12013707411) (lf 1117009263874179100) (lf 12013707411) (lf 12013707411)) (node (lf 8523358271) (lf 882793497290637324) (lf 8523358271) (lf 8523358271)) (node (lf 1990851) (lf 7010609525898806263864) (lf 1990851) (lf 1990851)) (lf 3457297)) (node (node (lf 10773348927598900822020) (lf 7379562419573154644020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1695947) (lf 103363622961166) (lf 1695947) (lf 1695947)) (lf 16846266603) (lf 3473761))) (node (node (node (lf 4630585349) (lf 12885450816) (lf 4630585349) (lf 4630585349)) (node (lf 131954281644176) (lf 116010423418930) (lf 131954281644176) (lf 131954281644176)) (node (lf 102762974726246480931749908) (lf 828760198708920370) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 68727597867061)) (node (node (lf 9887652997285959254020) (lf 113259361976336) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 16711622837) (lf 76974940848136) (lf 16711622837) (lf 16711622837)) (node (lf 2056395) (lf 8707908128071660404772) (lf 2056395) (lf 2056395)) (lf 2072701)) (node (node (lf 1237015) (lf 139649520484396) (lf 1237015) (lf 1237015)) (node (lf 12953526433) (lf 6936741460621285212172) (lf 12953526433) (lf 12953526433)) (node (lf 15638241477) (lf 8707746011679214305340) (lf 15638241477) (lf 15638241477)) (lf 3326245)) (node (node (lf 1351817) (lf 9298276004821570879540) (lf 1351817) (lf 1351817)) (node (lf 15906611397) (lf 801728704534691860) (lf 15906611397) (lf 15906611397)) (lf 139104396091627) (lf 3342701))) (node (node (node (lf 7231862348606289805445) (lf 16644333688) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140480991253) (lf 1004407181514620964) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 1044938478381236284) (lf 1827033) (lf 1827033)) (lf 136905641074869)) (node (node (lf 927820697673220230) (lf 8855364976076177129488) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12013887643) (lf 1098966279136378888) (lf 12013887643) (lf 12013887643)) (node (lf 2072797) (lf 97867943788586) (lf 2072797) (lf 2072797)) (lf 1139548161054703804)) (node (node (lf 972865490509791368) (lf 139650862661696) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14295801989) (lf 7674728317161321299980) (lf 14295801989) (lf 14295801989)) (node (lf 16577781927) (lf 134153170223166) (lf 16577781927) (lf 16577781927)) (lf 3440961)) (node (node (lf 33538124898341) (lf 9298167929425630068808) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405666967695) (lf 93468420816916) (lf 131405666967695) (lf 131405666967695)) (lf 1957999) (lf 3506553))) (node (node (node (lf 1188989884648439812) (lf 1135014320561684532) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 134702591025331) (lf 1062972119015325738) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901717) (lf 15973220462) (lf 8120901717) (lf 8120901717)) (lf 16712130791)) (node (node (lf 114908697059465) (lf 864790088797028380) (lf 114908697059465) (lf 114908697059465)) (node (lf 68723570810925) (lf 129751499767816) (lf 68723570810925) (lf 68723570810925)) (node (lf 1013431976714698912) (lf 8707908131370195288106) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9408965512754617893054)) (node (node (lf 12953329809) (lf 136353669906516) (lf 12953329809) (lf 12953329809)) (node (lf 57729796874249) (lf 882793497424855054) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 134156391448686) (lf 16712016103) (lf 16712016103)) (lf 3457359)) (node (node (lf 130303739125925) (lf 116009215295500) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 8707800032884510294036) (lf 62127843385361) (lf 62127843385361)) (lf 1144046262788374734) (lf 3539327)))) (node (node (node (node (lf 1204359) (lf 138551552344092) (lf 1204359) (lf 1204359)) (node (lf 7449600015) (lf 1004407180038225934) (lf 7449600015) (lf 7449600015)) (node (lf 8855446076609906933904) (lf 1062940782262845478) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16175145169)) (node (node (lf 10403045515) (lf 1144046257687216240) (lf 10403045515) (lf 10403045515)) (node (lf 11437512781245633052694) (lf 12617244732) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 104576584825608356753915930) (lf 101166076067876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8389615723)) (node (node (lf 29139004465171) (lf 1144046255204073500) (lf 29139004465171) (lf 29139004465171)) (node (lf 1581121) (lf 6272631652368769122316) (lf 1581121) (lf 1581121)) (node (lf 7315726437) (lf 104465953177656) (lf 7315726437) (lf 7315726437)) (lf 3195157)) (node (node (lf 12148056197) (lf 9371810779537410097204) (lf 12148056197) (lf 12148056197)) (node (lf 13893197963) (lf 8560226076996030562318) (lf 13893197963) (lf 13893197963)) (lf 16040943819) (lf 3162467))) (node (node (node (lf 4630683653) (lf 13423370312) (lf 4630683653) (lf 4630683653)) (node (lf 11289920812058490978322) (lf 122608164274236) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 1062947379332612146) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 68727329169461)) (node (node (lf 9731940485) (lf 136349106503696) (lf 9731940485) (lf 9731940485)) (node (lf 2039993) (lf 7674485120582419595272) (lf 2039993) (lf 2039993)) (node (lf 1810525) (lf 134151425392676) (lf 1810525) (lf 1810525)) (lf 14020088513050675347516)) (node (node (lf 1237127) (lf 123157382692916) (lf 1237127) (lf 1237127)) (node (lf 1630403) (lf 6936777489418304241676) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 8781587031169715273788) (lf 16443547845) (lf 16443547845)) (lf 3162419)) (node (node (lf 15637717129) (lf 8265069192104676802624) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472298791108) (lf 1098966279941685268) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 139104127639725) (lf 3441009))) (node (node (node (lf 9597689991) (lf 17046683683) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286613) (lf 1062972118612672548) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728711) (lf 12617777212) (lf 1728711) (lf 1728711)) (lf 9298276040563618513108)) (node (node (lf 1187857) (lf 11543085084) (lf 1187857) (lf 1187857)) (node (lf 1126004373065187482) (lf 6936723444023752441864) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1843423) (lf 7674692304856976687146) (lf 1843423) (lf 1843423)) (lf 1139544861982818492)) (node (node (lf 972878685320413320) (lf 131954818023496) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 5302198343) (lf 8781587004781436207116) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642343) (lf 129755526299716) (lf 66528037642343) (lf 66528037642343)) (lf 3547567)) (node (node (lf 59927477723179) (lf 9371900865823608832078) (lf 59927477723179) (lf 59927477723179)) (node (lf 8781650092566125297806) (lf 8707664924895688933396) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523735143) (lf 3375485))) (node (node (node (lf 1122439) (lf 1008913531800387648) (lf 1122439) (lf 1122439)) (node (lf 134702322573461) (lf 1062965522482430002) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 6567806592340562624548) (lf 15101272277) (lf 15101272277)) (lf 66528306077753)) (node (node (lf 9731940489) (lf 927847081589604380) (lf 9731940489) (lf 9731940489)) (node (lf 12953559221) (lf 6051171644292049518604) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 134151828045866) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 303139) (lf 136354475212896) (lf 303139) (lf 303139)) (node (lf 99135754527527676485861384) (lf 10738581518) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638241481) (lf 3375445)) (node (node (lf 15906218149) (lf 1004393985764278284) (lf 15906218149) (lf 15906218149)) (node (lf 15101206735) (lf 130851816718356) (lf 15101206735) (lf 15101206735)) (lf 62129856946281) (lf 878307490117713936)))) (node (node (node (node (lf 1335435) (lf 11543273516) (lf 1335435) (lf 1335435)) (node (lf 1417361) (lf 116009215361044) (lf 1417361) (lf 1417361)) (node (lf 1728707) (lf 828755800662409258) (lf 1728707) (lf 1728707)) (lf 16577896691)) (node (node (lf 7453250302387237781643) (lf 900799095143366672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639541) (lf 15839518828) (lf 8120639541) (lf 8120639541)) (node (lf 2056413) (lf 8707709969688055742500) (lf 2056413) (lf 2056413)) (lf 16980599027)) (node (node (lf 10182836931262867980292) (lf 105564659515436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926223028284) (lf 7231862344203410636812) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852630117) (lf 129754720993336) (lf 7852630117) (lf 7852630117)) (lf 3473693)) (node (node (lf 319495) (lf 8265096207105371308084) (lf 319495) (lf 319495)) (node (lf 13624713357) (lf 114358739402766) (lf 13624713357) (lf 13624713357)) (lf 9224444023324234301610) (lf 3342691))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 129757338665068) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 855785095008075832) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905641320629)) (node (node (lf 1171471) (lf 9150395787665754980368) (lf 1171471) (lf 1171471)) (node (lf 12685041835) (lf 765699906710355976) (lf 12685041835) (lf 12685041835)) (node (lf 8389369941) (lf 7674692302657953431590) (lf 8389369941) (lf 8389369941)) (lf 14020088509751603462204)) (node (node (lf 10805764233) (lf 139650057355316) (lf 10805764233) (lf 10805764233)) (node (lf 11953940559313576148996) (lf 8707691942095406694412) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449944167) (lf 127555966140476) (lf 7449944167) (lf 7449944167)) (lf 3359031)) (node (node (lf 15637880969) (lf 9150539929242110165056) (lf 15637880969) (lf 15637880969)) (node (lf 1062970471896088716) (lf 6789140490831622602772) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 16980517101) (lf 3539313))) (node (node (node (lf 11208351879) (lf 954870334929666092) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 950362886608748582) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023647) (lf 1062957274937262148) (lf 2023647) (lf 2023647)) (lf 9298262528114529304756)) (node (node (lf 44531361882121) (lf 13825064988) (lf 44531361882121) (lf 44531361882121)) (node (lf 1548349) (lf 7231970428395444469768) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600517712) (lf 103365502009386) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 1269899) (lf 116562057658446) (lf 1269899) (lf 1269899)) (node (lf 15503843527) (lf 130851279847436) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642313) (lf 127557308317776) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)) (node (node (lf 59926403915789) (lf 9298239993616737894484) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412361) (lf 8707691946493453205524) (lf 53331750412361) (lf 53331750412361)) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 1122437) (lf 1135012670153392192) (lf 1122437) (lf 1122437)) (node (lf 103915996881045) (lf 1062965522885083192) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101272265) (lf 8560054952304818077732) (lf 15101272265) (lf 15101272265)) (lf 13872496543862660726840)) (node (node (lf 14026940557) (lf 1144019866924613660) (lf 14026940557) (lf 14026940557)) (node (lf 16980091061) (lf 6051198665889813790732) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 101167015591986) (lf 1876131) (lf 1876131)) (lf 3211529)) (node (node (lf 1351843) (lf 138554572243056) (lf 1351843) (lf 1351843)) (node (lf 128106595131529) (lf 7674647253467540111374) (lf 128106595131529) (lf 128106595131529)) (lf 16712016073) (lf 3490133)) (node (node (lf 103915460010125) (lf 950373879980359692) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178595529) (lf 828752502127525924) (lf 132505178595529) (lf 132505178595529)) (lf 1657386792662171752) (lf 1597468))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 116559171977244) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000655) (lf 14161117196) (lf 2886000655) (lf 2886000655)) (node (lf 14027399313) (lf 11007164452) (lf 14027399313) (lf 14027399313)) (lf 132507192107241)) (node (node (lf 1138699) (lf 1135023667417153620) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424759972) (lf 1062965523153518652) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2040025) (lf 8707664933691781955620) (lf 2040025) (lf 2040025)) (lf 1121531563521802424)) (node (node (lf 3422724115) (lf 1080977167783411740) (lf 3422724115) (lf 3422724115)) (node (lf 1564735) (lf 801728703997820940) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 127555295051826) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 10773132750418740527108) (lf 8264952087519248678956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8560262142083443769480) (lf 8560136005003482988558) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315742763) (lf 3375457))) (node (node (node (lf 872488965) (lf 13087703092) (lf 872488965) (lf 872488965)) (node (lf 1974465) (lf 122606553661476) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400632900) (lf 1062942981286101034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 9887580933094851559428) (lf 98965710602256) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12953526453) (lf 6936606350433440595976) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 8707800041680603316260) (lf 1728715) (lf 1728715)) (lf 2089211)) (node (node (lf 14295408773) (lf 131952938975276) (lf 14295408773) (lf 14295408773)) (node (lf 12953575585) (lf 91268860657676) (lf 12953575585) (lf 12953575585)) (node (lf 6778560549) (lf 104466221613116) (lf 6778560549) (lf 6778560549)) (lf 3227941)) (node (node (lf 1368201) (lf 9150593965840568942644) (lf 1368201) (lf 1368201)) (node (lf 15906611409) (lf 738678309751390228) (lf 15906611409) (lf 15906611409)) (lf 13429734148749317144620) (lf 3342697))) (node (node (node (lf 11074183301) (lf 16107462768) (lf 11074183301) (lf 11074183301)) (node (lf 33538661834789) (lf 950352990869733412) (lf 33538661834789) (lf 33538661834789)) (node (lf 974871) (lf 12349341752) (lf 974871) (lf 974871)) (lf 139104933028021)) (node (node (lf 113809185431687) (lf 9298023783451228373008) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819259547) (lf 936836692550746120) (lf 12819259547) (lf 12819259547)) (node (lf 16980386013) (lf 6789203553321033809962) (lf 16980386013) (lf 16980386013)) (lf 139104664527037)) (node (node (lf 14564139157) (lf 131954281152576) (lf 14564139157) (lf 14564139157)) (node (lf 13490495621) (lf 8781496932788888633356) (lf 13490495621) (lf 13490495621)) (node (lf 15638257863) (lf 8781587032269226901566) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 15772000427) (lf 8855392028460266979400) (lf 15772000427) (lf 15772000427)) (node (lf 100948774286038799349235726) (lf 6567806583544469602324) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 15906676909) (lf 3424633))) (node (node (node (lf 40133315338247) (lf 954870335466537012) (lf 40133315338247) (lf 40133315338247)) (node (lf 93091568025198314593337364) (lf 1004406082405629994) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002143725928598) (lf 15570567272) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1040503)) (node (node (lf 88520417992845) (lf 16912449564) (lf 88520417992845) (lf 88520417992845)) (node (lf 68723839311917) (lf 8707800026287440527368) (lf 68723839311917) (lf 68723839311917)) (node (lf 1013431976714764496) (lf 8707800044979138199594) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1148555360443547838)) (node (node (lf 10478164998020038606860) (lf 139651802185806) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874309) (lf 747685508603494414) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282196226605860028488) (lf 134155988795496) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3359055)) (node (node (lf 15906218155) (lf 9298276029010826690656) (lf 15906218155) (lf 15906218155)) (node (lf 62127843434513) (lf 9002857866071852417044) (lf 62127843434513) (lf 62127843434513)) (lf 9372026984762366017742) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 131952334995484) (lf 1335429) (lf 1335429)) (node (lf 4228177935) (lf 1004392886386851854) (lf 4228177935) (lf 4228177935)) (node (lf 123709085524113) (lf 846768000148668454) (lf 123709085524113) (lf 123709085524113)) (lf 16175194321)) (node (node (lf 10403029131) (lf 1135030264486920288) (lf 10403029131) (lf 10403029131)) (node (lf 3825623079) (lf 1071979319478042684) (lf 3825623079) (lf 3825623079)) (node (lf 1007691) (lf 7674674287159932289060) (lf 1007691) (lf 1007691)) (lf 2056315)) (node (node (lf 12013723795) (lf 1135023662652096540) (lf 12013723795) (lf 12013723795)) (node (lf 1040447) (lf 1044923083876270092) (lf 1040447) (lf 1040447)) (node (lf 1990819) (lf 7674692312553558081592) (lf 1990819) (lf 1990819)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 7600923348458071916596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925323) (lf 8781505941087655018510) (lf 1925323) (lf 1925323)) (lf 15906726091) (lf 3490145))) (node (node (node (lf 2483134469) (lf 13087801408) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 122607493185586) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 846774597218435122) (lf 134704738771141) (lf 134704738771141)) (lf 66528306045013)) (node (node (lf 9887652997286160605188) (lf 116557896908816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16711622837) (lf 720654014831771656) (lf 16711622837) (lf 16711622837)) (node (lf 1663131) (lf 127554355527716) (lf 1663131) (lf 1663131)) (lf 68727329366077)) (node (node (lf 188435) (lf 105565196386356) (lf 188435) (lf 188435)) (node (lf 869299194305118368) (lf 7674611223571009454092) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 107764756545596) (lf 16443613413) (lf 16443613413)) (lf 3244331)) (node (node (lf 1908901) (lf 7600959383852160712768) (lf 1908901) (lf 1908901)) (node (lf 14832672909) (lf 828750302298963988) (lf 14832672909) (lf 14832672909)) (lf 16175177963) (lf 3285391))) (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (node (lf 64324987412517) (lf 950373881590972452) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777863) (lf 1062952876890751036) (lf 1777863) (lf 1777863)) (lf 139104664461525)) (node (node (lf 113259362508938) (lf 9150593946049359642640) (lf 113259362508938) (lf 113259362508938)) (node (lf 16845791403) (lf 10738532360) (lf 16845791403) (lf 16845791403)) (node (lf 794719) (lf 8707691958588081111082) (lf 794719) (lf 794719)) (lf 1139548161054572732)) (node (node (lf 972878685320429716) (lf 113263120072776) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15369543813) (lf 107761535320076) (lf 15369543813) (lf 15369543813)) (node (lf 15503777959) (lf 8707800059272789360708) (lf 15503777959) (lf 15503777959)) (lf 3473729)) (node (node (lf 24741897609229) (lf 9150666034429723279432) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 6789203541226405904404) (lf 131405532684431) (lf 131405532684431)) (lf 69826572574799) (lf 3539321))) (node (node (node (lf 1188989885118226438) (lf 900825489529700416) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 103915996995749) (lf 1071979318270083114) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288969) (lf 16375873652) (lf 6510288969) (lf 6510288969)) (lf 17114783987)) (node (node (lf 10805715087) (lf 1116991671687872540) (lf 10805715087) (lf 10805715087)) (node (lf 68723570810909) (lf 130851011411976) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976446263456) (lf 127554758180906) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162371)) (node (node (lf 15100813457) (lf 138552693194836) (lf 15100813457) (lf 15100813457)) (node (lf 99135754527527676485877828) (lf 936836692953399310) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638257865) (lf 3490127)) (node (node (lf 130303739125901) (lf 950349690724188172) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192721) (lf 9002947938064399990804) (lf 62128917192721) (lf 62128917192721)) (lf 1144046262788341966) (lf 10939924496)))) (node (node (node (node (lf 1335431) (lf 139651063988252) (lf 1335431) (lf 1335431)) (node (lf 1360147564766511142) (lf 1004417075643023374) (lf 1360147564766511142) (lf 1360147564766511142)) (node (lf 696403) (lf 1098969579281874982) (lf 696403) (lf 696403)) (lf 1085498367919587536)) (node (node (lf 11476787339) (lf 1144046259834699888) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544570589206) (lf 14966816828) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1827037) (lf 7231970443788607258660) (lf 1827037) (lf 1827037)) (lf 8523833459)) (node (node (lf 46731190509587) (lf 1135043453861691420) (lf 46731190509587) (lf 46731190509587)) (node (lf 1441187619047702584) (lf 6567779557548658819084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 8707800052675719594040) (lf 7852597349) (lf 7852597349)) (lf 3277077)) (node (node (lf 15369412773) (lf 9150485879449511854132) (lf 15369412773) (lf 15369412773)) (node (lf 14027415749) (lf 8707800029585975410702) (lf 14027415749) (lf 14027415749)) (lf 16040943787) (lf 3195235))) (node (node (node (lf 4630814725) (lf 13826023502) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 122608298491966) (lf 12148170899) (lf 12148170899)) (node (lf 8117540287063797563540) (lf 1098976176351641650) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 112434676557187077582389300)) (node (node (lf 11611021453) (lf 138548129792016) (lf 11611021453) (lf 11611021453)) (node (lf 12819341491) (lf 720657313366704136) (lf 12819341491) (lf 12819341491)) (node (lf 6510321749) (lf 6936741474914936373286) (lf 6510321749) (lf 6510321749)) (lf 14020088513050675216444)) (node (node (lf 10805764245) (lf 131953475846196) (lf 10805764245) (lf 10805764245)) (node (lf 1663171) (lf 8707664920497642422284) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 114361826410556) (lf 16443547813) (lf 16443547813)) (lf 3227955)) (node (node (lf 1515657) (lf 8855365002464456196160) (lf 1515657) (lf 1515657)) (node (lf 990906280788394124) (lf 10738630676) (lf 990906280788394124) (lf 990906280788394124)) (lf 15906726061) (lf 3457393))) (node (node (node (lf 11208302727) (lf 17046986878) (lf 11208302727) (lf 11208302727)) (node (lf 64325524332597) (lf 1071979317867429924) (lf 64325524332597) (lf 64325524332597)) (node (lf 2023635) (lf 936853186835775550) (lf 2023635) (lf 2023635)) (lf 9298276040563618513076)) (node (node (lf 9346855575561) (lf 12080021532) (lf 9346855575561) (lf 9346855575561)) (node (lf 1126004373065121946) (lf 6936741458422261956616) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1827023) (lf 8560136020396645777450) (lf 1827023) (lf 1827023)) (lf 2089087)) (node (node (lf 1269787) (lf 136352864600136) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 114358605185036) (lf 13893181639) (lf 13893181639)) (node (lf 62129454243913) (lf 130855037943876) (lf 62129454243913) (lf 62129454243913)) (lf 3178821)) (node (node (lf 59926403964941) (lf 9371954909019137376334) (lf 59926403964941) (lf 59926403964941)) (node (lf 8781650092566125265038) (lf 9002812830075578630164) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523735119) (lf 3391869))) (node (node (node (lf 13490004103) (lf 1080969474624847936) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447589) (lf 14161428530) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564368585) (lf 6789167521225479897124) (lf 14564368585) (lf 14564368585)) (lf 13872496543863466164312)) (node (node (lf 114908697043081) (lf 1008911876090232860) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953559213) (lf 6272532573176966791180) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 6936804531906789441586) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 319523) (lf 138553498501216) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 6936714440123032567822) (lf 128106595147973) (lf 128106595147973)) (lf 136905372803273) (lf 3391829)) (node (node (lf 12684992653) (lf 950357387305697292) (lf 12684992653) (lf 12684992653)) (node (lf 16174948559) (lf 134150351650836) (lf 16174948559) (lf 16174948559)) (lf 62129856946257) (lf 1080971122617221136)))) (node (node (node (node (lf 1597579) (lf 13087637548) (lf 1597579) (lf 1597579)) (node (lf 1974445) (lf 122606285127700) (lf 1974445) (lf 1974445)) (node (lf 1990867) (lf 846770199171924010) (lf 1990867) (lf 1990867)) (lf 16846332147)) (node (node (lf 1155085) (lf 1008885487810871312) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 15973736558) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 9002857874867945439268) (lf 1810587) (lf 1810587)) (lf 16980599019)) (node (node (lf 10182981059645083369476) (lf 109962706092076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 175926223028280) (lf 7674584201973245181964) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315693637) (lf 134152767569976) (lf 7315693637) (lf 7315693637)) (lf 3490077)) (node (node (lf 843815) (lf 8855392017465150701620) (lf 843815) (lf 843815)) (node (lf 15906463885) (lf 127552879132686) (lf 15906463885) (lf 15906463885)) (lf 1941613) (lf 3178857))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (node (lf 33538930286643) (lf 134154579869812) (lf 33538930286643) (lf 33538930286643)) (node (lf 729159) (lf 936849888300892216) (lf 729159) (lf 729159)) (lf 139104664576213)) (node (node (lf 1140973579) (lf 7379562399781945344016) (lf 1140973579) (lf 1140973579)) (node (lf 12685041819) (lf 801728703729385480) (lf 12685041819) (lf 12685041819)) (node (lf 6241820701) (lf 8560136018197622521894) (lf 6241820701) (lf 6241820701)) (lf 139105067245805)) (node (node (lf 10805747849) (lf 109964048269376) (lf 10805747849) (lf 10805747849)) (node (lf 97926681115941660810297348) (lf 101164465455116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274535) (lf 8781713131959281877052) (lf 7047274535) (lf 7047274535)) (lf 3178809)) (node (node (lf 1044936279761125512) (lf 8855446067257749012544) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1062970472298741900) (lf 6936714443421567451156) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 139104396091565) (lf 3195253))) (node (node (node (lf 13355835527) (lf 1008913530458210348) (lf 13355835527) (lf 13355835527)) (node (lf 33538661720085) (lf 1004407181648838694) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826967) (lf 13154648132) (lf 1826967) (lf 1826967)) (lf 9298276040562678857908)) (node (node (lf 1225023080250851340) (lf 14227767324) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35738221977645) (lf 7674692286165279014920) (lf 35738221977645) (lf 35738221977645)) (node (lf 12986944728738600517712) (lf 104465013653546) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 33537050976269) (lf 123159127523406) (lf 33537050976269) (lf 33537050976269)) (node (lf 13893165191) (lf 134149814779916) (lf 13893165191) (lf 13893165191)) (node (lf 13282196226605860044900) (lf 8781713142954398154832) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293509)) (node (node (lf 59927477723149) (lf 9372026969911710318676) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434569) (lf 9002839851673342902292) (lf 62127843434569) (lf 62127843434569)) (lf 132507192058063) (lf 3506557))) (node (node (node (lf 1187977) (lf 1135014321366990912) (lf 1187977) (lf 1187977)) (node (lf 134702859460773) (lf 14161477688) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711950553) (lf 8707628904894762926116) (lf 16711950553) (lf 16711950553)) (lf 13872496542763149099064)) (node (node (lf 10805715081) (lf 927851479636181020) (lf 10805715081) (lf 10805715081)) (node (lf 16980091053) (lf 81373255860236) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 9002857882564526833714) (lf 1925351) (lf 1925351)) (lf 3293449)) (node (node (lf 1368227) (lf 139654083887216) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 6936804512115580141582) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150666052579048063176) (lf 3539285)) (node (node (lf 130304812884133) (lf 1004417075508805644) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858284177) (lf 846766900637040676) (lf 114912858284177) (lf 114912858284177)) (lf 13577312605488510992464) (lf 107213926793244))))) (node (node (node (node (node (lf 1106053) (lf 116561319460892) (lf 1106053) (lf 1106053)) (node (lf 7449436199) (lf 14966423564) (lf 7449436199) (lf 7449436199)) (node (lf 16175079633) (lf 765703206855852070) (lf 16175079633) (lf 16175079633)) (lf 132507192107217)) (node (node (lf 1006739467) (lf 1080987066810892384) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424759956) (lf 1062972120223285308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007709) (lf 9002812838871671652388) (lf 1007709) (lf 1007709)) (lf 9187586568371679461560)) (node (node (lf 82814444134824463330082835) (lf 1144027563506122780) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 532543) (lf 828750301762093068) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 129754318340146) (lf 1925315) (lf 1925315)) (lf 3375377)) (node (node (lf 10773348927599370608674) (lf 8855446056262632734764) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8560262142083443753096) (lf 8781496933888400261134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7449960491) (lf 3408225))) (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (node (lf 1974417) (lf 116009618112550) (lf 1974417) (lf 1974417)) (node (lf 102762089264516544363790356) (lf 1098971778305130538) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 68727597867123)) (node (node (lf 9887652990688889487364) (lf 105562780467216) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136902151184565) (lf 7231754255613330292744) (lf 136902151184565) (lf 136902151184565)) (node (lf 2056403) (lf 8781587017975575740452) (lf 2056403) (lf 2056403)) (lf 2056435)) (node (node (lf 14295670933) (lf 136350985551916) (lf 14295670933) (lf 14295670933)) (node (lf 12953559225) (lf 6567806579146423091212) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 7674728343549600366652) (lf 15906709733) (lf 15906709733)) (lf 3260709)) (node (node (lf 1908903) (lf 9298167918430513791028) (lf 1908903) (lf 1908903)) (node (lf 14832771213) (lf 747685509006147604) (lf 14832771213) (lf 14832771213)) (lf 13429788191944845590572) (lf 3178861))) (node (node (node (lf 13221666949) (lf 16107044931) (lf 13221666949) (lf 13221666949)) (node (lf 33538661834773) (lf 950362886474530852) (lf 33538661834773) (lf 33538661834773)) (node (lf 103367511432038938879508502) (lf 882808891795603516) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905641205973)) (node (node (lf 79174434898054) (lf 8265042144118633463824) (lf 79174434898054) (lf 79174434898054)) (node (lf 12819194011) (lf 1044923083607834632) (lf 12819194011) (lf 12819194011)) (node (lf 1810645) (lf 6936777505910978658346) (lf 1810645) (lf 1810645)) (lf 139104664395965)) (node (node (lf 12416458889) (lf 136352327729216) (lf 12416458889) (lf 12416458889)) (node (lf 117111478853765) (lf 103363488743436) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 129755123646526) (lf 16040911047) (lf 16040911047)) (lf 3375425)) (node (node (lf 1053936882281627786) (lf 9298113886230101524552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100949364644900102929465358) (lf 6789167512429386874900) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16980484269) (lf 3449251))) (node (node (node (lf 1188959098322862084) (lf 1008913530995081268) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 93091568025198314593222676) (lf 1004407181917274154) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510288981) (lf 1099008062188847212) (lf 6510288981) (lf 6510288981)) (lf 16712130803)) (node (node (lf 9731956877) (lf 17046683676) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311901) (lf 114358336749576) (lf 68723839311901) (lf 68723839311901)) (node (lf 8302034753247350751392) (lf 8781587021274110623786) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1148555359906676926)) (node (node (lf 85837127663780156267462668) (lf 123159530176596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535120437257) (lf 765699907113009166) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803303) (lf 130857722298476) (lf 136905372803303) (lf 136905372803303)) (lf 3408207)) (node (node (lf 103915460059301) (lf 9298276037806919712880) (lf 103915460059301) (lf 103915460059301)) (node (lf 62128917192777) (lf 103364025614356) (lf 62128917192777) (lf 62128917192777)) (lf 1144046262788374758) (lf 3473791)))) (node (node (node (node (lf 1597573) (lf 131954482479132) (lf 1597573) (lf 1597573)) (node (lf 7449600039) (lf 1004393985898496014) (lf 7449600039) (lf 7449600039)) (node (lf 132505178546321) (lf 936839992696242214) (lf 132505178546321) (lf 132505178546321)) (lf 16175177961)) (node (node (lf 11476770955) (lf 1144037461594194016) (lf 11476770955) (lf 11476770955)) (node (lf 4228325415) (lf 12617146428) (lf 4228325415) (lf 4228325415)) (node (lf 614427) (lf 8707691955289546227748) (lf 614427) (lf 614427)) (lf 8523849851)) (node (node (lf 7748434236364146507923) (lf 1080987063388209180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114341567) (lf 1062937482385784844) (lf 17114341567) (lf 17114341567)) (node (lf 1597603) (lf 9002857885863061717048) (lf 1597603) (lf 1597603)) (lf 3391763)) (node (node (lf 12148121765) (lf 8265006135112823734324) (lf 12148121765) (lf 12148121765)) (node (lf 1663115) (lf 7674728318260832927758) (lf 1663115) (lf 1663115)) (lf 15906726059) (lf 3514795))) (node (node (node (lf 4630618117) (lf 13423108168) (lf 4630618117) (lf 4630618117)) (node (lf 3557187603) (lf 122607895838776) (lf 3557187603) (lf 3557187603)) (node (lf 134705007206549) (lf 936846589766008882) (lf 134705007206549) (lf 134705007206549)) (lf 66528305913909)) (node (node (lf 9731940491) (lf 123154966773776) (lf 9731940491) (lf 9731940491)) (node (lf 1581241) (lf 6936615357632695353352) (lf 1581241) (lf 1581241)) (node (lf 2056347) (lf 129753378816036) (lf 2056347) (lf 2056347)) (lf 68726792364093)) (node (node (lf 188423) (lf 109963242962996) (lf 188423) (lf 188423)) (node (lf 565315) (lf 8707628891700623392780) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 8560226102284798001212) (lf 15906676933) (lf 15906676933)) (lf 3359023)) (node (node (lf 12416491657) (lf 8265042170506912530496) (lf 12416491657) (lf 12416491657)) (node (lf 15906414733) (lf 846764700808478740) (lf 15906414733) (lf 15906414733)) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 64324987412501) (lf 1004417077119418404) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023641) (lf 1071960076145508412) (lf 2023641) (lf 2023641)) (lf 139104664461493)) (node (node (lf 113259362508934) (lf 9298167898639304491024) (lf 113259362508934) (lf 113259362508934)) (node (lf 855787295240175770) (lf 6936714436824497684488) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 778319) (lf 101166478721066) (lf 778319) (lf 778319)) (lf 1139548160517701820)) (node (node (lf 972878684649324680) (lf 116561655005256) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8412670170696942895236) (lf 8560226075896518934540) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266164902) (lf 9002947964452679057476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506497)) (node (node (lf 59926403964965) (lf 8855392031758801862734) (lf 59926403964965) (lf 59926403964965)) (node (lf 8781650092566125297862) (lf 6936777493816350752788) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523751535) (lf 3187075))) (node (node (node (lf 1188989885118226436) (lf 954870336271843392) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 99517816152213) (lf 14161362986) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 6936723459416915230756) (lf 8120967257) (lf 8120967257)) (lf 17114783975)) (node (node (lf 114909770817679) (lf 1135006070465789980) (lf 114909770817679) (lf 114909770817679)) (node (lf 68723570745373) (lf 134149546344456) (lf 68723570745373) (lf 68723570745373)) (node (lf 843877) (lf 129753781469226) (lf 843877) (lf 843877)) (lf 3285391)) (node (node (lf 15101075617) (lf 139652204838996) (lf 15101075617) (lf 15101075617)) (node (lf 99135754491495030974873608) (lf 1062937482520002574) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 136905372803301) (lf 3539279)) (node (node (lf 12684992677) (lf 1004392886252634124) (lf 12684992677) (lf 12684992677)) (node (lf 12396716465226540187664) (lf 114359142055956) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1144045712696983758) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 11543085091) (lf 1597575) (lf 1597575)) (node (lf 1360147564766478350) (lf 1062972117136277518) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 679955) (lf 11141382182) (lf 679955) (lf 679955)) (lf 1990771)) (node (node (lf 11476885643) (lf 1135043458626453624) (lf 11476885643) (lf 11476885643)) (node (lf 1515577) (lf 1071979319612260414) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 7674692301558441803812) (lf 1810643) (lf 1810643)) (lf 8523833451)) (node (node (lf 46731190509573) (lf 1144052852273938460) (lf 46731190509573) (lf 46731190509573)) (node (lf 1441187619047702584) (lf 6789140486433576091660) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 9002947957855609290808) (lf 7047258181) (lf 7047258181)) (lf 3391773)) (node (node (lf 8412526040113556504708) (lf 9298059832039456702516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906513099) (lf 8781587005880947834894) (lf 15906513099) (lf 15906513099)) (lf 16846250155) (lf 3260771))) (node (node (node (lf 9463472261) (lf 14228414548) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 116011631378500) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834406036) (lf 11946688562) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 139104933028083)) (node (node (lf 11610988677) (lf 139647641436176) (lf 11610988677) (lf 11610988677)) (node (lf 12819341483) (lf 738678308946083848) (lf 12819341483) (lf 12819341483)) (node (lf 8389402717) (lf 93469628776486) (lf 8389402717) (lf 8389402717)) (lf 14020088513050138345532)) (node (node (lf 10134659209) (lf 136351522422836) (lf 10134659209) (lf 10134659209)) (node (lf 1613893) (lf 97865930522636) (lf 1613893) (lf 1613893)) (node (lf 15369543845) (lf 8707908141265799938108) (lf 15369543845) (lf 15369543845)) (lf 3391797)) (node (node (lf 1908921) (lf 9371873836529263165504) (lf 1908921) (lf 1908921)) (node (lf 1062963874826322060) (lf 6272631656766815633428) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 139104396091621) (lf 3482023))) (node (node (node (lf 13355786375) (lf 17046683715) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 14161313828) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728663) (lf 12751994942) (lf 1728663) (lf 1728663)) (lf 9298276040563618382004)) (node (node (lf 44531361898509) (lf 12885426204) (lf 44531361898509) (lf 44531361898509)) (node (lf 1126003272882405530) (lf 7674611221371986198536) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 2089183) (lf 8707709972986590625834) (lf 2089183) (lf 2089183)) (lf 14093884496544902529118)) (node (node (lf 1946378259) (lf 138551887888456) (lf 1946378259) (lf 1946378259)) (node (lf 15503794375) (lf 127552744914956) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642341) (lf 8707908152260916215888) (lf 66528037642341) (lf 66528037642341)) (lf 3195205)) (node (node (lf 33538124849165) (lf 9372081009808703979598) (lf 33538124849165) (lf 33538124849165)) (node (lf 8781650092016033906830) (lf 97866467393556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735787) (lf 3416479))) (node (node (node (lf 13490004103) (lf 1080969471201927232) (lf 13490004103) (lf 13490004103)) (node (lf 103916265447573) (lf 14966734898) (lf 103916265447573) (lf 103916265447573)) (node (lf 16711885013) (lf 6936741473815424745508) (lf 16711885013) (lf 16711885013)) (lf 13872496543863466164280)) (node (node (lf 10805715085) (lf 1116998268757737500) (lf 10805715085) (lf 10805715085)) (node (lf 16980123837) (lf 6936615359831718608908) (lf 16980123837) (lf 16980123837)) (node (lf 1990885) (lf 8707691962986127622194) (lf 1990885) (lf 1990885)) (lf 3514795)) (node (node (lf 352291) (lf 139653010145376) (lf 352291) (lf 352291)) (node (lf 114912455598217) (lf 90169483231246) (lf 114912455598217) (lf 114912455598217)) (lf 16712081641) (lf 3424597)) (node (node (lf 15906349229) (lf 1004406080392364044) (lf 15906349229) (lf 15906349229)) (node (lf 14027448465) (lf 747687708834709540) (lf 14027448465) (lf 14027448465)) (lf 62129856913489) (lf 1116999919636250640)))) (node (node (node (node (lf 1597587) (lf 12080021539) (lf 1597587) (lf 1597587)) (node (lf 12953428113) (lf 14161182740) (lf 12953428113) (lf 12953428113)) (node (lf 1728659) (lf 882798996190953514) (lf 1728659) (lf 1728659)) (lf 16443662515)) (node (node (lf 15944059559947) (lf 1080943082922541072) (lf 15944059559947) (lf 15944059559947)) (node (lf 66524816023605) (lf 16376291444) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827019) (lf 103365099356196) (lf 1827019) (lf 1827019)) (lf 2072827)) (node (node (lf 12147925139) (lf 113261241024556) (lf 12147925139) (lf 12147925139)) (node (lf 175926223011896) (lf 8707601870102859120652) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693605) (lf 7231979464182001549372) (lf 7315693605) (lf 7315693605)) (lf 3522845)) (node (node (lf 126455045701766) (lf 9150539922645040398388) (lf 126455045701766) (lf 126455045701766)) (node (lf 14832771269) (lf 129751902421006) (lf 14832771269) (lf 14832771269)) (lf 68727060930667) (lf 3211625))) (node (node (node (lf 10000375941) (lf 15033172035) (lf 10000375941) (lf 10000375941)) (node (lf 31339638579237) (lf 134155385176180) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 1044936279357980728) (lf 974937) (lf 974937)) (lf 139104664576181)) (node (node (lf 1140973575) (lf 7600923328666862616592) (lf 1140973575) (lf 1140973575)) (node (lf 12684976283) (lf 828750301493657608) (lf 12684976283) (lf 12684976283)) (node (lf 8389369885) (lf 103365233573926) (lf 8389369885) (lf 8389369885)) (lf 139105067245757)) (node (node (lf 12416458901) (lf 113262583201856) (lf 12416458901) (lf 12416458901)) (node (lf 11953940565910645915652) (lf 7231970430594467725324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 129754989428796) (lf 7449927719) (lf 7449927719)) (lf 3211577)) (node (node (lf 1400875) (lf 9150666030031676768320) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 8707601874500905631764) (lf 1695823) (lf 1695823)) (lf 16175177901) (lf 3252619))) (node (node (node (lf 13356032135) (lf 1080971124496269356) (lf 13356032135) (lf 13356032135)) (node (lf 64325524299813) (lf 1062965521677123622) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023623) (lf 1062963872007028816) (lf 2023623) (lf 2023623)) (lf 2023543)) (node (node (lf 1225023080250851336) (lf 15033171996) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35738221977629) (lf 8560136001704948105224) (lf 35738221977629) (lf 35738221977629)) (node (lf 1585320401457348696) (lf 7674728333653995716650) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 140204578824383)) (node (node (lf 10478020865789331144716) (lf 131955220676686) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15503777927) (lf 7674512145478718750734) (lf 15503777927) (lf 15503777927)) (node (lf 13282160193960349040712) (lf 129756331606096) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3342661)) (node (node (lf 11611234469) (lf 9298276022413756923988) (lf 11611234469) (lf 11611234469)) (node (lf 44535523123217) (lf 101165002326036) (lf 44535523123217) (lf 44535523123217)) (lf 140203907735759) (lf 3359103))) (node (node (node (lf 13490069641) (lf 1008922877850550356) (lf 13490069641) (lf 13490069641)) (node (lf 134702859460757) (lf 14966784056) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843417) (lf 93469494558756) (lf 1843417) (lf 1843417)) (lf 136905641238745)) (node (node (lf 14026940553) (lf 1008916274136809500) (lf 14026940553) (lf 14026940553)) (node (lf 139101174472885) (lf 738678309214519308) (lf 139101174472885) (lf 139101174472885)) (node (lf 1990887) (lf 103366038880306) (lf 1990887) (lf 1990887)) (lf 3326217)) (node (node (lf 1400995) (lf 138555109113976) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 101164599672846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7449976939) (lf 3424599)) (node (node (lf 130303739076749) (lf 1062965519932293132) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573265) (lf 882795697656070180) (lf 123709085573265) (lf 123709085573265)) (lf 1657386792662171728) (lf 105564055535644))))))
set_option maxRecDepth 524288 in
private def p25638 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10a272ec3551cb93b3e230814a9d9b1c5c384477b8f1e1dea386c7530e191d963f087649d971a7c17d86450d993b2601b80b89d8f13443308ec69b7305fc6dc4ec78b9e180436e8e330f5d3b1639d87469d87124424381629ce310647384ec1888210fc14a4ebf882a11ac08c862f097a10a2219c4190865379620c8de49d7b1e4475dc751063d3ae630087b58f6e1ed26f9c4511be53ade26585bb0d913ad626586c89d5f13347574e718c8639c2759c747063910de20c84c9086d3ac626586ce9d5f3a1c73e47318f6e1cc2756c419086d3aae70d87489d533a3433c4e2789a2389a753c6250d993a9634782ed0c563802751c38b09613a8625683ba9be311bc6b8862f1be13a7e16f83189cf7133425b868f1cf51ac625d86b09d3b046425e862f1c093a6e38e878f0fb91ac63478661082a11ac31486b09d07135c7414e99893612741694e97882a18a42144e9389a63a4a74ac3cb01993a4e23f84e89d2337b418d4e8f88f239523bac07f1b111ac621487750ef61f5c3c787c30fc61f7433a86d70be61ac2746c5630f853a2e03c807100413806266846f096e380239dc7e10e753a26336866f0a213a1e71c831c8ea31d4c3a84e858fce1dae3db876a9d071a643724e818ca213243664e7f860e0c6273ec46f0972137a70ac4d31c2939ee36c8e3509bd10de09384369cf311c42ad867a89b711b41f384da9cef35bc0104e758996398e17b8e628f2f1d0427887ad0f2d39ce23683e909b90ede20a846709b6109c1ec8337076d39c626484369cdf1f843ef8e2a9cdb173c3004dd78832375a735c4c30812139a734c4af0d99399e33586670a2139962628e638d3e1b32730c3091c4a38aa6f6cded0fbd397e1848c569cbb177c1e74e5b879617a272cc6a30d42144272bc41d0d42188a72ac419098e10da729c419086d10ce1a084329ca30fdc1c583b49c9f149c2e44e4d883210ca3c6c78f0f19392e26286cc9bff15bc6ff4e498b961802723ccff193e2f9c11f813f1a21391620384e49c8718ec32485109c8319a426b86370c821a647204e05882a3812720c6e31c7f175c2ed85109c7b12140a647d589a21f52714c4d31c5138ee6b883191c731e343c7874e9c6f134c23e8e149c6b1e14719c7e10fbd38c634f8e2f899616ec3674e2d8d1e38ae268866506121b62714c477098213a2713c6d91c4b1f7c3f08747063138362e786da8fab12dc6f48e0d0faa10fc3eb878709bd388e33283091c1938863328e0c9c0f134c7034e1f86aa0e1270ecd870d69386e3eb87d49c331f643bb84289c2f1e1c6b84e15898613a23bbc7c70eed384e25e8e11882a119c2148e0f8aca35c2706c4d10d1e37a436c87d50fae1f8a705c6a50cd2382626b830f0dc9381e23e8df49c0b10a43bb87c70e32058a701c5410dc5380635a84df1b0f361c3ea4dff8cd2135c2b385110d46175c3714dfd8832191c6fdcd8d0a2137e631286b49bef18dc32085108e2f1f5c38b4df5898a13a26f9c4630d0937c633c8def8f1a1e3c3e54ded8fc21d1a6f5c4d70cd21b926f4c68f0d6936a62698da89bcf11dc3424189806a06226f2c4c7068210d22a6c08f1b55152e2a6854b08c9378e2ca85e69ba7374c30f801f0a21378629984310cb9377e07380b89b6715242ca8db3033d377629986548e87016423242f18e4e0bc43d687429bb715042f3473f8e461f4439f4dd9862217840664dd7898210da6eac095038d0cfe197833e9ba70604135861f04711d763c1875c9ba30e741d884b09b9f0d5c1c24dcd8d8a0c0a6e5c53d0ac137261ac80209b8f02240554dc5865e108c19e4dc388ea1192345c047086204a2341c683089e1a2a3d0c7bf0f4137062c485c89b7f056c0ac80208e031f443804dbd89961b32376c6ed00091eae02d81c709fa067a3d3c5310b911486197852108460cfa3adc17b008a09ec0cb473387560e6425847158f9e1cca377c4ab07711b4e27887a70f9e1e4a365c6cb09361b4a08ec1050eb61bbc38a811c8deb1bd43d5479b89e21bd43cd458d8b1616342584dbb82f614d430f8197001608e26dcc58f038d36de36685c89b6b0cc40248537069d36ce00881c6877b0ef424c83b69b63120c1c247058f061c126d7c7030eb31efc3ac4dad8f521c963df87249b5716540e34da9898211cc2734da78d8207dc2e440cf8a5615f2066c0cd0022033a6d2c61f04e219626b5cd651ad217cc6b54da38c3e14a43294da1863a367e3e287c70e951d8e3db87629b3b134c23d840d09cd366e49789370ab624d26ccc4d308fa13a26cbc4d307e60e2c1e84d7f89aa35fa6cac08f03c602e26c9c37906ea11926c8c5950bd1165e2cb81c69b1f1aa43538510870f0d5c1ac819e87030e1c22683809b1b164c2c884b09b17120c0a74d89890605422b2c7870ac71f5c3ba44ef8aca13bc2b14d878fae1e1a6c2c1a917fd1db60d48afe8def1bdc3b64d838552049c0a74d8189aa0d541c583f107a135fe1aa83d49afb1a943734d7b89a6100426184e48bdb0e2c1d945eb8bda13f42f542d1890a05420a9c599096105260a9845102910b3e16884af059d35e6294857c9aef16c42e085109aeb16cc2e185109ae717dc2fa8d369ae3133423384b509bd35be0468091096135b628484f5008a065a58dc10b04712b460b98188954f2b440168029154d2b4658d802515a1) (q (ReplayFast.packedGroup 6 0xf4a7d7c5350ca53bd625a84dc8d47199477a46a18dca1ba476d86890d461a842a085290a2116662cc8099038d3eb602081969f57198433c4fa98ada15cc28847118e221d7419d4f938af61a22746c75f0e55111e2f185e10a210d861b0846486e33a3433a412b8efe1d84223867b06e204ac14b8f929f4f0aa40a84fa5898a3b2a6bcc5291af23e8e27f86549f4311fc7224f9f88aa1a127cec38f07753e6e3c684de9f33187432a4f97811602e27cac45f07093e4e03181509f230d541e74f8f8d3a1b226ffcf8b1bfd3e36039813302953bde14d8ef69e271c5c70d8f129f171dfc3b08e109f131e342704f0180e604cc7ae45b78b6e3c027c3c44f08c6052a7c2c46302993e0e25683b89dd315dc7744f8180863dfe299834e9efb12142bb82b30d113dee06280209ef315dc15986829e2f3c5c20a4f77869e14bc1dc4f7580b6067a620c67318813dce26585bb1e913dc634f82fb0da13dbe7ae84630d1117b61fa85ec8da701f40a445a78da6169a7b6c6991ed719a43714f69889a11840a74f6780fa05c27b2c6651e293d8e33186749ec315c42884e49817639241eb4f5f87160f5a7aec4850566053a7adc2831b460a2a7acc46302a13d5e20384ea8f9f11cc3e74f55866e18947264f538aee1a0a7a8c5410bd13d3e1e18e850dad3b9e2bb8ee69e9b12ac1dd4f4b813a0eea7a4c69f0d913d1e35286e49e8b1a742584ed18c4a3b427a1c68f0dad111622286789e830ecc021834e9e7f13142724f3d807e02e2754cebf0c5e3aa279dcd77071a0eca79cc48d0dad3cde33086d69e6b0b342584f33861a1b62798c4ff0ca53cbe3b283c89e5b02546d547d78fae12c2795c6610db13ca62ea86dc9ddb18947764f2786aa0f42792c38f07690f161a983c48e1f1c3c3cf4f238a5a1722790c38d09613c7e23e84e49e3b11342724f1b896a18a46b8856508493c1e04084810af63c1a78cc4271e2f158c3c384de8f73109c2b1878709b91bde37b87b89e2b1a3c36c4f139d861ad26fec4810af637f41c14f118aa21a1a32ec38b079d195e32e84f70cad3c3e23e84ec9e1b14645684eff89ba159420a4d8d9b1a17a2745c6990dcd1bc637887109cfb173c36e4e7388f61392708ce110ce93796260847309c911d623a8de49cbb012429b81969c23110c1b64dff8f1210a2326c64d0dc537f622f86869ba7123435b4db388be1a226d3c5cf061a1b7239ec6ed0e79360e1cb84b08fc3130c27247d7871e00823e8c35506f91f3e26084e88f8f00e401e843480af015c23247c586923932266c6650dad0ede26683b68f7b18e46fe47b788f23a2a3d6c4851bfd0476121811c8f5712d470847a58302374a3ccc2611dfd1e561fd8e5c8f27133473941898a4a06223c7c4cd1cf91e0e0bf87aa8ea705fc6d944e38b16369a267c4791b0510a626684e2846705e411941c182ee070219dc32f06750cf6197833c830f05cc0c3418d82e606321e2c4cf0789105620a8428884b1054212442b882a10aa270c4cd09c11b6626886d88db7134436d46d789a21b5a1e4c4cf07910f0e26783c2878f133c1e3418b82e6062a0c2c1730309041e3a981068e3b1e3c38e470f8fa21c3a3c0c7d10f791d5e3e887568e271f4438947238fa21c8a385c7b70e15111e3e384468eff1f1c3e246f38fae1bca39bc7d70e6d124e3f084928e5f1f8439747458e8a1e923afc7450ebd1bf63c186fc8e831eb43a044f18f9e13c2376c7cf0dd913c63c984f08e231e64278470f8f2a13c2249c7810925111e3bf8446820f1c4408346f38e1e041a002c6f30009136e26684da89bb133426e426b84d6043630f810d047110ce23a84c708651b7626886dc9c07135c7014e6b89a639aa6fac4d71be9148601985209bab05fc6ea454d82fe15326d2c5351b4936ee1388dba870f05f41c3459782fe165a6bec4d71af9065e0bd8196869f0cc41a74623883a188a087c41f021d067e0be819e89d7134c27544e989a613a2273c4d309cd139626984e48877106421d4435883210d221cc41908710f4626a83d089db134c276436186660d820e3c17f038d0f4e26a83d2879f13541e743d589aa0f521ebc4d507ad1bae26b86ea8dc7135c37146e789ae1b9a11cc18104712c6e0c08b1a8dcb135c37246e989ae1ba277dc47b1df53c2e34c8dea9caf19b472b4f098262052a783c35507fa0e12782c38b07713c0e202837e9c0719bc701464d8c9a18f471f4f018b563a2277fc25b04c6322a745c14d02a204847454efd871202741dc4e198c66386277dc4d3098610042734e058c66381270cc415097e0bb470c4ef98ef61f7270cc6b5023238626ffc669055a1a14344863b1bfd39162618e449c0b12fc1768e0489bf133426f4ef78cc619e277ac30d1cf53bce34086c90aa217f62ce85fc9b3f367c18b4ef187ce1802777c6450d093bb60888e528d3b1a7434d85108ec31f1c3b04eeb9dc20c5238fc7530e3d1f7e3f084d10fbe1b623dfc4d31be91cd63df87349c1b13447064ee98c8a3b9e1568682886f11e421b4ee581660082213c415084d3b8e23f84c51c8b134c7224ee18e2e1d226bdc47f1af53b7e0b68d9c9ce311dc7384edd8d1215142324e058232381276dc6690d093b6608c81628de300143c186f0886f194421b4dab82fe36aa76bc15b1dab0e3c2584ed38222058a768c4150222) (ReplayFast.packedGroup 6 0x414c0ee81d9042527ce24a84d513d3088c0664213842628344f481a10a9a283c1078a188427084c1068a610a9a27ca530ca550342298254cca5315312a1e82984d7061a24aa4f7c58f02fe116422d81a10a62153c28844959486414c543905101fa03dc82c891b14a6128c250849505a60aa4830826f04e627bc2c781c7002241c40de85271b6d41c62508495033e13cc6db4a87844e4142529c4d714860c941884a018182258a4f7ca5313ee27bc0ec8a00947728cc51d81d9144907b604781ec94d729ac53281cf150d29ae0e581d914d541be18e8ded0db941b654a8a7103a62a6a835c0f702e141a653881cd140d419e07680cc8c33186411950598626412c82c506583ae2962831c1db1535416654c831320b1418622e844b029d294e52981db03ae2a1a389c7130df5417e37e872894a729240ee8a5294530c94514505d846e188a82dc57f0b49416618684d7060e252a033c7290dfa019a829c21920a5415e06a80a6a0ab0a9c77750538436414452146358c3218d2828c4d302e140fe06980cc93e740fc4f9504f89aa135c2f5504d8a76157a825c4d70621412626a84d70c1217aa823c4d509ae18142f5503f89aa135c2ca903ea08b0c1416a4ef588ce3bd2821c66508ce39ea81fc5490bdd40de2f885eaa06b00b40c25031890a1a22816c25304ae3272813c28508620a0a6d7c02f067636bc052501980522b4202fc05f00b60f427f2c58f03ca375272dc51f1e8a36b66d685a48c0f16242a486071cb53d160168ad09d0301a4735c75f0dfd2f367358bcd04ba3202735c247048a2eea67bc47f19af05b47354cc78c3e08e2642ccc704ae09046424cc7991e092c67b4beb976a301412b8c4496672fac65282571a292cbe23b84c90c8639322eec5dd06b60f3a58ac4cb1e8922061bd852b007a0d3a430c5270a5a1a0242fc46d07b6137242ec109012600823fec46d08511fde238855b1f151fd623683e70fbd1e962b886868dcf0bdc37386991d611b9e2658b33165e141c00e85c7038e171c34c82f70d9a1b9c6dd82ce8dcf171c34c82f716662cbc74186cd0b3a003c283801d09f219bc37387f50f4a0cb23fac0f701711e963d282ce8dcf1a6417b8e2f16662cbc19a8e830d9a0cc4283801f09f23f94337866d08c6113c3738f0b076a0f643fe8b150f4a08e41968e8104e604043fa83f30bd11fd62e5814f00c621043fa87f71106204425a8467014640da3fac46f10ba220440787f51dea028c81a485d88de331c214485b8f6a1e2a3fecb33165e3a0c34c82f7003e1b9c2e5866d089e3c2c42f8861206208e4740885b0ffa40ac23584bd10ba1374663d0190f1531ce1b1857c801b003400d80b8966705fc17b8181059d2cbe34c82f7165e2c9e26585c10d9d2c5658a8b33198e075c5934b33839607345994b1598e6320c0e88b149937326c63f8b3103ae336a64dcc9b03a2072c5904c9ba05a327a58ecb1d192e07345a04b1d83a2072c58e4c7d99a62cb40eb8c7896872c440eb8c04965f0bdc74186990dce40fc7444b19965e2d0c59581cf16312d0e0ea9026965f2d0c64d81cd19ad2c7e58f81d103ae31f258fcb2f03962c7a820c1d51a6140fe2c4859520121b3a81ec0e701f60f4281dcd3b19da072c65650398126031a7f2c22d05ee1a647f28e990d9d3f9634c86e70b120bdc116901505ee1a647f282f7045a3a6277fc4671dfd40de26e903581c240ce3868790a0630bdc167502f87e61392816cb47039a336a815c16f0f7d40a658181cb15fd409e0ed8c76a04b35bc79e5023849a2fd2664c23f18091dee3bd867a966b332481181cf039a2cd2811cc8503aa2c52664ccc918e6076c5935021803204a280fcd6f0c9a02e274ec46b1d393dd601f8128891315247ba41699fba2b420afc15f091205a27e7c5791f9d1c3e387855ea03b198c49b501b808a012421a46eb89ea17a22dbc19f0cde152437542938d9e16dc366417982ea05e414950198f6a17fa80bc2ef02c9405616782d302b6071a809c4b709b940460c0817f059d403e24683c2a01b187c805c52d0ca9402624d849d05a9401e2bc8384a00b044423a50038a96067a1c9c3930041400627e857c8c9b00fc02184348b6f1a642db864c9fab01047ea4fff8116032a704c6a51c113ff63a2872a9ff712ac1d94ff988a211841c140c586ba03141e84ff78a660e0a7fac5050cb13fce3328e7a9fe318cc3d54f17896a3c5a7f7ce8d06753fb62658fe4800b02840024feb8abe01a437e87a29d5311ac7544fe98b9a1b727f3c69f1fcb171c3674fdf89863f7a7f1c47b081a0e127abc4c31ead3f862ad8c649fbf10242754f338d1e3cca39cc4150e7209927eec7250e05266e315862913353f6e0228fd98a6a065a763c55b1d8d38d636e8e3509b915162a2854308c93f5e25a84149f7b14a47de47df8fbe13727eac53103fe065a77ccef91bd13f4e33c877b9bde13720f6c1ed1b711ce63bd87388f371e6c3954fd186d231727e7c35507f60e127e6c3ed09c11f7e3ef87849f971a6471745658aca3afa7e4c4cb0b760eca7e3c6290cf13f16240857506f93f0e70d86b4800b027c0024fc1808202e27dfc5631f7610523c1c0950f053ef629386ca9f77189473a4005800a1d7c19d4fb98d1e38623d3c58f0f4d3ede23e8e449f6b1a7c17b8e2e9f67023c0e34fb187ea))) (q (ReplayFast.packedGroup 6 0xe2c7d84ea389aa3a8a883c34b086944166888d1b03a6333a881cd350d5a357a880cd810af943fe19d90fd8eae1e7a87dc5a30c0543e63148674a1ef0e2c1f88f9083130e2c0c450ef87ce43ba87ac55b1c310dc61b88414935b0f844d64e7788ae04cc73b45658aca35c27acc44f1eb143ce04e815ea10b0f6432e4f3b8602421231ec4cb080a020421983410c7a0e042b68f3b1f5143c61c580c4a1df0f6c4da50ed839e30727c6c4791f1a10d41a580209c4f389c8718318a1d7042c022812893e7011c4f950e987ce10a2778c55b1de13e6e7cd874ea1cf132c05a85c7216d043e08f810ea1cb030c6c0404b890604940254ed39da6394a6f8c6611be1438e3a487171d85438614e9044a1bf045c37850dd8176360286dc2fb1c614366171831ea1af0b7418f50d58d323ada869c7630f1543460ae8b10a19f03146df4fe38eea11847f14e3f8dc63d8471f50cd8a5e14b472650cb8c563bda864c52f0b91431e27e85c8a18b1f2c3c690aa8e8714242e4405d80ba1d0a7e3c46b1f8d430e18d90c19dc2059261dc311187542fe014818a821f05640874f779eee0ed285ec6250aa219da85dc4091b5142e620583bca16f0e2c1fb83b8882311fc20850b58ea20c6a859c2f918a542c61548c44a15f03345b947c78ba21bda1a3c0a302c9012e1a387c70c9a406c02550ad88be1b8a855c46f21493a5e25d8e969b3f367c33b501589860fcc80a865c9dab36fc76a50a987e6139a853c40d1b510d2632b84ab09363e641a4852d0765429625b84de9fa711bc7e946f78c021bdc1e44ebb9d761f32851c7510ef9111622084449baf0db46eb4ddd886a377472950a18f6a1f6a1b6c55b08e21dfc1b684431cf1104620884eca13f18ac6364fcf855242126e1c1331b8527660418fce933727644cd89a6a13b18243714ff78906020c154818f1ed236dc1458f5b1fed1de62388778a097412c18b4f5580c605224ecc23b133618bc4ec4e118c9e18fc2884da188f60fe42724779884a1de42b187630f86384233ccda10cf1375e3a5831e9b9311cc6eb47018666372233ec7010df50db63bf87610cfa3d541b6509b8aa206f284cc663053a19e284bc28b0a5a36da84ac6290d69424e0408384a12313ec28686549f4713cc7d1508f9a1e09746484bcd979a322c67a824b17b142360cf835b0a920f5a845c4fb0a0615f2536c5010666141c19a8a6ca1132964510824b14ed421e0229070a10b063c14550838116031a830ce331b4d370e1ac8dc289d30c3c83084e89d2f11ac74b50818d5a358a83fc4f50a0a195283ec4f50a0a194a5e9c23f17a541ee22584b0a0f3187c82c50778a5a14bc21d507586b20e12839c6251dfd41c629881969ef7030c7bd506f8d321b3a836c30f1af9419669a8ce903a6357a830c44f1e8d416629a865480ab01540cf4ff589ea3fd2829c17b050541462ce86250da1412e3da874ca0930b8431586b49d570c5c75586b2a08b19842e78f85861641ba784c0070012031a762c47b07f2387a148c31d1d8a0a42767c4911c4d348e23c81211e11043e11a810e9a3f112422b814a821f04c40874be1889e3e12403c13300c120165f08d1f0846348a037c44d1d9d01b6402880700410006036800100dd19de33b843f0cf940be15486d29e4f213c428802087fb0ff4793502d8cda08e2815c47b07f2139a80ac44d09cd396e0ed8e5a9b4f19946d34eff896a3bfa78dc25b2059105e2338f1a820f105c08346f3882e1bca20dc4d7083521ae17f886a93e714cc4f94fdb898640ba3cac47d1db5062626b879482e705cc0c446b189a21ac23dcc467096a1ee24fcc47313f13f2623f902a9f8b0a047ed4f1f898a3c7a7b0c2371cad0f5623588848727173480786da86bb0f541e9835d0725386626d83e71c0b1e2c3da86029beb05bc3e74dc38832370a6dbc28b0506187c32948859c0a124470c441b88360ccc242866908c921ae32286ca90cb2214432862910d52216317862b110931f622d84b0963b11cc2608e4c950f0cd428383330a020ffc5434a9d86620cd42618409076528a62028a2895330cc428584f908f210d472681270ca92a5e0418a60950f179c1e74a8188ba0542536c5e707ad299e25786ce881f103c5144a6186620ccc241838294bb2c7463e4a55881628d20c1c1831632076458f42c7858e12c2529c69f0d9d292e1fa8a3586620cd47e44a2986620ccc03f848306fd286619883331f89284e23b8434941f0ac471e4a0b8c8a12141568eda8fa30be40c782848d731c5c70d8ec30d710fee1fd87d093f3130421a49f388620d3a35dc56b1ec11a8623e86690d411ace35984870d7527be2d185fe93d311fc6fa44a18f0a38cc7944495869e0eca178c06301c1084e25184a104264114178849520960c9426a89e91415125626a8a13019a03b451a42f185e2084c4f784950416299c514904a93df0bc4109904920d912565368a8d040a072c53042f184264164829891b05e22a741058a7085e3135426b82250bd5084e82c905304761284529849504263f942c79049202a071c11b8011003a023c4f789f314962a045098a9713f2075c1088a5d033e13cc11285c9206a1aac1784a039406075c52a49f384262a545298a8720a641242c784a1202a08dc0e3801d13de023c8328a0693df06b44f74213952a2a6c4f98a99150e) (q (ReplayFast.packedGroup 6 0x2ff28ffc5050cb547f61468c06a1ff43fc2b04c6783521a0a631cc6306d2316a620cc671882318a8fdd1fb184a074462651fb83ba075460e51f9835a47de63691f598ca19cc62251f384fa3f628f8c29d18890cf6292833d1d1b3a340b951ef8cd23b6c34c8f6d0c6e1a2436785890d7547a624291e8a3db0d4c1ef83c8a3d73b0420a51a18baa468477a51e9856605428f3c29d060e3aba78bc6291e2d479618291e38cd23d1a8f0c2a71db53cd61658f34a3bf192c89251dd89860fcc1da4f898af63e228edc4c909613e3e23f84c509ca190c59791bf22c61a0c335852b07423e3a8ecc16d1c0d475e24282ad029d197e32f9162a3ab132c2e3919a9e73030479c51d382da2f528e8c64b19f1473e16782d502b2331a8e6d03309c13fde17c8ff6a02f028c80b51cb814603828e4c07d029d471e0988e3ca38b12b424e8405068a02cc1da4f8989020e1266fc5171f112e3e5cd860d17412ace5c98ab306d22e3a56bccdf06d22b5a553c02b154d38167e683ed1c09470e6a08cdb2383081c65f51bf8f9e04fc6e44621a25a2c6c31084b09b13020c6c44e7f8262047c8d14e6585f63992434c2991cfd053685f88688297052c0da814ca18f06e40a447c781821f1a73bd0bf126d21a673b893890cb219443450bfa17e25fc319896aa17f18ac317896ca11f0da46d74e778c5224c202bc13300ad225e27990c69107148c85f4869910621a431988969ae704c473b4d3d9a7a35cc69785f31a6134f66998d390bf234f2840c4cb1add33d68408d649777350c3398d3a8f332eec3cc908e9903097c640424984923242645cc8b048609646414c8b9916093467a51bd861e1b9a8ddc573032a06f276cc4bd1db146e626585c71ee146de24282b31f251456013851506d2108c19e90fd0ac146d628f81db1e89328e8da8ca50a3a328a8dac5250a3e35328d9c66122e542a626190a8a24f12fc1779126a363418426f519589963b2a435c6671635150e4358645232a150a8d7c129029d38363478e0c9d3f0a6474f51ad81060e12830d0610f093e6e7cd831aa3570a7473f4f219e4214428d4c29d22b1469e1f991109c4f19941848e26a34b19a48ab51a3855a38f28d0cf390f09150e36686830d0a150c34e519f9a7e327c0e78cdaa33b13142dec5bd23371a7c17e86cea3331e343c751978b7214428cac64919fb149c3414c9d816202dc0104711865e1c42628cc9d175e314412d8c38993b32745d682551765327612982611885321e1b3833a97ab11fc27643ef8bea0f041f74b1f811216140e04b198b7e0ef2122cc8716322c7c12f824517a9321e67e8c87193a093c6414c87848e09846434cfd97722ef41248bc0963f2c645e7824d17c92c66131825d049633f2589cb19163e07740e98b12a32714640c5519198a60c8462b518f82da3a4a03ac4830e02008403a837ea31b04447eb518b82de3a4a8c4c07f0906131c1a08475080a012c1bf81210e0202bc7925187a30e095c1258cfaa30f2f7c11f8bd68237041408d5185976a092c61b5183a30646145e182471911461612e824517ad460e64f8be7049633fa8c0cae306d234b28bfc273163545f64288825109a0a6c8be477b88de1dea8bec46f096e13743c4877f0cf619dc315901ca2f71c5c3c384e0a06740cc06e51799bf237228bbc51706d200048bace6b067545ce237855b09b637bc33a5171883e1064094516f809e009406a8068a2db144c29e836b0bf2157a8b5c3e322913ab675f81190efa343e38f815e99f311e47564c919922321c67e825119f132466488c9d047e343a648c23d048a32428b4d12d14e93ce63b28e331e71459e23c84c71bb915be33586670a2237dc2b751658b1e162c16a5163890a1a128b0c65b14261952725c6991c95457e5fa8d1d04ae32ca8aec419083a196a8adc57b1d8b020c7625159860e0c7279cc3c9078e110c79c4f858baa3e128abc6a50dc5455601285131f130da419d4bdd83d641c25eccf891b4d22f606988bd135e0fac4de4bbb97b22f7412f8bbaa2a70ac481851518992190c731514f861238b67488e2ca29b19a47be4ebd9d7a3f327d7c58f1ba90a1e7d782869e9f36fc751448b9e9e122c095514b8c663bfa86ac2990629390672090d4a29312dc2705147802a006c06347c58c8e11dc3e24fd788ce3f5a886c467221904ae238812aa28b0f943004e4981b239221dbc4b5076d407e20c901e8d7312fc35c4f8b88e23e2a864d0c90769450e1c6859aa283190c219513f84e244f630f865a9b6711346d9513b87d21ff289cc3e109c13f0e7e18748a26f14d432d51358d1e0b84730c2991cc12a3633586889407280c5465133808a065a2b4c5690d1144c6296865aa25f1a3c35b512d883e107411c512b8dba110c1c9512986b60f42877cd81131926b64d690ef136126b61f389aca24f168c35b512588ee39527c4cf890fd1448e00b801d0666031c1e8456f8ade1a0a890c0831ff144261549108a23f43940104ff989063fe40a7511980920d3a7d8c5df1f613ebe7d7828288530fb421448bda23222f41f689b0a23b0eec1de838b0825446e63f8caf03aa2c8288cc3e907ce230a88bc4b71bd144562dd84030765444e20e8658a0a706048294d8b80ea362a888c38b07a5443e2e386d09b0f361c35b510d896a1092885c5a31a7d44260418d8a9f63) (ReplayFast.packedGroup 6 0xed2609cc25182608140738b6e985f120c198833301060dfa616c62902de31b243fc62910fd309e05a85c8984732bc5ac81cd19dd29c60e78a709633102c05a8b189533131c54c4b138662003c19a801d098639146bd840708e63ddc1d985bf0171060e0c18b129833324460c8c8119153066648825519152986041857b14c13056198800f003e007400b8839165e3c9a607c83307b61f7a606cc0d101612fc25e8c0e981b12dc25c84b5181930467e88c64981f0cc44468b2f10fd3036198800f003e007400b806d165e204a51ac4071469302e3258438981311e421a4c0788de3c5a59dc4c1153110e623c8438965343b49054b17962e2ca40e78b3a97ef40cc26e4a67893a299a5edc5d1136d2ebe2648e4c97531634727488384b2220a5d3c47d0d012e9629a913e96cb11a42ad90f8960b0cc45974acba14a10fc78a4ac7990a2f6a562c4cb1d452afe3a59158957b2af455f847f158a39144924ac58be208aa55fcfc912511db6184876d1d652af60b689290f7f11fc3df4ab9870a0e041a28700956b0d4c1ee85cd201e3cda556c4ad07651e761838e9e8873049c21c4781824e477a2d3c5ff0d2a1a5c2d3476d9c661d942e683e522551c5633286dc8db73a4436d46f98986462a34dd01b1fb112ee49289270ab624720a9c15305b10a4e25d82928c6b187c8bf45678cd6159c3444619835a0a122b0c69b1b7913be23b8688852711a420a4145880a0ee209cc1450272119213ac4071bc909b62648699052505de29386050b9100ce37c8c0502ee31742b0827500661be402481c90a6e065c13681d5034213bc30c83a3160e2c141468b008c3330f4617828d181d13be0e481a1035a14dc024819704da13bc6188c3f051a3042277c1c9034214dc0d58049032e09b411d91f30eb607542fc8635155a2ae45d38c1518120dac277879d0e2a186231ac635157e1e0455e463586d601448b6879d0f461c5437e8635051a2eb430c8c428c6b14545d5456184ea05dc01981d30b3a07248fd8c47187214dc0d58fad035a06845608c4b181a01441d18c4906d645b43d186fd051a30b41378baf0a2b009c035427582ee00cc0ea86f90b3a072413a81a9241509d6602876d04ea3eb429b8d8482ef1be40bb81a9180905de37c8177180909ee1028bf682ef15840bb8515039206b461f8f550eb609ec27b81a118222c6c1468c308ac305dc5d481ab035a2b1a0bbc515066e00cc0ea86f9039215841b483650c6a05dc0d481b5156d18d655a8aff0c6a00fc7cb8b63040a2ab255ac27b1f8a01140d58aa3158a18d405c83a7003204a44cfc4791c9905de2b083690df205dc5d281ab15691e061468aac82ef1be40bb8c048a432f8481841778ac20da419b859d0a4205dc3c084230f0215440d58abf0ce6096c5658683133d2b2e263843a8a4315841b4851504fa14843c0c1ab159514862b083690a4206ac55f45218a2a09b42b083690a4206ac55e463581e603ec56245618066075437c81c90ac2008c0158aad0c6a2bfc55b80f31f2e08145b14635955a07540d582050f01158637c803303aa158431a853d155a013c28e920c8c6b301429e81c903422c0431a8b648ac3158428a851d006607540e48ba9157243fa5d4c6f918092ae60d481a118162c04339804123e63052556caad1572068455b4aad834a06ac5fb45618066075437c82050ac21e040d58c048f03072455b8aa3155a18d60208bb08ac3014428dd21319bd145601981d318a500ce0198561183500ce37c8bf90b3a068460380330c6a05da019c6f917f200cc60e81ad18460684603853d0a36307c0d58abb0f020a5c2ce8c271bfa095428a86ad0ce61b2c4d540338a36307c28e878106c61be45fc859d006605dc0d681ab0342309c6118abb180e19cc08ec53d22a900ce08e827b00662ea228dc6f917f2146c0d58aba8a37158460d86f917f201240e48537032e146c6138271183206848fe45618df206a45fc451b8df22fe428d81a1180d146e28d86f917f21e041b180510ac22ea4013806b0dfe1d140d68c230ce6372a2b0c6f917f2072402485370ac2065a3c0c6f917f206840d48c0718361e046318c1e8ac309bc2b04c638092072429b81970c6a0d3c4cac4c719f11e0637c8bf9035a308c0d08c070a7a318c55d85130352306c2ce9207183a265428a8c270c6b09c42b0c28d1831145611d83690a2619cc35685150ac22ea43cf826f0f0218d460c49958b3a1be45fc8c63035206b461185130342301c29e9207183a2aec1b48c1b02ee309c12a86730d062652903cabb06d200ac60d811d02ee309c33991558ac237163cf87571bbd047613d827d1752309c6e2827d184e108c13682751832047460d4ddf8056337a290c033084604742904c638df206ac5fc4c33802202e230cc1050c312ec60458dde8df3073c614417783923f1429a8fd91f5a008c024803b2422481c0d681a122aa30945d88c5b18c6304c0bb8089065e014403586f90dda04146dd8c32a2ab075460f8c23180e0da48aa921580a2484e3af86ff00d548465878b0b154606b40d0851d161a2c041b4920f80a248368ba806aa3f747ec5848b0303a62c3a905cbf91806074c5fe520988463172876d20903b243b2904cc2503963132903cac903aa2aea902cc29039a3012901c667047148069008bf903ae3072900c1d1039a)))) (q (q (ReplayFast.packedGroup 6 0xc1c1484eeba1820c52665ceeb068d2cde59b8c89039a332a85cc23f048632ca83dc1c70b32056c258506782120bec0944c75962e07540ed8c74a0670bcc1964f13897e3c4a777c485055a3bba075c053079603ac819505b8be6416a823c51d005e0cea819c095019540ae0d583a11b6a06b41c2502388ca03b452046238c6e188a80dc4cb07713ffe0738ffe9fcf1a0434482ab22b930960198b0f184a07346014d93898e3a8a370c4c5205515f623b8464812715042c485e70dc21b7c823857d1fce024c399457d8a56364c232857d08ee3c241a7500f898e3c127f3c059018d3f461f68c609f87132c1da475b89020dfa0fec53103fa1d6a7c6c4b922f6057a7adcf230b9214c4124433d86d20cf27aacc93048232227a0c4771e82191c3404f4388de18ac8628ef69e8314ac2948e4c88370cc420d813514253ce625c87929e5312e4616cc2d06353c9e334847d0f2a14a43444ddd88f23772776c36306791a367e1831e82c712fc346849b0e2e386c0b18eed0d693c6e1f9838b1e823c12077c0ef02e11e9615587a4892f129424b83ba9e2f0a3453a4ecb85f2246a75dc705014d0636291818c9d73115c224814e94bf0a3452f455fa1fa157a759c419083e115c22491ae9d0b114c224838307460e12732c5190a7a157a720c6091c7f16242f44e1f807e45c2534c6c51c3d29165348a5103a62912534c1d9039629a2716c44920f5019e014825700ce062a1f7c0d907dd388e2e786da9c3f14b48ae4c9189e613d42f34c8b802e00740634be58906020c70f42c985660b243444799812a031a12ac79904aa3c6c5de825917c909261248c8b1921306621c81708493092460c42558f323c6c128825517813836076832502e211fc7ed90669bfb417c0354dcb88fe3f6a164c66906210b1e16482c68ee3009406d806887df321c1b387590ee20fba6dec36518252b961b48ae49b0b00ac8bb4c13806a304a19ec0350679357e5258e40990f14746434c818996320219fc525067d1e9e0f587a6974f19a45d341778b1205da553c063154d30fe19a8c3e94db29b40644a87950e03223e2c4c70f89292e52580c89a07131c7c64cdf8d4a38fa002c32f00090dc6235837099030bdc7f34c638996445261fd123019130f623690e8867f00d419f4c319d0a47b2277c4f309fe19ac2b584ef0cb530b63a7878d1f990d1e1718346984f00dc7cb40f5806e023c07a80b8982714947f78172981f147c5684c0d98d631a42f98c6497e7092c1278cb297db131c8834b8f9c2a104a5bfc4f523fd2a768118bc2952f340c5f682411a2d295628f9018946b2d546af81db195117d66358c610bea31a243fc949128218a44a34495a176130c77d849490bf0c2c706483585c60c6a208c16d08211ede094802102661eda3efc2a923911dee43f888c8ed3063c7ad45e58a0e13e454e44a1a3aa246a21cc47f1e7d10d605180dc881f1da43f28ab487273934140843481a30c2c36e40c98192210425088590726034442891bd105a479c3fd40d1906a032442085e5081e128442c8017003a0e4c23784b709ba1e243bf8439105a03443bd4439a19620943318331053a42647e3862508711dee83685cb04521fbc0608b8e881f0f8c1ed87ef081e20ca250c3930cc61794064884108de20d42508fb510a212dc347830d0fbe303c1f1840f0fdd12864208663105a0c243fd84a10f1d179641a80c9108221241f083930bca1dec42c85cd08de1fec25c84dd1d721e2a3bdc8490bca11bc33187fb097213743c4877f0ef6217c14e91bd105917962ad85e51065217e428846f0ce20cc48be86750c4a18a421cc439107117962a88a9681930e4c2f2882d053a217c4288a35019221642f2882d0726411442440c990be214426285e5105a0e4c41a8331003a005c4f4918f0fde032452a89f9027e2dc60608b7e94ab214452a87fb107211ac84c87cd0ea20c7c17191d5157929561988625163a399441c862f1049217e1c986710d562cec1c985e5105a0a742f2882d10720e4c3fd82e70c5211ac75d90988bcb17947e488508bcb179441c83930ce21aac59d45e59f9221441c984210a1619c427c86ab0ca630b21c9c3930df221341c988350a0e14047db8a550bca21643fd8fb710921734198800f003e2dc44288c15165e3e94412812910bd2dc6416868f05ce2db618486da953b2a746138c3094c30b9c7114a55909a141c28086690bd2455a1c9c393108128a618482e71c59207624083828727213440e83930fdd207642684d9072628a452a883507c6216440e88490b9a30342708f390f0929567058170903b2074419846d07c603042ea91ed0eca1e1477a90a5182928a600b8393003a032441a83e309b203045b68a2908c629847be8412945320d406080170726007406485010a0e106c2f78b710baa216250cc3091e5113362e684cc903b100c50c439389b2303440e883510b219941c9882d14aa28a41148848945317347a187e90f1a136c514883294ab21643fd88350662003c283801f0a02214460a8b2f0996295476585e51092209409485cd10bf04645f943938cca13646068309145220cc1a9846d07b6217c73d878510a21d947198a550726212258cc4c71425207635283310a0e140400b8f6b033e17a458c8609217203dc00e8507038e20740198c1298630cc419a84090986) (q (ReplayFast.packedGroup 6 0x6744b848698e9221a22fdc4470199067613285fb033a37ee1898dd2833b12f44a7893312ea046441d819c8bf709945058267141625d41898171115e395c3a487171c360d1c8598922842f03041f2821701be18040cc80632135099613285fb0e22221623384bd110a3c2c1828c3189be1e443a88e9f1269221623388848e23282c23384bd09be1e443a88ee512f517ee4b8826584ca119c25e84df0f161ed43c88751090a19a43528f4722ae0c142e587110e6e0c7418d829705b61a242a885fb0b3a3ac2388c6691dde1c4239bc467097a137c3c8875112d6395a388c467097a137c3c887511cae0b8c173821b1251099613290330e220b8c16f91d513091c468f186a5090a24cc41e884105320acc7b5866909ae1a143448d1114fa18dc3208e030d8e0ae46fd42658cd23d1c18291571dde0994133c2e712e909962e58eef12ea0c6c3a687b50e92386c24282ad186208c610d8922833b18cc1838299062e3aac3a387490b42167c39d87370ac609941338415052610ac11880351d8206743885033929e24cc7f889749863168c3598c310bf53fc608c82990c660c7c78987489f9b04647f84ef39e3e0f647b685cb1e160c14262869908fa19a43ca8ef3052e412a76cced91dc2435213bc27f04ee1e5277ec5050bd13b961738e569d9b0dac7f54eaf88ce397e26f87910ea2395e183831a97cb11f466b488592f6221449a496b85be0b9c49c494f85be0b9c4d345738c8a0aac3ca444192d20a46148896a87f317441c8c0c123d90a4668e829121c225ba148cd1d1cbe3abc41c88370cc60a748d4874b0efe39e44a783f917ca15442b986770cf618942208291045a395c7d4844707223e42757cd1d1cbe33dc456895b23523a6e26180c10ba21d1c3a687650e161ed48f683c70802253a72fcd1d23ce259a6e9d1d5045534762458940868f12fc68e8346878f17441f280c10bfe0f1c06e859d1df926e606889b88f6317fc3d787b10eca386c6e983c69bdf47146df459b8722166a618c6251e211b4e099815080f3048c03c454382221b4a17fc2ff0996150a274c5d5018230c2245cd5f098637bc2748efb1eae33dc23f8fc9115a139c72f896912de253c4b683eb07e6156c26886610d1e122c4ad4e5f9c6e25aa6f7c16f1abf03444b34b2781462c424f0d127214227ba4eec15f1d9a03824edc3251a491a8641b86a112dd274e25f91271d36405a4e8c55b0f8f0d4c3e3442988de10a24e7c4b91f99272605190c281a3237459380d0938f16b48cb49c585be0a7c18f49a19bde42624cecded106903460688941060e25ac14e8eae8f5b0bf488a40d181a21eb44d08941133a271c45689c923ca12e4794831b13b61d3c3c6913b09c245ac4e283d9139e15ec5f249c985ce25b24e3c4b912d225b418382e706361d3c3c684db13a213824cec99d115a12e418389c705ce430479489dc938f278466689da933b086c4ce49a1a32a03424cec96912de248418388351bda369a3d6c99d106e20e43d6499da1b6250425c8577044e22b44ce830706361d1c3a78e330f1a44ec27083d907c6271c7b289c8933b0b8c173821d125103460688d5f1282274c4568e5f1342267418382e71e51397e16f88ad060e3ca44b449d3897224c44b4896d060e0b7c86a874f0f1a136c8a489d1929e0f84783895a939327245f289d2938f271c5f289d09abf4534068894112de24c489a896c81a312e44a080d1115a357c498896905320b7c75e4d5f9abe03444a0896f09b20c440b88e5e81a325048ea84b9044e0344334893112d2248414c90d90e9e1e3426d91b7129d034625c893112de3b9414c82df01a13b962e789689abf20dc6af40d1863e1d1c3a78e330f1a137c21f80d097b305c46294b27964e2f644b791bd12da25ac25c8ee5115a42ac3c387171c3608944b482191d0e2482772c30f02d63b9415290329dcb46f44b6896b1e8624c26fcc6030d5a19d25ecc96b08de2f64351896c97b325ac7da896920c21e3a593ce0b12de37e4593896d12d21a3c25c8da70fc6386c893892117b20fb410f88ac9bf32c9c15884b912da37e41778221124137e634786a3061a11b47b2894f0fc615d470d8df90d052c9e15884cb0d3e0bdc731915f164e18dc2d88837107235dc733856b20613a360578ee49d0f405c68ec491224d33361f68bd8991f028c0af44299d0e10a2245c40f0b9a0d4c24549d78b9e17444eb433f9d1a0cfa63acb471a7e075466d4b1798ea333458b81cd191d33ee68e8cfb1912096468446d382d60abc36950b998da098c5da4d1da172324c1268d1c9fb341c47ec86ca9fd7014429e8fea8a9f1134227854ea2f71a7c16b5177893a0b5a1e7c333066a0f3c064515f85ee294a8aac41923b515be24285671bee15bc8b1513f8026001c0944baf88f2132472e869b175d3936264843a9bb71a6c7264bd38b1218146ed4ac797a62b1a7aad1871eaa2f0a005c019001602e2810c009204144ae8af8bdf97be096412d8bc297bf2f7c1318c929943096465051238a6a3eb2756c0a31d593cc62798f30a22b1a7c887c4cb221d441e3ee871d02bd43fe25681590d160eea03cc16b00f205226c5c1331b151b7e25586df07ad43e63528e02a1db131c23b8e4ca1d31e243bf87870ac611b488683690ce943160b88148a1830c6c3a3874f159738cc3c68aca8523) (ReplayFast.packedGroup 6 0x10e475b838d07b218941dc86231fad1f7e7be8f5308c618948c684850fbe05c48d1479d93063edc17384bd16d910e623384bd09ba3bfc3dc87870c4a0cdc38b84388d73076c58440058c660a6408c84bd060e435476c87491c3a055c38b85630d72066c0af842b052614740024737861219947488a188873132c2dd8eb70d9612ac16d84388c471df404e8d0e887343cc1dd42f185c60b9c494423785e208dc0ce8fa50872391c8ec86228873476421c88b6846f1cdc25e888708ce0674178879d1ca20ab417884850e6e21144248236910f06741788737110e268c6ba879c910f0ab42428887111208da3cec88f13521e744f1488f890a0ab44498895046d1cde0ce8737111e388c448480586162012448ce6f1265223e25e897708ce0c1c6ec8f9a900b369c14c8e248e6f1cdc6b887851c660bc40ce8da71ae21e443a88645060e20d48dc892a8e6f0bc40ce864506261cdc8dc822a8e6f223c15686450e6e044479d864505f60ab4447873702220a2c18983110b9e0c2c210892305c634844ce880519223c1c88c47378c8a1cdc17191b91245223e4478891055a121411bc2370c8a132c7b885c11aee16c4733856b0d0d37b66d38ded1cad39461848c309c8f1aac8ea84bd139110e67d284391bb30b7c49d44398d3e3e942628e070d5624ec08c843905fa466c3668be703e618dc58d8e468873046421c8c8e8c4722dc6ba88a480e304cc0388150846f1a7c33382370c4526764ae89230cca0c244ce8fe89a93132c72847119d8638aa178c71112f61c440ce898305e224e44b58eae85e306746ec82f10e2222d44c182ad097a0c4c18489c90622063c21085cf1b4e1f9c38587310f6a085c4b1915b12ae0fac6a485ff19221674772c4c31e3539be08c8e6e9da33b44141486987e61972388c711033a28a44be471190d2067438882e71fe224ea388c19d1bb222dc189831105ce0c1c72b8749068e1c444954eaf82321cda737c2df0e6d397e76186d693930c243978abd063627243a384911cdd323e3978c8f1579389e7888602910b04644424e23a0c235c270ec7470e921cec2b191ea8e6f0c2c39b90e30635381677c84149bb333dc1784d7582322e6e16f8b9a90d31a3c173873685e3067417882e7130625d46b887851c66369c4344b9b8532389a178c4bd10d22db418482f112ea1a3c7114b6d9d5e25da434c97112fa21a44bd46db8b9e0c2c34786da90d30c24821485186163e6a39bc5cf16d90bc62338f9a833b067417844398e2e21a20cec19d0e6e35d4459843907b22e6c16f811908fe47547ed892712c2028c428815e85e31084178819d17360b7c08c8e7712fe3c4c4344d7599ee1cde5cd82df0e6d2e6e178819d126d1e766b887910ea21e72442c6331e2521861838c2c90a31c6c38580c108690c061808fec8f77184411542f185e21eec0ce89e908fe3cfc0b68699098a0bec36788510c2225e2428c3130be2374a3ddc19d0f761f1e173897e8f771eec72b87490e2e386c18382f9033a25fc25e84210552063c42884911d86430c088809d0506425c3e34851831e0aa417c86b70d6a167431287d1051604440af809d0f8f08041618d248f770bc423f8e4505e206744bc872f19ee249c4bf88b31cae0d1c3a4472f85c60b9c55e42f18e6e0b9c3dd819d062612f43e3846709be1e44386897f0552086c0b888b3043a25e41f682f10e5e1eaa3e3c19d12e51cde0ce87368f77067439b82e3124d1cde25e8eaf12e51cbe31291b88e230be469243478e2e386c1a346df87e63c122c9c6df0dc506768a6819c86c3004c098836084ef3874852419d833a09dc33485930d4a1b8c2e591e3060a1c44242893505be43543a387651fb635ec4af839112a5164e3348485055a1a243ca8f270e222124422863b0c4a19a425e86a522ae380c2e584471c86257c2c485930182130c6bd87e112a60f64397471199ee22c213bc27703391906430864084ef19a413b86a50dc6172c8f18305090a1c4415987950d12154487c87370d563c7c262863707b218043dd8751106a0c6c55e82df233620844128d748e6f19a435286e30cd210843ca86890cb643e439b47118cd21a94371848509e613d43884641898a1904364476789fe3bf239bc5050e233f6c2f44277890a282c1568f270f2a18ec33486890aa209943528e0304ee1c42397c46923da1d9c3b785630e1a109406e83371e9509de334915723c60c141898277109e214428884471bb2258c06083e50f8e2e6c200895684ef172c13b47118cd2099424282ad0d121544505866922ae172c8f18305116a09de173831b0e9a1ed4300827387b21f82132c669090a0ab4344879502da474c8c783ff093612743718e0300fa052413b82731b220b5a0cec19d04ca22140ce82650e21178e72c8f6a85930acc76d4265833a119c1328485062612f426f878b0f6a05c42f1872f07da1cdc7858f6d0b9618042a882c88e5f119c25e84df0f221d4439b8f0b060a3a7c45245e388ce12f426f87850f221d445058eab07da0ab43c587b50e1a1cbc2428e5f05c60b9c4948307031e178c70286250f560bc6088815d05e20522702c6690dd2282c428884f0d4a0ab42428f610d0e1f442a886bb058638142ce91428bc7214442786690b96180410b855112c61a1c2f085e31c85397e23384bd1cbd3aae77288b4833b))) (q (q (ReplayFast.packedGroup 6 0x1442082c04b046e067408242339b7e123a082c4c123a2041449a884510920a641198f8f0fad08ce26091d1126a0b7c42488450cd2478c35282651e82463c18286e30c7222c42e5844712be030418a87470eca35ec8f68952820b041426091d1046630541628e070c8639c47c7813f030205ec67d8820858b13048e8898312d637b2119c1050982474423e86ab058a18943ef893b053208cc8c784e0846712fc17384c1063e1a343a387490e96124424687650e2e386c789876102ca1acc088809d0b3a27e423a833704662562162c4bf05ce1aac26084d31b922c74088833719ee1384388893b06820a64323831f0e8e1d243a587650e2e386c3b0865f02be3b0c0b1809d0d6e1674119c1c10dbe25920e0c3eb06a60f141e180d50be60dba082c2650c7219a426091d10d4a1b8c2e591e3060a0fec4b5918f1e82366420d8105109e22d449c844712c6435406087470eca35ec8f68956820b099431284c123a21a948f1830507f625ac8c784bf06321c5c70d8f130d661ad42d1859f09221a440b2811113f23794260841908fa134c7ed839509620444260841909a60b1c15c82c5019a2e2c67f8cdb010e04140e0872d0e6a08cc14c91830352344218cc749063509968df8794846f012c11b819d23b222b44b4826512de1aac7d2893105be398424391d5139109968ec88ad106e20e478f83d908fa19a47858f6d0d32282c320830512620b7c86a8ef30e9a18dc385844712b6030421a91d5124108de025819d12d225b417382371bda25ba11bc96905ce099449891e305320c1418c847d19ee3f6c11b88ac84cb1b544b482e7107211f413282ad115a1a84182831b1fb608de74d895a8097012c11b879d110d08de025819d046e357c2ba869b0d3e39c4088864309922e6c3c982db05c61b442e389188f2739c408887108d370fec321893b12fa0a6434d87ad12551a6e86b874f0f1a30f48a089588aeb0fec738811112662e6c4bb43fb8c86223a11bc43701a210dc4b3404b846e0674444804b0d3603448a684e112d612e48a683fb1272260c1848b9b1d3e04443a784750f1a1e4c4ab43fb8972453424287d5226a0c1c74f874f0f1a1e4c8b5895912ca15d41a083fa8fab24ec18487d51fe618942368433125d1a6e8a6869a8097067411b88891abe224402587d7097225ac2708c2d1d7a0c2414c893a89c322dc45a91351149012e44884b912d6138443082991d7a25ec25c86a510c20a6475e8845109219a426b8419060e3a7c618874f08da1e344a984c722d6370c0258f4f12bd2186430893489c31a9433484d7112212e445884e10f221d4475544e1898e1fb43f7841909c230f41f088a91156370c0258f4e91230c4c0b8893305320acc6224237844e08da36dc647125d1a6e4998975226a25da164c5df234908de4438889059208dc4b587d70d360a6418f87470e9e38cc3c68c3d0db6217c323885523111f5e49a897d226a25ea36dcded13051a6e6f6893a8c8f44d44ac4237846e211425c8307186211b48c48952846f25ac25c8237109e0c1c7cd846d2312255a1c3c12517d908de4b584b900fa0acc44786250c72191c11b87d723c60c1418d8f9b0e921d3c2368f130f1a20cc417811109c2111c7b49084846f0acc03e86db0cd2135c25c8477062615ec6e1869b060a22441c3838507b208dc270489180fa06f410d8fc51cba3fe234dc6a50b6e1a6a3ebc96b23ca1f5a34dc1bd04360c0c34d8dbb1d311f5e25c87d6911f0acc23b8eda8faf0c6c7cd874f08da1e3489c894c8db725ac25c8821060e3e6c2369189125d0b2644482c9129e25c44ba86db12ed0b264448887129e25d472b8749108220f435284d708ee106403e82c90c4a3c4c0888f0117da3d742638dbf02621f5a444c781110f06746af483585ce3c4a3f5c2f91a211f7e25f8a608e230c24388831a8f3b190c7b9448f88321f1426383899b1e3c820b1c419091e0e240b184b08e231d1c3a48e330e2e1c4232fc49d02aa3b4a2d5c049070116361028cda8857066c378430187a2032211bce391d3d085e2c685c8833b1e7435582170b5606741808237126e0464185865f1cde10aa3cec217033a08dc6ba8a29135510ae8ce8978842f08dc18085ab106a1f7c3ce819d097a2134425897f233a25e42e78da70fc61f9c3f585630e161cc43da875122b20a5c0c7821712c21a7c26282f909a6108488a85c707160fcc215864f2036044477280b71ae64422428c11102bd1f7e17387de906b16ac0ce8301097a2724180872f0fbf453c0ce479d8616067232fcabd191e3b8441a442b898a0e2c88785c707e618941d98337085516ae11b88b319ee0c060ce8301046e35d449b456f893a39a2180c19d0ade16ac3ce865f0d3e0c023cec2e3046e249a32fcd710f0a38cc173823705e2369c10e89e68c473b4414245ab846e15bc17389e50d3e0b8c18089888adf15bc0ce8467097a21422b7c23712e510e624189d8833b08dc0ce8980846f08dc7db8439033a08dc2b7831305663df47a98625044e05c45f081111c2624cc1848299187515be11b8fb7046e10e477482ad062615bc17385aa8adf0c2c77482ad062615bc2d5c9751ae21e1c2b187de8adf0ab42b784670faa39ec312865e8adf3ba45148974887308dc0ce82b31f6e25dc3ce8ee90d3e215442c893b0ade046416f85ab0996) (ReplayFast.packedGroup 6 0x1600282df009624ca002c00500960c4c069817100d60bec1548179187101ae082804b053a0c7c3a5877f0e92158c3a3873b000a1a7c18980d302e225dc4998663060e028426b8ebf12ce11e4035892305222c9a035c841107a072417e826d187206d44b881b703522b0473c8c4b17fa00a4035905f0b3d00160258267020a012c18980d302e20a748588105053a012c4ba883b107e24cc25f8005060e46ac315819b12ce1d246cf855b009625d41b689508523131c80f42758552344a0cdc74b0efe1d2470d87470e7618ac82490cb0d6619dc349869108e23b04289853d0e1d04be34791268143066c050410f853a10a2050c12f052901d631686f08097041414e804b06360c62025ccf706323e842ec895302f222c41488935021e0c7417d80a10096110425e884510921a7c08284c50d56100413a846b221e171c3128fab0f86158c212833707660ef41c780b700e917667d088b102f202840258fa1088212f40828319052224d418e86ab0bb209d655e872f014609d22ecc36305f61a7c330910f0b8e193c7728f8512bd10461ee855b0bb10c6618e84c5231e0c1c208831d06260c6486d822a8633104418e8319020a11ac34f84c505220c4c49d89e91832185c31287bb0d91104618384108c2f198c14e867888230c6418e82fd020a11ac34f8663053a19e4312910e868f11ac3148e04863b0d1c18e8319020a11ac14888b51272104414e897b2352198c0b6874b0efe19ec73c855112ae01f41548fe2863b0c641a382911272034c082846b08fe198c14e8307063a1d2c3bf867b0aa239144bd8e7912ae0aa476280cd16e2258a2edc3e513a1101e5cc8b971e6241f42f44347868e0c621e2c9c707650d1e082846b0c52198c14e83468633012c05083c48523041414f80a100960c6414886631d510c6618c84c508fe176c8c78f3f080e22c218cc5db05be0284082804b063212f475f8e9d0eee12443ec9049116a10444bd4319863222b22edc105053e0b7c050804b0bb60a4418f90a31d7d176e082829f05be028402583c508d612f408c862f1d7e3a7439c877d0eee0554248822d0ea21c7c3ec9049191e176c34f82fd05a60c1474f45db88fe39144bd45d98b9a18043d787651c662ad213ac2750209028605084731c8a33dc6fd414d829a39da1aec3cf06b9175e32487a48b7b144c82d43ef80560fba03cc2a500f1167e0148f0c8b371a9c82e40e381c6309a2bac27120f113860158c86870f11e41c344958f1e0412025c671009512362ed85d70bbe0324288444581e23a52215c4090929106e22e8d72829b19c40a640a181421f3a1fdc61f1bb90c2623a827f08650b9e38b901684eb19841858ecf1dd5028613a80a112f6028418484c119f21894093810505ce0674238847512a50c2608280a1061211c44a989350c56041417391ab0e920db680288348613041405089350c560b9c0ced0990f9a1d448d540a182da130408280a106da22d40ce8cf90c4a198c4c1829d06121db433c896308e236844ab436d81423794260836d19f218941ec8401020a0a741fd436d820a0b9c6f283d91af60a741b686da87f70b9c25f836d0d1a1a3c4ac436d820a13042398dd6814302840ce8127098233e4082836d08ea255a1b6c29d0cc618942388347860e19e20cec1051272198c14e89c50e961dfc73c895708ea0d042198401027a42f41c040a1833a028409384c119f218940828475053a0b9c082831f0e921d2c1a3877f0cee156c48e82a90fd5028635281050ce22cec260847309a610641c380a108ea0d042198401024204f41bf909106b23b5438040a1833a0414338817906da04446e491670c4a185c0504179853a0412050c2e7097e0414338831f06da1a343a387490e961244349873b0e2e386c3bf81650d66111433b809f014216842a9855b0cc605e46cd8831060e044c215829486db0b9c0828671063e1d243a588350efe18ac80e8e79125d0676082816d08e635ec7ed829d020a22ac454819d157d0c6e8228104833b130423983dd06d9041618d819d009604141e2c47f1c8a11021c8c0c112c10c6e18d8391020a034c23983131c8a374a1e1c2cb09610c6e18d810508e6012c72289788637012c3e3804b0722041423984c11cae1d1c3a687650e161ed47ed8961018217441e3840106350e46082804b19ee22ca18dc96112aa0f0c1ee83c886331044220431588e6335a162c4bf0e2e386c428917884cb17541c841898bb207142cd410583120b144438265020a012c18483fb078a2e6c74f81110e9e1e3423a8f3912a9062618c82c5062605c44438479062a135c3528189099216f480f8b1100960fec051892683130b141328315020a12e418d804b07f625fc1838e571f361d3c236878d12aa45ac0c4896087f7012c45942f1871e11d41a08403024201d2162c105110e09940258937060e012c42584b91d3e1d3c3c682c509bd0996443810504ca087418a4265824e10dc17884750972012c18382651f350f0e4b0835312a90c660258980862b012c4bc819d0096110418c8105078a0f0c16f84b900960a6475e830706290f1602589368637012c18d43c38096212a18dc2df05ce26aa18cc04b020a25e40ce804b088210dc3e384b90096212c1838f29062b3e6c45982c5a31209962368954820b25cc025c04b1f6e041211bcd8f02a6)) (q (ReplayFast.packedGroup 6 0x2d1c28f81c91a82069c69d85f30f062e2c2d983a31a6a444430a84868b672b8c2d98d2c8c8334fc1fd8d3b0c821924327c1ab15c519263208d410b7a1ea43ac87a115222a546ef8d2d034232fc8b68d352386083c1ca839f0b2519066a085bd0f521c9464f859f15c6190466d81a52381191e0168dc68c8316f43d48725193e167c5718641197e46d41088b471716078c0714641993e167c0d28ae28c7b078c7d9462f81e618b601b8d9487f735041fd81a7197d0fee108820f17160fec69246179b7a34b22efc2111715176669282c3051a33fa2e1c025010e45bc33e80a48b6746046ef90fd09cd164e1638d2489ef03b462944e78be64132268ce651ffa46d2266c1df1e5912962de8d4089430d9419d449586ca145c6d7440f8a26423a044c089010e103c66d448787822412235c10118a510fe1028b8a8853083c6924425841a2e2a20dc1ab035a0c7a208c0cd06322e2a207cfe517150ffe1e58d9087f7383462943d58bbe164a1b8ccbf06db08446a04347818223ca18fd1811a750c76262906e85eb173c17a431b8b9e17444ea4319914e030449f431791c2238c2ad88d885eb244c2e88906858b07345a341c189ee14142e4419b9ff60ef41d984a52049059e25e8e970efa1ddc38f87d902ce124484a416d806631320b2cc4d0d722ff20b1c1c904550416866821680d701ac11181648143276c629406b80d605940b180a1020a07240cd91510916046445780a305ee05b20b1c0a1115e0284499810505ea02840b2806b014607244b9866102c60a6c24582f70d3e11e41578a7905222ce20cdc0a1126501ae050897500d6059405082f5020a24cc0cd848b03823ee43e9843f0589066e332819b0fa60b167198f328337072426382c50562066c31291251bce33ec090920280d702844ba80a11266028417a806b12e50b1623c82659cba376a0b7c3f70716433c751416d968e0c5c5f3416582f2028617a810501423f246fa816f08fe130c71b8efb2152139c1ec8265058a05940b642c584ca11fc722893484cb05bc77d8e37091612f408c82c5063205344bf89570cc2099218cc1191f721ac42348954858b05bc23f8efb1c8a38dc4bd8119097a3ee41a38469139905b64d58997082226620b2c68f224e1f6c3da89e121f617344b0855b129905560858f7481430bd40828005014205540b28f1f23b20f64453892d1282028c25e811902be1c6438d87770e161ed47db894501c210041f9893d127e11a42e6842706d245120b2c155000a24b44a489410d1e3ee40e0843f08d21f4c49e8e330dae172c7db89450b9a43dc49f4155800a0554414829482ab0724002830312921a3c714800502da229c00289490982106426981c91f6e1f144a285a313a6055410b8d3e8143041417a816501421efc002816d125a251c4538ead128105960508005125a251c4a483d5128102863e7847f039200140b68947114e028c05080051dc635ec7ed8945127a104449f40a1800a251c49684c10606252425f868f014218ac35a83050fba1c740af8165022205541628ddd1b921874169431780163dd217ac9770df20b8e002894a85bf0e1c11942c588f20fec7294295960a3e3a13ac66302c509b620d815084cf173c2ea89b4825738cc2664105820a04ac1338c811245099e0828005094104ae355800509a62af4262812b08fa381c7e4892d105a20a47c7894102321a7c17e919b0d9a2a445f385c30b6604fc09a8e671dba37da095cfc90d562af4002892d1f9200144a589470cc246744a285cf0256250408c8ebf0ee61df4719871f1cbd04ae0028fc9233a251417e894b128e11fc262827509ce0f64095893f0dc20ffc49e826d114d04ae4a589450b9e11fc1df85eb151204ac49e90a704ce229a095c66109a2156c2078353025509d60028fc91296251c0b68275127a252c4a285cf114e099c49f8311061a0a6c68581b71d8909d64a2816d114e251c136c3eb061a3b1a133c3bf018203342f58b8684cb156c1b84105820a248c0828220846300146fa891a8443001437c891a838318cc0cdc4bf1bd104160cd810505ea24cc4ba8977097e0c347b287e30fce386c3b587b51bd21894315863312e6122c15889db044225c40e0821f115d07062198951070e173c2428841107a0fac132860112ba154426a86870cd6199c7ac80730465066e0828179800a250a0b1c29b1d5104160bc810509a600144a4894b125a251c332847f097e0c343478f150fc61f943f387171c3622143b0876b0d6e37a44a0859d0c4a1304162899f0cbe3de404e833702c6251467b84330dbe229c49e81c1127d0416082817985ea05bc6294105800a25244a5806b1259028625f862b1c4101ae25f862b061a3882025c663053a19ea002c005092a1e443a891a90209001600286d50626041414e8311061609d4002804b0616041414e893305be20144b8806b12460c5c3a38e331c5612442438ccb014101ae4998805043a25c2002c06b05c600140258231115d01ae0358005009622bc082829d02f20aa417d8d1082f30c1c082829d0cc60c5c3a5877f009604144998ea912ce210441e822712e239e431e895080d700140258105107a22bc4ba83070cc60a7418b874b0efe3f1c4b3817912e239e4035417980960014050c227115d01ae8c48950800b0014025831301a605c415491f10209) (ReplayFast.packedGroup 6 0x2e2c69a84450949041e0458d3b1a7e041c07980371b2a00c48e14107997e041c0f8804117620e22083cd3b197e327c083811319b60fec0f18d4104222e2c073822a82272b8c0e785850abd041e289821d0062197c6a0408b881e15ec2bb8671197e05d404280051a7e06b40dc81b70116327c5718d11168e076c8da802d00a2246c39087270e52086c3a086fd08522e2c249800510ee181c35089b1013e44ec37687910542055c089822f025a041a207ccbf02ea02140028d3f151e2a4c0d681b9193e2b8c028808b168e076c8da891b0e52087410d86fd081e10a45c58493892603be69a80ef18a5124e06d877107ce2302214d1b50e521c140ed80290d6d103e8da872103b600a400288770c0e26fc35084b908de036c04f84dd018e1bb43c285830b02055c249408b997e022c2f8838901ce103c66d81e30455103e65f842907131bbc5c5408b813a32fc0dc8ae300a2021400286f11716039c04586070d4212e425091cd117a0f8c87b89b48117022c07381b915c606b404280051a7e0874309891b1f2e3cf41c48043081d1bc665f86ef89420db2067c341019d1b8604781e91f811b7e0f88fac8db7334c8208b408d730c942ef88b08d6f021c82b46b58d323fb22efcb0901aa2da2207c169081e177c1b384e11cd61452350c89f000a230a34dc1c901711a3624e8aac8cf7014406b46798c821b3a2e1c5990bd6378c79685c28c9f11dc2408db48c8f126c377464189363d32317c49d1f05181e4de8005121d16462c885e68bbf2f245de81cf17c5170e2a383d08afb14dc024821d032d017e1c5805e8abb36cc7c4440f881e34aa29ec53d1a520dac56d453d86ca0d9c56f443f887e34da29dc51f190609045de451f847e095c5e7416982d234c224ac53d0a3215747fe8f44887f32640e78cd4883710642be440f992a073c668416999a6073c64b40e38b2a3d42056d00f1b6902a631c8de6800702a400180ac81af009403440c78a3e36b452a40a581a6031a042c40f010a06b469d81ab15c6035c5a38089004a068465f805101c60e8469a80db06d6029433e806881c705a4207808503e606ac30485310b1217240d68d3b034232fc06b8b4701122a5454884cb0b26336c69691810a2e36bc10180d3014208aa06bc1ab15c60ebc0d68d2d1a76068420d802b1bbe485465f4085993e103c29d8ae30b8634d40428cdb01ae2d1c01681cd0c8e1c0c3928ad10a3206e469d40d7834a32fc21f81f901c50216207816915222a540f28fe503da36e42c98b8b168e021426583ab01ae05dc69684951a75170e207816915222a541d083a9074a34b45a3859319b607343238fdd02e5164e2c4860903ca41ec34f86a51922172229dc0630a7632fc2c98cdb0b4b08142148b8a8b27103c0b48a91152a05fc0f28fe503da36e42cc8b8b168e007404b85c30a4e150458a81768a77018c0b4840f0a9239041c5853b00be067a29dc40f02d20ea43038b471716069c2e1440f8b4a193c0b48d3f0a7634ec0188b470a2600942ef8cbf081e34d42fc80db1d99103e29d8d3b0bbe32fc0b48d3f00622d1c5488a950c5e2e2c04380d5081e34b41ca839f040a08342c98cda8c5f11140b445df8342169664f81691a7e14ec69d8031168e00b40ed91b50e521c1405580ad010e2e2c2228d3501b62b8c62981a51c1a32fc0a38d25051e3442018c031193e07c402081a1197e0fec66d820517622e2a0c3c05122da0dac3cf87a30eae1bf46ef8515051a34b45f38cff04de3972018c3fb19b616140e7855f15c6069465f853d07f6336c0e785850a2608145c580531ffe0f2c69a85f90b4a1ea439287a1181e061c2ae803117ce0a6c0a18d108abf144c2cf87290e561d7437a8ddf0b4a34b42fc83a31a6914ee29d81ad193d14ee0b481a7197e12845a385410c1634fc0ed802d236a1ca43828647015a02ac66d80871b222e2c1e5900f1a6a0ef406d888115c512861fd8cdb087e0fec66d842998a638341018d2487f7165431e41699a8210a40b48cbf06e308445c58fe5238505a60d084291a82327c0b483fb1a7614ec65f837117163f9466d81cd168e0ea41d784a11a6a34b43ae85f706ca1e8c73243718a760dc2250c51907520ebc69a8d2d006a128229dcd4107f634ec29d8c9f0a3205a421485df19b607345a383a9075e34d469685f7006a0d942af833a8bbf0fec2148fe5171607b45a381a50b8734ec57180d50b860dac8c083a11a6905a664f842907f634ec28c816919b6177c5a386178c8e3f747a245df87520ebc30b8d3482d3327c1fd85df0852327c69d851903da36e45a38085005a05a405545df885207240fc81e5168e336c32387030e4a470c0d38d3b090f14647a244299a7e1904214848719b6073c0d58c9e890f06ac69f8c9f03b618bc5a344298c8207246a084870852336c0d091c088532b8c69f81a1197e06b469d85130be616cc2ef8b470cf216642144679804a131c1cf8db51a6a0d8c06d8fea8853068465f8a91152a0b1c214448795c6327c2438679197d197e2d985df8cbe177a33ccd4100a234fc32081cf19b6076c5a381c90c93177c1c4ca951522197c073808f0712192232fc0431761192669a8d3f1a5a13841b3875f1e7a1bfc28a8be687133754283850509fa13d4073817f011e0e9c1c480b9000e40e2243cd3f0c82327c0e78cdb03b6))))) (q (q (q (ReplayFast.packedGroup 6 0x43d40898005105242ac3c38e1b0d66462443f43c182f20bcc00283c082f3022417981788783251409582b9897e0ae2173c4bf21560b9c3c34371865231b21b6cd8721550d4e0198c688573273c3c387171c363a1a08dc1b50d11009e013811a852b2ed49048c6c8113130c37c918f02560d4c002847f1fb61be449f80890d4a0a547b585cb23c60ae4261918f06a6001437c847f1fb60c646bd8e4509ca0f64269811323da1dbc38684351236475417c82b31e4e1e54277915d1b190a5637c836d06a600144a3408986a600141b684c308fe13941ec8fdb1c8a1be48c78d7b09b20b6c0958113128e20a449f89451296173404491d50d3e0bec14a891b125a07e405184bd023211a44ee815f0e321c6c3bb87b5082a109c31283690bfa3ad2044c00512960b6c4a4806b01123b2a1a9c36d08fe3f6c26184e507b21be48c78d7b05b604ac47188d711b60dc4334811306a6235c8f19157060a172c06083c9216a1dba1b8c8db0e6e239a1b6c36d000a11fc72284c30df225146bd81131fb624fc8c785db114d0db623f8fdb1c8a130c37c918f1af604ac08988e10bb6236a184c915000a2702133c949041b001447242099fde062a0fcc0a7128104ae45380051131044e49e800511b10226347808902561eba082c1110d6103be27a900081b3099c5ed40d788320412053c00511b9024e18488d8811317341f289ee810b1ecc30140318062034c02f8bd88063017c571803101b23f9466d8085034e068469d8c9f0052044c11581c903f2167c5a3872901123aea042c03101b23f9465f91c301de34d4571805101b2017c01880851a760dac27b822b039207e45a38089004a029c33e80d6810b00c42c48fe519b602140028a910a4e06b42a08bd3193e17a41e681130fe6230c3f888c104563a2472c83e703921b9460980931a59044e04280050436039c162891a81df00c406c8fe519b6017c042800501e2230425c80ef040e3502077c0f111860f6405d859d0b960f2c11588bf0b8e1ec446240d980be2b8c04280051716036465f81a71a7603bc6a081131a6a17dc1b583c1136235fc4da411381b232fc0d38d3b0342327c5718029094103be06c8cbf034e34ec0d08c9f0a322b8c01481a31a222e2c02780310226336c0778d3506d601a437d87232326220c12b823f1a862f9c31a8cfe822707943a940ef86e22b8a06ccb8b01b234ec1b68b8b15c62a545488031040a336c2c98d85075634b206ccb8b06da2e2c06c81b7152a2a4401885890a82081466d81e50b2605dc2688bd3092a17a206cc031152a2a44108853d1a81017e11280ef0062017c7f28cdb091235041048c5280bf2b8c0188b8b00be036406a820c80bf2e2c57180ef0342327c01481a71a760864111805f1a82082c66d859920da128469a83d30bee044a250cae31716013c01883a11a5a4604250405f971603bc0d38d3b0342327c28c821915c600c42c485490bd21d4c66d837100be067a1b8c02900620ea45a381cd1e8a1ca438286b6841b2d1c1d48d3481df00c465f80ef0c120dc46a040ef841a00c47f280ef19b5083665f8b8b0432157c2b0820d040a349466d830f0b8515861b68b8a8abf2e2c65f836d197e2e2c54a8a91006214f61d285930b191346293854122023902235c53d08d513360028900894b2de40e68b74888b11145524425884a2022250ce811bbd125624c86c307a2113476d4493a0a6390a235cd2f15ba0da4693444595aa07345674425800a21c2180c333066a0c02208c58f0d3e41ea207c6370ac1041e2968cfc8117480458440318116068464f8d3f0062041c1fd8b47011606942088ae2820f022c0d38d3b006234fc6a0857f0be6041c207821904461112083c08b034e34ec69f8d410be615fc018846b084a35042f98085000a078c083859901ce03ec5c58d3507a60f044da446b810a0014113821d020e10a448d4445820e10a60ed8b46884b396c5a34031806206840454031993e109469f808b034e069469d8ae30be635040188b47082310a420844258116068469f8cdb0b0a022c64f81cf081d10462448b8a881f06940638ae2841308244ed43898c364162117c5df1581080e89f8f008227232c2ea88d081d7001c61940a18392071a045c08b197e34fc0758d3b01de336c08985f30bf2350469a84451716083405041878996457a089c2190446041c5a382250226327c0d58187099a350410780a0830f2b8c5c5820d0d723492089c1db236a13444c388b90e560d8c1f486f51a6a314c2de841313b635041e58424820f144c2a68d951a82010c01b85b281df32fc10180a081d7022c10c8cbf1a7e06b40dc81b7193e2b8c68885a519b603ac5a3842917163cb46a0820f0bb103ae028854d0c923502045cd3f011634ec65f8085000a041c5a380ef035606d464f8d1103b6246c10e8201022617cc2fc8d411a6a03ac5c5820d0bb1044e8da872b0dea076c28984950c0e19cc72d85a90b023802077c107168e32fc0458d3b1a7e2b8c08980ef0be617e46a08d35030e336c10284451715061e69d8d3f0bf234d42f881df08d608aa077c1a91a222b8c042800501de336c0ef891b0146061c69a822f044e0fd4208422f88d61a82077c085000a075448d8205043a086c5c586a101b603ba089c107168e022c69d8cbf1a7e327c0ed91b50e561bd43a2842922da) (q (ReplayFast.packedGroup 6 0x39242ad816a854333344c0414d87da12e426f878b0f6a1e14719858c825f0fb42c6407980f23ed402a407980aa122c03c81191f761eaa03cc07100aa46f425c9195054224d202ac48b00aa08ec08c8079029a1eaa03cc0790916015408c87ab0c4a3de203cc48b0972015408c80711f9a1eac85f8e0b00f1015609789390916119c25c84df0f121dfc097859f12760c3c7058657126e053480e8e09180e3f1c6a5844f08c619bc0888297051e053c02a8cc285e7045437942a1999a24ea097c225025e01c4245846712f60f144b182a112ae086449490dd05e50a862458467097201c426f878b0f6a04bc1508e0b12fe0c3c2ad8ef10b961ba422f83b70972137c3c587b50f221c341f691cb05e60e2c72443c580e2157c1dbc21912510bfe2ff86010a2613c41e28755084e411c0b042a180e204bc11284b900f104be112812e843f1a8c495412f8916119c25c8071025e382c26f87910e1a1e243bf82a5043e25e46038629082e198c08883370cea1544890821912a624941f490e92395087e2458071025e382c152821f04320ae423384b909be1e243bf8927180e18a420b866302220cdc30d421f80e20ae424584670972382c26f87890efe086449385e9123904be038848b08ce04bc15c86a3043224aa0b5c959199a254a097c6a312f901e64bd8ccd130501c62458071044601e44528565116501e6111848b00e222947e688b505ee1a7c717848b00e2088c45281191c1622dc3f687ef08ce12e44588fb9116a0bdc24282b10cca01e43d586250d9615bc3429165020e399a03cc467060a39f47df87e280e308942458071044601e415288b7061e1a948de8e170ac622c445984b90cc622d4314917311523a5c8868111066e362c2db8083237644840d683cc80f3088c458848b08ce12e48d84071891601c403c84671c1622dc3518fb5116901e61148071891601c403c9195116901e670580a7116d01c61538e0b0916119c25c8485025e01e40b5807110b20bfc4c1416b854e01e4242884905fe25ea03cc84f0c8a175a038c665054e05ac24280711cfe01e42e7830d1c6a0f641f083e70c0e008410f807f21ca3d6482a8962843f0a9c17f8956825f0a9c0b5848500e239fc03c820d1c1619c411d846709721364002812f12fa215c42a885310b2008410f87871c36086c49582ef0b46449c68886b30d221a4c31883b712b2386415085550f2d0ede03f8030843f136c26e895907c243944b2412f82d601c43478665025e0c3436c87e30fd2158c70d878d043e01e44248845004212e449282ef225e1674746838f0a860eda097c6650d1e05ac038807908ce12e42e7830d1b4e38d43fa87e307b20f8470d8607025e086c40c891d223e247a30dc6750aa2448230cc3ed2399181e28085070bce0f3a2fec30d1e5517a63318b648bbf0f8c06091a08bb31cf415043c5822a437a178c403098e0d0421982f10c720f122ebc18102f60a122e6ccc9186d170e6228c37051a305a2dec00700261eda2d9d0d1176916a60c084fb02f6143432982848b4f10646c945a59e8624a221ac78f0f161ed43c8870d0f0a38cc1f684350b19158623b85608b3f029c245458d9cda173c2ab85530b4e3cda2c1c2ab051516065ab8b3d0ce62d722bfcbbb1a21057e05182ef02bd15862b380a9091d157e06083e30972028c8e6436d896e0db206cc5f101b10bc619a82f08abb022469d428788aa0a1a2a4c20d1b99147e128851e89cf144c27341898d52062229ec20d1f9d1466106902683f3122c0fc44f7886e2eba054c66701510a261068288851708341454285841a0a12141c20d05050c0e106830289df083453444bf841a387a25ec0891c9512ce10690528427083410944a1893a43fa24ac20d0ed11226106861885e30e1c1784469841a188a1b0c41f06c1054e3548152850f11247f3409381260a1a223c20d212d0f360498db680cf0144033432b89de3e8a17ccc5306560be217dc57b0ab90be60188d1113b606941478cbe85e712e405183ed17ed083617d8092818b0e2c1fb90b7018a3a32049c093041a0f34049c09305e60be21e4c80b000a21ca049c09307920bcc171c2e311cd0f2616d844705e61a3c16d8469128e0f24700446985e61e0405381f8888f0c2c86044158fa62b2c3ee43c19662076c63f42f981120a764a1800511bd09fe24e8ea084fb270c0028916845725140bcc00511c1029e23386a2812705e400283c102f2001447284b7000a0b6c1838f9b08ce11b404980a682f30bcc115914d02f108ae0448943055205e4115817d02f621ec43a84b705f2246c3ff85a305721fc403e81bd0aa215ec70c886c845720b417c822b02f219a4154903102f219a4154827f04fa458a13fc1790af60be433484850bae246c15491a502ee458c31d827f088e26b4817810101ee28d20c5c18b0e7e0a8213bc4b704ed067677a885b13dd05e676582f302f20c2420a817908d211bc00282db053a06741838e3b0c4a3e6c48684b319f111a60bc8415000a0224488441582f20f36179894882f30f340bc88e2879b0f3485587910ea205e417982db2356235a1e6c1790783022446f417985e600144a383c1044e05e21e4c625132a21fa0bcc179000a0bcc16d90ab0f0e1c5c09580a305ce057c24881111c021894747887e87830bcc25f800505b605e41e089450b46) (ReplayFast.packedGroup 6 0xca40be81810b85005e808882102fe05ec0c08323014e005c128823d1911029e0bd8181193e33fc11f83231a21015627986ea803f126c7fd401d99ee24ca00bc219022a324c68881cb199d003e3fd805501a21324198899f0c4a10dc07c84b905f246f407280a7001e007c00e801710b221242a18661053646cc7e9883307b230ba07cc05501a210dc06882f9237a3f2410c811510ce0ba403540e5949603461648a9900a9032610c81150652154a053c2c910990156053805507c63d5c0728b12814f029c08b8054814f015407c85e5079d015605382c901f2015428584f90ca60344118880110fa21bc064856510c631b4603820d02e203946a1815d16b903461648811000a21e2064c0a700aa03e4164800501a221f43148878814f0f2402ac0551016015410c81150232029c06485a3101d03260e382190a0e13e407c80a70b92032419a8333207a059a0e3c2190a0e13e407c80a70b92046402a8115001e007405c84b70592032419883bd07e2204440785551005059e10c81150a160b2427c80f90ca6141c00e8b591ad221941068d3f03a2071c67740a78232015428584f90a1e029c246906c814f122c05388148233015407c881280ab086408a80f900aa223417782c911161dec245850b09f2194c007801f044208340948867032e3afc08c87771782059c3ec81db0d65088610c811501f2015444682ef0592222c3bd850b09f2194c6a140f98ff6001441680f904423ed430383f70191045e543811681f30c0407c880b003e005c007801d00da46f44008d710f221d4416491a910210f3e064850b066613e443484f11b2d0c0606480890d32003c19983e31b2e3fb45d840f9a37a12ea072c0f901ca0c02164c61b0c320b2406485070a020fdc1e78e0b0bcd186e30c82c901920fdc30d8f1f0bc9186e41683c9059203241fb861906020ccc1988005101e03b40748c610eb60f9c401461984620b24114882c8bfb0ca461245a5809e01aa164c5a501920b2411045a585f2382c08b44bb800a20b220ac4851edd0f8e0648331066a477217cc82d046300143fd42218192045c1fa8c3e8403001446a41838402060c08a421f88de2684855419ba30a301208ac21f022a234c002891b0562234c002891b022a013c8a889291c160884182819b1256199473d846d06822472110c8d3000a246c08a804f22a224a4110891905da382c495819b1cba0c3420a8d131942445a110c8d3000a246c08a8781009d066e08a88d3000a246c705819b11a6001448d804f043f0884491419b822a1e0446980051236088c08a8b2f043e24a42638b1921da1894469819b05da24620cdc11111a63c4c3c3914907b208c426a838b03360ed42ce809d220e1aca118cf130f0e452445183e3123d087e494822111a604bc4c2416b97461ab45cf4115924e234c08a816b123209d4118892282d7045446980051236013c49389190b4a132434f82f71d4e05aa08ac9270442234c08a8929086e001430c891a822b198c469800512360884106861b0bfa088c112892308de087c85288a3124a04543c4878b07da020c3bf87b505f212ec6fc421f88de087a30dc8d3000a246c11084210c33013c49142218442234a301c6250d5a389a118c5fd0462234a2fec48b1236001447445fba33e17ec65781d318fd17ee0e581d919dd17a65be8b850ce62e222efc875000a20322e9c0af071e406a2dbd06914b1167e52c9063140d16362c681d903ae2c3a2c6caff03ba300a2b7c1d1199d15a612c8c6c8abf18a431988ec81174804814808a8aab168c87a4553980a31a40ed8b1082bf057c458454390422094010451f898e267a129cbcd0a3e094c11e8bb88183030446d451b9142013c46644f1a28e322c2fd44cf91de01544d344358ad62a32213c07720e9105e03986d2878b0a2c085828481bf0fb406f43b78cd612042b442ff861a25da152c44d08c20542149c56302220a4a0b5c46f02d63bda150c3d107a60d6c6f1416ba3321f2a0b0ce891e8d05365ac86ad16b904be176806a822f322c5364115899e118c70440798b66314a03ac3b303da0ed2038c46d04ed013e02a8fb5009e46f402a404f8916119c25c84df0f0e158c027807900e225e475f893480e3122c038804f00aa1aac03a84670972137c3c385631d7e0fb43c587b50e2e1e147198823103e24ec21a86610b9e39b405f80bd0dae3bc42a984910d2e1a5417f407580e201e425c82a0809f12e4245846700e201e402a91bd09be1e1c38b87851c661a7c10680750f561894027897912fa045424885fc822b12e40b080a3221e2492027c071091612e403a87ab0c4a01e402a91bd0d3e0834150804f0f5a12e403880790542122c23384df0f0e158c213832f00aa1aac49588170299013e3d586250972119c26f87870ac6109c25c80a30c32119c26f87910e1a0fb4070804f00561e2c3da87890efe132c36886630b3a045487a851a822b19d4828860280eb122c038807900aa46f435582a50432045408b811108ce12e426f87910e1a1e14719812f12f2210c423892512fa198c05185df061a257c79586dd0d2e1a542e585d321ee254c1f491cb17ee019487480bd00e904be25c84df0f161ed43c28e33054205ac4958817103604ba0b5c3ed0972137c3c587b50f221c34051861901c202ec0318f69199a157c4b2838b1b02))) (q (ReplayFast.packedGroup 6 0x5c16d82771c0211b449b892f05620edc1784291841a0bdc49c850111a9032610680891266032402788d48193135c1068223114a1c7417b8939011224cc16d8479098e045470586a511aa0a4449b82e7019212442ce836c8e3b083410c8605840224b2071c60501c51a5e29885c882a7054c381448f835600c223ac5310a85106e15586190d050ece1d9890307ba23fa1d9c3e707c223f2199c0d9000a0bd2115c6490835057e37483b280e3383c886404591c208ac34b8219009e011417482ef126a10dc4bd4045808a24d41158697009e25f40938070808b08ac34b804512fa01c60278219044611e445880a300e225ec17b869f02bd01c63478070808b01141158697009e0864111847911620bdc34f80a302bf2a541488b46808b08ac34b81110476005c027821912fa25ec0af8ea50c4a25e423b82b10242458c0548333047219ac67d8045091d057e34b821912fa25ec88b87dd0e3a088c0af41c9839211d205cc1c901711a4e0e48692872707241c944f1839213c22a1c1c91b8101160e480448647072419142658392150a08ac1c904c9003e00781148433086408a472f8392225a395c1c91d9100360e4800c81d7072407544118392104235ac6b5022907060e481c08e4f072489944f7839213da391c1c91e790a460e482908313062408a453d8a7a045210bc1c9042d1c7e0e48db88e373fb408a471983923f6238bc1c920491c460e491228e1f07247e04703839241ea380d0e70229002e0e4800a8dfb072472746fb8392432237ac1c91eb5125624a811481eb072407a46f383922ea2378c1c91f5d1bbe0e491f282ef07240bb454983921522375c1c917611ba60e48e5c8dbb07247d646d9a33604522ccc1c90b311b5e0e48f228da73fdc08a46cb839241c2361c1c9210d1aee3e881148d73072479646b7839236aa359c1c91f2d1ac60e48fc48d5707246ea454d83921532350c1c91b75165e0e485968b6b16d408a469d839235b20ffc1ff022907ce0f98114832f07240cb41f783ee04520f7c1ef022907ee0fd811485fb0bf408a41e983d204520f8c1f1022907d60fa8114816f02dc08a41eb83d604520f3c1e70229077e0ef811483cb079408a41e383c604520e2c1c5022907860f08114816302c408a418f831e04522d7c5af0229087610e81148b7f16fc08a45c58b8a04520c8c191022917260e485c886070724181421b843604520e1c1c30229171e2e38114816b02d408a46978df225c223acf3d097e40842638d6e817303ac05c85e7011e0b52038c4c71ca611d4312807112a51a5632486868d2703cc764439387260992348cae315b2074455542319622077463441d5846209040ea46858b2a1442007c00f19390586007816085e3003c1784561801e1582062c00f0189124e007849282df003c0b742df801e0b7a119c00f046508de0078236891f003c2474665801e37ba330c00f1d19197e00789c68c93003c733463b801e1eda31bc00f23dd18ce0078f7a8c63003c7084623801e340a30dc00f19bd186600786ba8c0f003c58a45fd801e21722f3c00f1b7d17960078fa88bc7003c34e45bd801e390a2d2c00f1bed163600787bc8ad3003c744455f801e363a2aac00f1aed144600785108043003c01043c19846446c0e783c0860b2b742fb8ade86030c14180454389f61d0a29dc44908ae0542289c5131956072c675451383b2074c63d450f85de272a285c1310d1509b600780f3016609b2283c3bb01f60eca280c219022a0bbc2d244f988c2114478142eb85d60b7447c44f19b56060a271c9ad135e26cc1ee89bc899f01f4086814e899314b489e44bb80d607dc18144b789fe2c6a246cb1b19f510ee53f8a59047e29da211cca904b235821e7cc450ad230120fec4850d0d035e6798bcb08463382035c2190382083419480d7226201ac72e81fd052a122a035c2190382083406b913100d60dc667d8335963644aa035c3710432070410680d722620ca4636839d0762083406b8219038244c4190832900d6041c6f984e3066a05647ba8a0e866b0ccc0838335042d01ae03583ce86e3083406b8219038244c419083290852163c727868306e247d403588ec879f0834044848b0abe133a1e4ccb3039a2d72035c20d01120b6c027806b1336478c4d240d78432070410684c70792035c83b83cf0b9239742c7842881af0f242638219022a07f421d8479219a035c2e4858f0b6d10ee0fe83c9057e10a61948219023204521f1cb57195a073467643cf898e2c64805843a879308341d7821903820f24805851e87930ebc26384190652086444b81c1041a041c50984e31486003c01f84c7002e08cc8128d6f0b790cd67168f9e8667112c22d868486630dac2898fea8647003c44b85c90a1216242f142c58646072c1624323993e074459042c98592327c59081dd195d0b2616484291a7d0b260ec82c88603464417ccc05039630a2164c1d716b105962c68164849f093c6214045808a12740ac82650251094e193912a847b08642fe811483ab2edc5df81d515f508c6118824b04ae32140e78cc484632b1c0e78bc7047e2f12110ca4d149e12c20e3c32719f505f60198c5e82cf458421d4119985230140e68b10822f301461b824d18d9005e00b80e581ca20a207cd1d50229039600287f881a32fcc54e40a784a614ea00bc017064e) (q (ReplayFast.packedGroup 6 0x2a5c12d824317a11d3e302893485d71d3c175875a8f2b12c43d88263143d159605180891286251c46b856503f104761b4811c8eef0c0c3b3c69f1d690cf632b842118ba0cf46028eed1af10cf66028c5d159a0cf4632471ba256028a0a9c2b70576054a383c4850e0d14f6312853c8e0f0acc21a46eb8e36171c32045af805237f480c43c9879233ca2d5c463089e1cac391814e899b138c16d83670999159e2b385108ae716242b4403b807616aa053c0a7050618122b7cab71582076456440d783a633cc676867301ad14266a381d319b9035e0e986ad01ae277a276c5690dc513960b88754894f0d7c40344978ade1602249cd1b03ba2cf21e6c3cd0cad0c2618482ef11ed05960b881648913075c5024361850a18121a8ccb119e207345ad43238afe09cc0e98cec854f07446144273a20a03966b486731ac500fe705847d1fb600fa053c0a7179901860d48776807f2f947d0808902c61ad401f86691f422f9423e86a51ed601543b38089056646dc3448435035a16bc71f8183013a09cc09580c101ba1c1c3b288d911c20fe446d403f8cd23e841538be508fa03943528f6b00aa1d9c19181630112135c00282b3236e1a2421a8361035a16bc71f8183007e04cc007403f811211f40728be51f421a947b582b3086a38fc3348689035a1d9c02a85af030602740d383191bd638342e5811b054e3d7431a803f09361d0c272806107b20d4409580dd0e0e3cbc49f432388fa1f3c276865b171e0aac7c9411b8372046a18ec08906390a9e3ca81b7174d039600b85731f4211f404480e5002e14240bf817b0036140c27d8219054e478419184930306088c39141b18356122402081a91d723acc13781b0891306bc20c8db5092e07cc0d4848914fa1b0c0d0826f1e2e298a244c1a903563ae213cc0f702c507c638881f0836307c4020817b0952129c20f845308ae12fc16b81a1011e00840d586eb00c106be3d581af041a1ba40f741af88321eac29b841d08ae12240d88881035e09e432d86530502475a0d7c7ab083222040d786b11d7109e6253871a836306c42298449235906c624481af08321eac29b841d08aa11240d886890ca506c63d583a1094e3ac20d7c7ab0a6e129c2298449035e09e40d8838522ba0e84758448983521224896826f08ae44223dec4530892101484944898f5610642298449091240ac0d087bf14f5122653e87ab0f861ba424481ab03423a143de81dd15211ef63de89f48f87129c25481df05ad1efe52f8a728f7b0a344f847bb84e2083416b409b813600823d5c1ad08a611240d583828eef06b434442918522010437086b314de28240d08205144d0a465118777014612fc181829114360aec1318033147a1b1451c47778f761eac3bb8a308f771df4370803314711eae0f68a6e84a7094c0f687aa84a7028c27784bf04a60c0a3dbca0508211ec652b8a5909611ebe2bf858103ae324c659867319591eb62a683d2848b0a2412286048f572a4453781cb14ad057e365815e8f1f13f4279878e8f53049c60447a58a5a3e646e842558516095430247a38d3e02e23beca3914460764518450f8efa0fb41f5850f11fd1df63be83e7119e0bbc44e47a1918e013c44d47998f320f5a3cfca0111691e761b48ddf0056484a3cbcc39183607445834793883e042439940c98b321d5c064478f88ee0bca3c2c21308210e46620839116dd1e0e6108c49039630023bec8c905de226a3a5c45708a6107c3a54451889a1144030477b9a1a34540ec8c8c82d305a43bd81d303b231e23bdcce5039632923b8cb5103a23392252c4a50ee11dde0e58a22858b0b146674773950a27fc0eb8a508ee32bd457981cb15ed1dbe04484c514a5144e2cc82c6887f144c21f476d898a38b479f476983a62d623adc20111d5181611286048eb3034c34d47578e3e00245ee475585f2314a3a9cabb03962ada3a8cc5318d20764602469588f63f6a30bc1cd0c2d0bce2eb8694847b08f40c142eb85d20baa0abc15705e5009e12080268d0b15240fb45af82fe1a120c4c5af0311175e2eb8016896712cc00b474d8302187c288463b802e18ea268c60909a1124e106849285eb0bd40224391872222ca24dc49b22ed09f613e874d11f51d3e00282ef05d22642097c23b025d1d36002812f13251d2e03080208e9335bc38745a98b52005a3a3ca4514de2a140e78a468e8b2b8c57786ad15d51d0e2f382d68d0b15043424153857e054a39fc21901463d0c4a3473d841a1cf4159873f0e83331c31a91c68e7f07bc39e80a30b9b1734622473d8432022410d81708e770acc0fe4739828e0db239bc56922ad1cd605186c501a11c766568bf104c63592347cc7f1796098c679424d814608348b48a57049a2a7a280c00513711246602833f18b90ede1038c70876729dc52c824d15410e961d28d8285cf31ac6148207182d04fe09f811681a3034464482e71a110db685c8c0485e332a46b0826317dd0b9e1318bd685b7138c00283b285630224158897112a60f6c4af42b181120b6c15883dd12a10b6e1f383e112990ac6044895c8523288c50d824b145509de5128a1d049628b2090c1210041032637483ba81470834302871d041a022449982db05ee088c49c88a5019224ec347829108f2235415c80a3126a09dc31284331caa24bc08883e91f1909de10680891266) (ReplayFast.packedGroup 6 0x5c051808917be1cd415e82b50f2a05841c583970732011417882db036e0e02085c0c7060601ac04c820d0dd2352408586c5077a04560808352821701ac0638303099608340d48227035a1ba434f81d50d9217042d886c31c9a045415a810a822b01ac01c80a3048204047fc82b10f563462085c0c7041a005c0b08320818f088c035c06b065209b4035c06b01322c4461480c7023230140fb8c69163e1cb439291b4818f07bc0638099041a0c0c1a986e9035a1b1436181a90d06393414a91f70f7d031e04c821905ee0d4c193811480d7054c0358129024a01ec01c80a31482290c0638f87029201bc0cd829704d60ad4232864308f21f2a063cc0500722b3404c8c29041a042c0fb82fd18d237842c280c70be20cf2085ca430132042c1a9415383ea01ac094820d0606002c34f8eb5075e147c7ba8152825308340fd87111faa1dda092c26d00d70ca410c8039041a01ac38886e90e1e0abc121814880d70864005807b0072028c106806b0e463dd4048808d08f2131c193815108ba188467d81c7025101ae10c8099014608341a98fd5064e2faa01cc03903ea06ac01c806b036a028c10681e703c203cc1818693024a056c34f80912102132c0e487b104ae287a0f0c03901e606ac01c806b036a0784181810b0d8a0a6a0f0c1ab00d606d40f080a283cf06ac01c806b036a02640518a7f199e324c0e78d1b01e6042c0f0c6852255042e10683030d82072201cc1ab007206d459e80a31642095c57e813d162101ae0da80390132083400b80a30432042c5038b3d03562c8411e8259047e2d7459b86c5057a4034264856100d5042e0d5810b0253026410c832906a5042e0da83b1075e042c051912b02aa33ea085c3a9043206d41068017014614b4362806b0b5a079c0f8843b0452072439184af069215848104039836a06ac051803905b23d5201cc1e105fa00e4125807b0c3e04f410691670cad00e612581e10356083413b803902161a2c0948421092109de5f580a2849706ac051824b02861ce2125c1ab014644ac09e83ce83c306ac04e80990852078211bc099079107c6106900d0ace44f20f3c0a3041a16347aa8567201907860d58099013a0f04342809d035602640d283c103ce18241a881e1039a0eda0f3c1ab013202741e080a3036a079c34281e12256073409e8c0483cf02740d58099078206d417b806a83c3026463f80a319e61a3c12c8143199d071e10686c509de1e9204cc09903c104fe0518aa10f62098c51040998132071c2a4813e838f026419382f7022b0894035409981460aec04c813f03ce071a04cc2c1057e08342cc80990dde14d400480a10a0a01ec32a86590d8e38b408a40998b320b0415f82b70576083400b80a303e21b1c03d8e2d013218f427a84fd0a0a3fd43e282370c9a365428380f7086209da04cc1f100f61b1c2cc82c1057e0aec106859f22aa3fd4050902101464224125809883e30c0c17b8329064e0aec05185cd041a07c406486ef098e00242904567841a005c05484770acd079e09f82af027e0aec05183290482083409f82190dd21a7412180a0827f04fc0f38303041a04fc0f382c10eae3ad2321cf871e8d04fe15d80a301a304fc068463588be1924299881c8b1b028c1068f55227a44aa22cc4590a8e1632125c0a314ea295c1258a1e8b57113c7ca45a583b232a22cdc52d097515c62fd821882b300642cc859702b212c22b2c21919360b2411284ba886b10d42d2452196fe028225dc58f0b9112861d08de4891b166c288441b8e3609521ddc6db0ee207740e98b2c864315943e541d5835a319a09fc13f19f5054e051808902e20db203dc48501460acc03d81530d0637cc0a781b32255054e190807b0566121404482df07763d7420a8eb908ba06b439e8171060603dc36386c50d7e054c0ea43bb80f60b7c19080891ecd0b7e15982de864301ec159832905bf431c290426d811205c203dc3bb04da01ec1128303043901ee1dd826d00f6106a16cc13d0b9901ee24282b3091a1a24333845b08c60eec31a826d09761c1c10680170432088c1948321082e47a46c482df00f627cc8108b7f0bce16ac050864105b1123615983bb04da12ec3838485041a005c044857b037215c44f9855f091a0864705822306520c8420b91e9054a1d0422e81c909420ef488e82d9082612646f18798891b0eec136841a87770acc051820d22c61a0c33381ad091909b61598485041a190c36386c50d7e09b487f86c70566190c24286bf04da1b14383820d002e16941c683bb13e6011c8db917118f9106e181873c881f16c4207864508351f3e7d081628f430fb41f387a08f9b0a2400b451784de43aa12dcefb1b69093e0478f248487147c8104121824211e420b4241849e090c5d982411869090e121825b1755047628b811c8f3b01443ce45658146159414c47cb814602242b2829d11c60b8c6f881f88e9306c43a44565800a1592127cc2b049e2eb2267c99f20cd0556106899f02a9075658b80a3041a133c0ea8b348f8f03dc1a9409982b635bc258809907811f1620c9112824b028c21d8a9b14b20aec5384121824a04823e1c20d02160ad481686e48537028c0448171147e289412c8a2e85330a6414d88f6843f022400288e3053a087c13347bf921600144dd426d841a408400b81f50e4603dc13647ab852e)))) (q (q (ReplayFast.packedGroup 6 0xe4601c8d2c86ff00e466843618072311a19ec03919710cce01c86d0865b00e4367432980722e0a193c0391a650c8601c8ae0863700e469c431780722d12184c0391a810c0e01c8c4e860300e452342fd807231da17cc0391929060e01c818285ef00e45e442f18072299216cc03915050b5e01c8a9485ab00e45f342d380722a42167c03914650b2601c82d2858300e469742bf807232ea15ec03916810aee01c8b08856f00e456942b580722b02158c03917090a9601c8b74853700e457b429780720b5a14ac039059d0a4601c8c1c851b00e465a428180722caa13cc03919b509de01c8cd884db00e4557426b80722da212cc0390659095e01c8b4684ab00e469a424f807234ea126c0391a21092e01c8d42849300e45c5424580723492121c03918a5035e01c80d6804f009c3898514847f074c67941e1807244120e5c0390ae1035e13980d72209026601c809918e9053e6a381dd1691022e67481d116a9017e01c84cb0bc6017c31f86cc80bf00e42f185551d6100de3398cf2803b00e400e875501f1007601c80f9193600e40a785c10b62022c265801d1cc603e4084874d030218fc21b91bd0d3e0ebc1d485bb064a03dc16a80eb017200dc7e4803900be01140e4824920721e840f385eb063632c40e58cf0821300e419282ce815f00e43aa408b803a46541218109047e03e404585df015e00e464d83a9075e03cc07b83811fbe10940e483e7105d02be01c808b047e090c08480f9211606dc0dc8c9b075e03dc27c8774811700e412181090b6208fc00e821301f2132c34f86cd0c62326c05783a9073a0ebc04580b301e603dc6e881c91fbe179c1af8245034e380c0f0804506fe0b6a122c039039240ec1c084e3000a0c5a121c23f1ba5042601c823f030603e413c8039021108fe01c80f90b7617ea0f3c38b225103f601c8c48811702cc81e845302dd007601c823f03ce022c00e80f90bf6326c2dd80fb01ce03dc1ce81c9008a3f7c07e82dd05d223d41f383e111e20ff4479423f8072022c07c85fb0b76058a0f3c039011603e4265869f1d62079c64d83a909d603dc60c41e7811603e401c860509ca326c07e80f705f1022e07c814f1cea1af401c808b239d053e01c85fb01f1042659480f8815f079c537401d803a1b9c07c808b864a0c02018c039006100760458039048a08fc07c807d003a2ca2045c039048a022c07c401d847e091434c84d7003a02cc05781490a7618ec0848dd0803b00e47e580f9047e068c0db807d048a090c34c80170996022c05780b301f6039c1d7814f0f061d2c1c0801d02de00e426684e305ba311a07ec03901fa00c2122c0391f9603e412281628493120c04183570bca0e0a122c24501f100763a7801d04020f9c1f090ef1315091607b8240848700e47e580f919ee058a120c039193503f607980fd011508fe01c8fcb1ba508f60c087cc846f00e4717406b8072326c38f80970b32132c34f87b103ae281c3db402b843206b40d081a9046e124c01581dd198201ac14686a11a0d00ae5a68b5916ae2aac592851d06d200ac9074237843214c411b84bb0996032211bc0390d22338465b879d043d08a65a681d119c1087e67681d116ad03260d8853109761e14064420d8072017a0fec03915c507ee01c8cbe83ef00e464f41f58b323e420b2c36313e5052e1b3917522dd00ce01c8d3e801b1f3c352814b001a058c01985b90b5a15a484e403382c6052c0b8803901d600148418fb106322da45b7803303b21b845b1414b82c600e40b880050d4a07dc0a5809503ea05948a681ad035606a40a482a51eb21ac437283d500720c641c88b6903ba2bc20fac6a5213a05c40fa866d0cde197a0fbc03923f6022c30481ab22ae06a47ac414b83ee1a940a586b70dc5052e01c8171000a113c23186690296028438f84f518a60594393830903520a048fc41f782c600e47e541f5807205ec0bf808a83e310c4217824e83df00e45088a8b0422296a0f3c03914ae072c54841e181ce03cc22841c9807232a469a81cb19d1071e01c85fb0a9a0b220b0c0392215055601c8c4a829f00e42b78ac10e3e1d4a02bc13300ae053a0a9c0390bf600e4063808f0e4609147d082250b32165c1658153074e05c41488a3b0961054e01c80c7011e1c8c2a68255036e185209fc0390ee607640ee89ec827300e41248360825300e43a8412590d607f208ec0390bf5046665881d91acd042e59281dd1981031e01c82c8814700e418882ce8133022467781dd166102260e8876880f70da4676406b95d6354c6b18cc101ca047201cc07b00720bf401c821900d6238c05188d704ce18ac10f406b8072086404480051286001401c82190e7e0bf41334039818e0c0c34f80a3041a132c01c80991faa0e74362806b0e6a0af409f8dd10f2a2a7a035c03901320ebc06383030d8a08347ea806b0166132c34f80a3097e055426783b31ba10266035803901321f1a01cc0c706061a7c03580990146083408583c10d8a16ec01c8129024a33ec3e18118824b083403580c7060600e4094809902160f042dd85b10b820492094c4cb0d3e005c6a4804722e205ba092c0c7060602641e086c50b6e083400b81190e6e15a41268e410a8e04e208cc0c7013201142f5833306a100e608580c7060602641e086c5046e16ec2d885c10b6e132c34f8039041a) (q (ReplayFast.packedGroup 6 0x58e0b1800511c5062e77d8112830f100408941638016251a0adcd7b0225053e1c58f910225050616e82008227002c08941238016058a08cc69f0a75042e08582d4820f041c07a410b84c6092a075c00b01d50426682824717e1041e12f825d17e903d665981f704c22f0a075c171048502e60c78582814f03dc217406b80160baa026c00b09c60b6c0028901120a0f6c4b8400b84460abc005402b8996009e05c806b05ad008e34f81ed0a69002e01382190016047410c86f900561664005802702a603d401180c7011e18f4391859720fa41fc05384190426131c1e1402b8016009c10c802b061e071c6be402b81ea1be400580270432031c04783fb0e461cac7b4820d023203ac022859921060f5c026802a81eb002c06bc69f0a69002e37c800a817303d400e400b8016009c10c80b904b2035c00e84cb00d60b4c16b851281af089405c82590046002c0138219048215942c782c30b36149c28e8285021102e6013821901ae041c05c858f044a1cbc2cd86fd0516009c10c80a10022067c09e81bc820f002c01382190482089400580d70b1e008c083900d004e08640e086fd0b9215c4297851f0a360cd43a788ed134a0ae44d541078016035c1928023004e086414a858f020e1bf436b851d021315c43a788ed134a26ac15c88ba820f163c10c80a70272184405081f12041035e01180270b8216c42658e6301ae041c3e2869f0996007410c83250592128c3814107803a05fc2d8869f0432084c3188283027a04d40a08123064a1aac16484a90bce152c25340d78996398c013801d01ae084c10c800b01eb104403582d281af009c00e82190c3e08e400c871e817303d4005c0d703da042405c86f90046009c0f6801d075e0ec410c900d001608e40e0899f1eea106a06bc219004e07b405740b9804e07b405c80af043102e637c81ed004e008c00e83af076202e43d48446817307b401382190e4603ac046813d026a0504109801d07620864129822520061bcc0de40238046086411280b9020e12ec705802701ae06e42bd820d01ea0ea4022850f039103d601382410431035e10c82250e5e0994083855f0976009c143915308b609041d887171ade1cac20a402381ae08640118225004e071c063863d011e03ac07a84fd0e46420c0cf81bd0af6104c7b48f5e8047042c11280b91c16009c10c8023023a031c04780450e560bec287410b804e0864106811d0c5a031a011c2550ce208640138a3502d2023c2a483131b2a1c8c011804319461694599818b1949035e01381ca8173009c34f8535043216c400e84cb02fe398c21a844908961042048c17f0481013e34186890cd616f2020c4f904e6078411f86730645009e0278325004e0864370804107620d4a020c04f0432009c387815b0082024419281a903561d247168a808083013c01382190e1e056c02086e1064a0894354869706a501060d880410432132c290915f0d3e084c6e84027809e1be40d5820d004e0c9410c8b1103ba074463485851851022625886bd042d013e11286f9009e08a410c82a3091e06840138089052a1e9c085824c809f013c020817b043202e43528044809f086406b81ad009d035e020817b017215543548696809f1b840a7821900160104359817b0aaa108405c82950df206ac0d4820d009e0d747af83a3089a3da41c9826f1ee9013e3528421052a086464885910dba1c1c0f3826f04e233e41d1850901ae0bfc02788e2829f1b84020817b043202e42aa86a90d4a17ac37c81ab041a0a540668219029e061c2ba8d6b086600ac245862905de238a0c3c1ab02f6075431a91b6829f104c287844e809b0bbc17a402b8f3e275c5d04027830e06ac1068229035a10dc11281930546022434f817b0432132c73180c90d620a5429d8515064a013401585b31efe0d8c61b8bb5004e1532044c22904e239d4044410b829e0a3c085424d89260932044c1ab045209bc1348f6908d6086404c82cd059606c41098089009214dc0d685990962131c1cf8db1069d02261068219011211ae114826904de14c410981ab0b0a08342c6842108d5163619281488b0b08943d3446b88d616341388cf90b0916360d581ad00551616134826f02f601241a78d8b0bcd11ae2988421036208641128216845308640d5820d035a1ba4015c1a1044a086401581bf03a21454114821f0f3a2c92044c089044a00aa01cc03908d515fe01c8678881f00e4207456580721592252c03909490c8e01c832284e700e413940a78072029a162c03905890eee01c83ba8ae300e43d7456f80721baa2b4c0390ef9159e01c87468ac300e43a2455580721e8a2a6c0390f2d152601c877a888b00e4222443f807210fa0b4c03902d1126e01c849a8a7700e43a1453580723ac2290c0390e31123e01c848e8a3b00e437a431f80720c7a28ac0390d2102e601c80b889e300e4278430580720c12283c0390bd101e601c807889f300e42bf422f807208ba277c0390d6905b601c816c89d700e48bd44e58072299a267c0390c6d133601c8c50899300e469e44bf8072460a248c0391c61118e01c8a0288bb00e4881444f8072419221dc03914d510be01c8a3a885300e452e4421807240221fec0391f790f5601c8b22879f00e463743c9807229221e0c03913ed0ede01c8cbc876700e4366439d80722cfa1cbc0391701) (ReplayFast.packedGroup 6 0xaf41b381130176069c2bd83d509a2084418b4069832e07f402180f1154e00cc10780ef007228d427083670ebe1bfc0ed81a702460f54069805100d1076e01984e10ebe1bfc1b381db01b6069c33d83ce81df03c40cb80ef024509960cb812284b7040415d420f873a076c17c419781e2031c0aac04302a903c6021819701e20556308860f007103c612b81fd02aa06b4021803904b6048c078820e84b7044c127c405024505560fe804301aa04ac0d6803902aa081e202811282ab05540954197832e00c40cb8043035a00e41038113081a048a103c197035a048c0aac043007204040aa4197808606b401c860d006607f41368391049e0c246e284e682d304041484067851e1042021c2ad004a019c0bc8197008603ec07b803104b605a4295839b085505a601984c907f605a42fc843e832f019c06380311af60c546da40ef8202154a033c067040e03bc27b801c80cf0ab410380ef004a0ebc297839904ca150c2e483a106820d2c2c5811300ce27cc0cb81ad055e10a43c982770942013213bc63307a5065e0cb8277034206a40188281064e0dac18d428182f242ec07691a70502058c01f828d85ea001406c42818ab60a8c2834067804a0e842978543040e0ebc0338197888a0c840d6830502f1019e07780250682044c1a583ab074214bc2a18399055a081c1d78197035a019a0cbc277032e06848ef8031217605e40b180ed0ab60c6c1db8211056109de214836b07c5081e077852f004a0d041cc83a109760a3c7f284190822134c26b84110542013416c40ef804a0ebc29782991b6a0d3c004804707420eac1cc871f00cf044c214801d088a0dac37d854307c606dc0778351034e0b1415a8067051a07341ea4067840e0a0417b80db0256019c29182770cfe335c01842b585fa081c1e7429987420a62157c3c105e207341e44299804a0eac14c42ad804a048a153c02108a22ae2151c211076d0a76229841d0bca0e1214cce7300610a561c1811283c30784002890285233f7c01841f58d7207d2147c4c500610a1e2018112850b100c18f811282ab0ad40aa836906c109b6012831e848b0adc190821104d9083e1588369072d07ee0fd860b0612084412482431c1a083c122420b84d6082c148427d802e0ab42eb4039870200e4089425f84320f741f081131df607620c6c25f0319096e6d4825a84e70da4089427186aa044a137c03f02c509a62ad811284cf11ec089426383e2001446d4201863a12f42968e830ae63a2a0bcc1790141028e48380050401002e00580a284c3002c835400d8016003212ec00b0a010966005829884ab002c1a3425380161d6a126c00b04f90906005829c847f002c212423d80160b8a11cc00b04cd036600580d88257002c095423780160c62118c00b10fd05c600581708453002c41542258016209a111c00b1051086600588f2842f002c4c6420d801626d2100c00b136d07c6005893e83c3002c4d941d9801623d20d1c00b11f5054e005898e8273002c46b40e58016250a050c00b1289024e005892c8123002c188408d9e3a0f42030c58f01421bc4004801906b9010622e8d60804b00940308043011a0102030c061004a3e84317840b001605c411880ea80c3018401284af094612a424e8fa1075e16b4307870301221ba40d481ab044e03940058163012600da08ec2a716210396327804e8123128c25484af093a1c0c120406182f605fc030817b02fe0472030c3af04810106113869a804b009403080410dd206bc109873280830094030804102a5018601285ad0a5e010403080e5012219247be40e580c20104048802500820e8429780610b760904166855f03c204e40da80e4827304e428c8f3081cb00941d085bb00c20784020852f0c1e0904353871f001218241d5839903b23ddc32980e5034604e20f0c605069203420ecc2a90a31018611380250a5e0e840308db502f615e40d081ab0c1203942af40378b0213e40e88497006e087a072c54f1b9d0186374802507563e8415481ab03c233e2012c1d9035207643748025080636d41cf8cf9001607640128fa1081606ac0494025844e076401286e90aee193c77380610c9606ac2d58db4804b01040ec85f1034206b40d580e504ae07ec0fe824f0066095401280db066103960ec80410c8e08dc0d686150a6e06ac0d481630dd2084c0d7849301ca026435b86b90b2a3b5c2638db51e6216ac6c081f10bdd03962c081dd01c907c60bd8fa10c360786005809283b30104063415382a6281c52c81d705ad054e1cc80a7818e0eac39987b109120b4a03bc4310cb5010611383af07463e8405386e900ee1b840d481ad035601040a9864b05f63e020a9c6e90d0e16ac3c08db48083002c0b1804101271ac48624077814e1b84053864f075e06a40d680770082058a03bc0a70352193c37480770d621874138842d09d6024a053c3af0086365408e4077875e0e6c1d18043075a38b40538453083e10640d7856703b205fc047815300423e0403b900683b3029c0ec81af883206bc6da41d9875e03dc2b440a7875e0e6c1d68ea30962084c37480a70016084c3748605019a078416e8319142e076450641e184261ba402183c91b2a10ea03fc07f0225072e1c08112839313ec0bd850d0ca608f20e3c49909560cb20e0cc6518c20d9462e404f8556013a0cfc0830225))) (q (q (ReplayFast.packedGroup 6 0x3a5c12e4065825611bc25c84dd0f161ed43c8870d0f121dfc2f88005013a2fdc07080f9017608dc0318239006236041348df880bf090402e812b02e23f4202ec07d04360136009805e8077013401d8163000a088c03e805d0436017e00280690085017615984850996133a026c241025605c41f68c61007609040b181710256273c3c8870d07da00142f88669024613bc11c805f01be037404f805d04ba3f34049818f00e20cdc026811318260fc40668b62809b0194026405d8256037c0318669000a088c26b841908ee1e04352809305da09ac78480cd00ba0acc0a485fd0b4d017e0b184ef0472090409583ed000a05c433484d7017608dc05f80bd07163604089805f0556063c0268337073e0e8c1d0818300e207e420c8f350a3101c603881cf0f7101360b182ab048211b44e7878b0f6a1e1c1f684b9009a0d84605825d00e21214301405f800a088c35280931f9a07e423b83870b4e0acc20b85e6809b058c0028229044a0aac0c7805f17f6013460581f8809b08ec2b18005067211a4116804d0bb1017e11d8563006a061419f872108d21bb4116804d825a055a01dc23d000a09046d387e90f1a273c09584b909b6044c11191891ae2097201bc28d008900ae02485e70e65009e6da83a11b61008e1c0802b022500766b18aeb06d2354a009c491024600740118013004e05f41dd4027803a008c08a401d804600740d680270246008c00e81ab002610141c083af0099009e0898027004600740d580430416004c0bc8037081e058c2ad821f0752356a01bc023006d009e011801d0356004c0d68fd50dd200ec089802b004e008c00e81ab03521b0c0a4403b804600740d686cb049e00ea013c1010245008e01184cb01ae0324265869f01ae01d402185990e3e025c71680090b1e048c0bc802700be004c040810101121c0c22b8fa722e2347a044c4d70426118c0a080d881031c7c04b869f0b32132c11080e303ae27f4208407580fa048a013c01309960fec2ca904f0d3e1c0c09181b1004e28d409f80ff0085009e82784cb0d3e165438181b107f6009a02fc12307ee048c02f80750d3e004c265808101da03a47f281f5008628d405681ad03de077462f40818b32135415083d107a61784229870280eb166407380fb0f59017e09184cb00ea039c07d820b071602cc00e81e702be065402f407582460fdc00984290356013604580428057010c01581ef03a22b5a015c2c1169e074467140138056004c7d081228027004c089802b02560f7c1f583e9099625c42dd80250bda0782015c02b01ad00de0d6801c80571a7c00983d90996020401b84a9094612b40158fdf1bca03dc7bb8fc3009201d2015c20b044e004c265802b016605bc026402b80260f647e1802b1b6a194437440378102082c1ec803709aa2b14878838b083e06c433081f71f8500de113801301020f640268f1f0eda37941c780370b32369414b408189960eca03ac411003900de38f801c80270f640fd822702f20204021815300ea004c062801d035a0e041cc83af0a6e06c42658089006d03160fd808107b201d400e81ad0702004c1d781a10086082c332842708a203b408e401380ea00740fd808107b206b41c086e90996174c00986470c5e1eec199401380ea00740fd808107b206b41c086e90076068410580e7054e004c11a811880eb07ec11381790102010c0a9820b07b2132c2cc8075068a0314224845708aa114c3de829d2046069c2c785d30e950316265859903f6089c0bc80810086054c1058159082203140a280f71b3a098c1f0824082a7134c26a821302a5082e0bd817f0039054e0a0820905d2085c1f08152841308641f081d883f70f6409185bb004a15e463183bd07020e3c39541f78d7a029a01bc1a9006d05f607b817c806f075401b816283df2d2c5548b4f070209ca0edcfa10089073e088853c839b33dc095410b81a605c2083c06b008503d607a81070215065e241811282db16f4324848c82d33044566415585560a0a0a5c329064e084415f40fd95ca3532078c38102262acc1b58365156103be5a1824281c727ec0eb822080d308e4177813880cf12d478c40438086019c03481ad01c501a6033806907f603bc30580f102da03dc034860b024503c629381da81df019c0348043007203ec306812280d3019c021806901c700e407d8285024501a603481a703f6048a034c06701ce069c122806900ce07b40d380e70086038c077839704220cf2077c03301ee039c07d80fd07de09aa071c0ef00cd01a6033806902aa038c09180ef81ee0c0a071c06902aa038c0914029805214941b3820881c7019c07380f7041501a60fb8033039e09e2033c0f104b6038c152806705fa01a410283ce80d3010c03481a7007101a607180f100ce03bc0fe825b054a0354136812a80cf03bc0fe825b01e2038c15280d50256065c0b480690b1e03c407183010792010c0cb803900ce1bf2071c265032e010c07181690071038e0a5806904ca1c7c2cc858f04b6065c02186fd034e0a3c34f8d491f86038c08081ef059e3b5a0a5c0ef03fa096c07884a501aa04ac0e6804306fe1494553814b085209b6080920484b701a47f280ef032e03c409180ed240903be077829b032e048c07682ba81df065c077820f81a6048a0edc01d0a8503be095825b03fa010c1ce80690072) (ReplayFast.packedGroup 6 0x1ab46a740af800a0dc41294089800a13fc00b84fd0c32022403b83bd00a205e401d8253047201ac0b1862b016a0fac6b04077800a01440bc84ff09fa00ec00b8077011218640578253047201ac0b1862b036e044c1f584231a2d02be0d68077800a01440bc84fd09e600ec03b86e904a608e40ab81a90356044c17980af07d6058c2ad862b1ab1034634080d082af08e40bc864f01a3058c31580411aca17e46b44077800a00ec12984ff01ea2c6c03b406b847201ac0b040518c0a13fc279803b01a2014436f815902ae13fc279803b098e059a0acc0d100a21a3400f84fd0c7a12dc14b41578cb603d2068c051077901de27f84f3097e01dc0684155800a40fc0608a1482a72e5c5c985f3172904ee69186228257065c23c80ba820b118409d80b281ef003439d40ef882e0082073c10b04ce3da405940e3830205ec0aa8016815f01e4059408381ee083c7d0826081030da458640718a6203e40f5402998c200a47878243010201c40098239012602bc1f6800d010605e2057c24300e2004c11c82e505de0204630810702f2097c2d1827118d2034c32e80e701c603ba038c12718c201c41f6811280e300a4787808100e2318408983e503c209c4006819f016502060148f0f04863184040817907d60f9c1ee81e10716037c11c811301270bbc17281d8810302040498025038102060148f0f092208e42f8824318c216fc63486ad18da041c1ef83e9047e07841c58189000a17742de81d905c21d3a014c02902f2020410e80938c1e06b40944081805205e40408127010700940e581ab015e04a40f680ee810300a40bc81c100a3009410e402998c200a40288c650bf202fc6344051805202fc01483fd148629042fa81c709ca1504082402982c608e40a98083005217d463485410b46168409581ad0372069c6028acd182e01442d740298472058c0a9808302823184049808118ba090c0d681b9036e30145668c4504a200a2049c5f107d631cc064811281030ebc58880810116024c04b8acd2056036c07781128107290c52085f118c231942fc85f70ab6155c6348c6b0b2630a40578083075e038458881f3029a3012057cc5d039606ac60280af1825054e0b18c6102a631942fc855b0aae31a463283b107562c4462e81cb005e0cec0d5875d01de3014394848682a708e412185f102c6054c63585f5034e305c0ba853f098e0ec41d58b1118ba0cbc017815701923cc40f981e518da30146148523031a189c2c3879a82af04ac0d680ef182630120a9c541047204ac2638153018a0eac62e8c13035a30120a9c2390486318463485a30d5a06e40898c6d159a368c06d849b07f62c420a0c2430a4e14a40a0412b8be231841f58c730a4e14ac0958c68829b001430b4145800a094a0a0cc690d5a31b2069c38b01a504ae2ce85a3025504fe23f87e0825f3e840bc406589d2019206fc013016a037a096c533017504ae05a83bc824f08740bc40d384e20f4205ec0d30179032e06980ca8207040c0954123840e04aa03fc07f025502d605a812a823b102c0954119881204aa08ac3f702550406080812a81ef03dc09540e781ce04aa076c0ed025503fe07f812a81e703cc0954113843604aa061c0c3025503a6074812a820f089c09541058416181a030c17f00c103ee0a6825680cb0c34032406788ce019a034c01300d103c62a880f081f3004c25d40eb802615ba071c01308e90386009854281bf02fc80d40d980261bf206bc0130b910336009810680d7004c03540c980261cba062c01302ed02fe00985c6817b0d8c20940bb86c60d3a059c385022502b61be811281430fc4089409f86ee044a04bc3410225024e1bc811281170dd408940898ada044a041c343022502061bd811280fb0d64089407986ae044a038c4810225017600b8510808b0b94021403b802603e2006c57b022500160068fa100ba001401d83bf046e0112032c5d50e2901160b890ae801b00340bc403b801a05e401d81130872098a01dc03b001a00147d08dcb041900ee01d800d047a0114238846d02c645344b84045800a0114072404d80fa04aa022c4b9001a001426f87910e1a028410e804d00c601f409583e9239500ee01d8263001a1b54022809104820c34236806500260fd4380812b02e20fa462a406584821a8c11c403b801a1b540ed400d807633dc03c806500760204089807101220034277808880e3058c2f8844104ea0014049808b047a020c0268097098a01c204bc16304720414369408b800a088c100808988021a540028231025617c413180cd046e17441f28406810300ec23f807902c604ac2ed803b1fb6098a03cc065007600fc048803f00ea08f46d387e70ed61c2c3da80790226130c2008cf702560f1c8ad826280f333dc1b1803f047a173c2f8812b07d60fe42ff82630b3a0fcc7728c911a89019601d806519ee11cc0028de51fb60e841d180cd046e2e7c57c824902ba2d84218876717461ab411c406580ca00ec2608005163a1ea404980790026171c36c4079822613642f88239025e0bb401f81631af2156c2ae4075861a08f2038c5f11dbe3684066823701b217ac5d040659af600ea02fc5f1006100ee01d805f00ba090409580650572004c11c4065848211bc25c83d909ba1e1c2b1866301f201940b88241000a08e47a180eb162201e4049815d024e)) (q (ReplayFast.packedGroup 6 0x24c01585cb033a001435c80d28057004c11c814f00ae003c0ce4027802608e40228223019a084c0bc80630b12162c2c7814f001e0d440d681b10396025c015807d004d018e06c80790395017605a80f30086004c11c804500d1015e07283e7029e0012027c1c30bce026a025c24901aa095a007c5d103e100060078001030d003e000800f043a02240858241013e0c1c0bc8337021e058c15981490222019c04b81f8807b158407d80d502d5007e08582e6801f048c000c00102020004007810a800f44ac14581448003087400f83a1000e058c0bc855b00ba05fc2388057009e003c1ec8001066e00f402580f100c601dc09d812c809703940b187630f92012a01ec3a102c605e42ad847107b20cdc01e876700ee08e4031901321a603c201ec471066e18946ff401f800e058c0bc804f001e0f640008337007a0e841a580770c4a007c01d816302f2156c7c5878908e208e401890130d5e1de4057407782c605e42ad8767047200c407a8cf5028a06dc145405d80020172003c001000e01761d083a30305001e10e81c502fe015c027800f00020174003803d072a0d341a58113017a0294042808b055605b42b580768117051401d913d0335021605c808480bb0004027808b0586478c02e408b83360514028828880af044c10e83a1009e00041d18183012a015a042c36d028901de000908d0379015e0bc80770372015a03bc2df00b33f840b1405796e62b3406a8b10809f00041d0839f009e0e8c0e18182809f059402383a1001e00041d183950226087405e84d50306013c1e580a500b2014c02b82c71afa017603a8c5680af11247d39170809f13540c18f49009e290479a404f82f208e408b81450d76050c0db82ab045e058c2ad8cf4805b2d5c5ce80d515d1003e00780bf0ede003e097800f04720e841d1811907e600040c181bf02fe0f64016805702c600fc02e807705c2013c0a2852b0ad607140b6407780ca02b2027c47d02fe0b840a281c5009d01762f8803703e2028c170830b10be05143f382ab0e621ed410a86010332426a02bc5db04c500b611c800f066e0e8408c83f3005a1ab42f883d900c600f40dc81b500ae03c43b087630f661f243008037007e058c2388f6280af0e841d1839f072a00040c184d30ab6058c3418165025a014420c81451e6a3d52028c64b025901061fc81f0805b40fc0608b9e803f156c3fb8084801f04641f98002801b00b4005cfdd0155000e060903f0491000602b80010006042c08040038016063c00182b303560b44285814880170754001c00107b2015c0c7803b0472051419b81630c5608740bc800304960b84072846f20261e1c3c485630fee443404b8d1c800708740c7803b00a2195a000c057031e00ec0a2800f0016000410e8002800306b40c7819f0002003c0a28537009204ac01d80b308be087411c80d102f1002e0078537009204ac005819f001a03dc22f80b28017063c1598001003e003c29b8049007602ec2638e8f00ba141409b81e9016a01048a68577024a002a020c23902f20fac020405d831e14dc054805c8003003c02b818f028a14dc024803b02f607fc2df85b5000202ec00182b30c92379a001c1790472058c315824b1ac20b841f380e4800308e40cf808b02c618ac03b8aef16ba000433e80028117192407b400f83e6003a028c431012e05e402b818f028a00ec0b185751f46033c2ad81ab021200c2007c18f028a00ec0078657012e036c2be81a900a205e2007c18f00ae012429b817b0566022c05d8165098e18e47808137016a003c08591c68117063c01d8097040644dc5d2861d009205ec09c40578a6e0124095818f007606bc0bd84d3039a015c1598135012e067c0c58187001a080c059810501ce117c28b808b226e187409cc1df0a7504de00f8137077104d629b80490176063c01d80570566134c0bd81d5086218e4780832b0465015e7d081790986134c0c7803b0472051429b8049025606bc0b1862b02b602ec2ad8153072a015c7478e15026a04e46b240578a6e012401d84d3025606bc0bd8de11f320e2425885e709a606a402b41539f4205e40e683eb0a6e012405d812b007606bc0a98de10aea3e8c6398be90582091c680415397aa3e840bc81cd07d6134c7478d59026a04e62a28c72826f0e3402e410d9e86090207ec2e1048501460288d1881171a1c045846481e30dbc21e8372811f023c3ac4005800a082206dc00504b1035e002825481830014060406d800a01b2055c0050155000e0028002815f001448440ad800a068a044c005027101e629780d680ef2d7457780db1ac101461f58112803f001427f84f30076007c32d8fa308ee15ac0288179002e094c11c806b022602bc0588079011201dc04b80ac80ef001406083eb00ed022627e84f309aa079c1158059014901de00b84fd09e6055481f822b00ee2e4c0b2813701e101e6002835f06b6151c03c80cb09920fac04440af800a00ec028817900d6044c11c825309fe13cc00f865b098e3e8c2b580170c5e0ef41dc900f012e10c424f838f07d601dc1af845901961324044c15305c2095203bc00504a613f427980170456043481f80c116f60ca41238b5e803f001403b83bd007601440bc806b016a08e412980890d1a007c27f84f30dbe078c05781b5039600e414b8b1b0e3a0fac57380fd06d2) (ReplayFast.packedGroup 6 0x18001027d000e0008005021600a2000c007030e0fcc01d80050002002401f814509b208e400182e103e20194126400980020514003812f030e0fcc01d823907b200140b184710ab618ac00486770cea0a7c22181f101ae003c37b4009800e04bc0028001028a061c1f9803b04721f043b2804105c2000a000c00b000e0aa400483a700021ea4009818f025e061c1f9803b04720ea404e83d9000a40fc00180c100222e7c5c88b7701ba1254356833f05261c22005c007025e0fcc002803f207e030403a8091001a40dc5c640078076005c0b18239000e04340a240078076005400b80090026001c1d483a7016e02c400080050f52047c15485a9004201cc099810b00be08e40a88c69032e1ab402c8c6d02823cc40054017800200646058017000e002400980b1000a0acc08581208033006400280090026042c0038111007608e405b80b107b20acc24284170036047c07e814480370084036823f20e609f200cc0050012004c0858007022200ec11c80b701620f6411180e51a3a3bfc8a58625028a063c15583c5090a03ba003c005021600ec00483a7002602dc05880011812001c09881330042038c0e4400780120e9c0008c090026005401d82390032067c00d8e3d00b206cc0a084950116001a00dc19f03760acc02c4019829208e41548c0923d2051432b909f02c5005600981268003004c00040118be200aa006c5f1006d002e2f88c72801300440058005207e002400685290016004c2e28191030613cc1ff800507e605e40858c0c801b002400580130b8a06440c184f307fe00040758239000a14e40dc81411c1a35f402183f30215002e00980010012171400280110016061c1f980eb047200e429481b9007a008a005c013001217140088005000203ac11c800b0a5206e401e80308017004c00485c5001a00440008641001602840cf819700aa011485682948017004c000800d0012171429c80eb0022001413f81790c8202f41c585a700160acc6d9903107ae19a4648400b82c6195c2ad823b195a2d5c5ce8d51206a00d4005401180260872006c00900260642004c005006600240508010801300640048033005a004c0008005001a0f2c052801500a6016c00d801d0c82060c0e284ed02d201d40db8c570586170a00ec00503ca007a006c01907ea05e401980130002006c00681e5004e00745788b03040a2c040d281a701022a8a00ec005004a2fe45b1801d034a09ea012c02f0a4a05cc0a6872916ce1c140124027800a2dac5858bff183e03540a68ac30ab206e462c400d8032006c019801300022c440138b6b18b62ffc043800d2369009e0198013005e30145b9800b02e5006e009800103e6077c320827f008d00660198005002340fc0608b728013004c00280110012006400d838f004e40fc0274027803600240088033002600042f381c3008e19040f98c5d162230140138c28808f135402380330026169c14b8049030606a40c78ba50a2e13340a240498066004c00081f3074a27ac51b8a6f004e288a023c013000203aa022c0130002001401b80bd0bd635546098cb080670014085802d800a3e840c383f302f200cc021803f02c6156c022802d18e613f428185410e6d011600283f3207d010e01b85eb16b62bb406a903f174100ce02180bf002616d426180011d2604f40a38c09096600cc0f983cd000d010e009800109863e747d083f3030e00140dc8073019600e6060802a806711f4324811a805705e45ce802b0ab609bc2f5402b973e2e742f98ba08017021c00540278a4a0532012c0870155008e02581fc803b2adc5b180d515fd004e002820f0c22004c06380830251004e002820f004a0a1c30986110356010c00e81d303ba004c01181930199008e0028023004e0da40478b4c804f00140478aaa804700140478b568027338403d8ad8800b00140118013017e132c05a80010afd008e11c8005023a05e408a812302320f6407f8113008601142d180930ffa1e2c3da800f0bfd00160138023020e05e4002805d0056003c0f883dd022603247208b53064e07440eb8ce700e2329a015c023020e05e40028033004e02fc11c8023020e044c064804505ca390407481a50295009e0028023004e017401583bc80670f9c1ee81cd03c100ae08381790226004c03582390b4600cc172800f03e20f746ab8d5d146a0eec2ad8d9100aa01240d48163017601443c740278046041c0bc800500ba044c0d681b9002628d411c83dd008a07c2011c0230372008c002805d004e0ef4807852b017601240638112804f008c1c580df0472041c0bc805d035a149c0898045018a03e4888842901da405402b40238716037c11c810702f2001402e802700560ef41da84c7009a044c01c8045012634741f38023033a172c030402b809a018c023852f020e00ac32e844d08c2044c7d380cc808f017403181030186001480780690176011c024806700de1972033c05d00cd01a602e810309ea14dc0c186ab0225018e1c584d500ba018c323862f00d214dc053811280d30174031900f01da444400280bb00120124033c4f10225018e0769111020e14bc015c0e10225009e1c584c317aa03b40464005822601740098239020e05e403f8043008a009c1de80971a3a02642cc83b90986))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25638 : (runProg 6 (evenMask 217) (s25638,get4 s25638 0) p25638).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h23 h27 h64 h76 h78 h79 h84 h87 h88 h93 h102 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25638 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4152 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1146,Z6088,Z1146,Z1146⟩,⟨(R u102 Z2086 102),(R Z7301 u16 16),(R u102 Z2086 102),(R u102 Z2086 102)⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u84 Z186 84),Z4680,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1353,Z6572,Z1353,Z1353⟩,⟨(R u107 Z2276 107),Z7434,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u88 Z399 88),(R Z5161 u78 78),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1563,(R Z6918 u16 16),Z1563,Z1563⟩,⟨(R u113 Z2513 113),Z7718,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5311 u15 15) u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z7138,Z1886,Z1886⟩,(R u49 Z2686 49),Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4202 u15 15) u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1242 88),(R (R Z6232 u64 64) u128 128),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2155,(R Z7326 u16 16),Z2155,Z2155⟩,(R u113 Z2937 113)⟩,⟨⟨Z258,(R Z4765 u78 78),Z258,Z258⟩,⟨(R (R Z1439 u12 12) u20 20),(R (R Z6712 u64 64) u128 128),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 Z2320 109),(R (R Z7467 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u76 Z489 76),(R (R Z5216 u15 15) u79 79),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u88 Z1653 88),(R (R Z6945 u64 64) u128 128),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨(R u49 Z2530 49),Z7773,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3488⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z5641,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R u102 Z1981 102),(R (R Z7171 u64 64) u128 128),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2745,Z3795⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4236 u15 15) u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1310,(R (R (R Z6290 u16 16) u64 64) u128 128),Z1310,Z1310⟩,⟨(R u43 Z2214 43),(R Z7358 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2983⟩,⟨⟨(R u23 Z310 23),Z4863,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u93 Z1501 93),(R Z6770 u16 16),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2356 109),(R (R Z7563 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3193⟩,⟨⟨(R u76 Z604 76),(R (R Z5271 u15 15) u79 79),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u102 Z1768 102),Z7003,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2602 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3585⟩,⟨⟨(R Z1067 u29 29),Z5786,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2006,Z7200,Z2006,Z2006⟩,(R u102 Z2777 102),Z3858⟩⟩,⟨⟨⟨Z139,Z4360,Z139,Z139⟩,⟨Z1326,Z6392,Z1326,Z1326⟩,⟨(R u107 Z2239 107),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z5069 u15 15) u78 78) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1532,Z6853,Z1532,Z1532⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7617 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3255⟩,⟨⟨(R Z693 u16 16),(R (R Z5295 u15 15) u79 79),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1833,(R (R Z7052 u64 64) u128 128),Z1833,Z1833⟩,⟨(R Z2652 u20 20),(R (R Z7842 u64 64) u128 128),(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3654⟩,⟨⟨(R u88 Z1123 88),Z5862,(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z2057,Z7257,Z2057,Z2057⟩,Z2827,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4170 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z1163 23),(R Z6106 u16 16),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u102 Z2090 102),(R Z7309 u16 16),(R u102 Z2090 102),(R u102 Z2090 102)⟩,(R u88 Z2870 88)⟩,⟨⟨(R u1 Z200 1),Z4696,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1358,Z6589,Z1358,Z1358⟩,⟨(R u45 Z2301 45),(R (R Z7443 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z5178 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u27 Z1579 27),(R Z6923 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2517 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3393⟩,⟨⟨(R Z906 u20 20),Z5500,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1890,Z7143,Z1890,Z1890⟩,(R u113 Z2708 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4214 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1247 88),(R Z6244 u16 16),(R u88 Z1247 88),(R u88 Z1247 88)⟩,⟨Z2178,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2178,Z2178⟩,Z2958⟩,⟨⟨(R Z271 u38 38),(R (R Z4775 u15 15) u79 79),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 (R u76 Z1453 76) 84),Z6725,(R u84 (R u76 Z1453 76) 84),(R u84 (R u76 Z1453 76) 84)⟩,⟨(R u109 Z2324 109),(R (R Z7478 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z510 u78 78),(R (R Z5220 u15 15) u79 79),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u88 Z1665 88),Z6961,(R u88 Z1665 88),(R u88 Z1665 88)⟩,⟨(R u113 Z2550 113),Z7777,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3495⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z5649,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R u102 Z1985 102),(R Z7175 u16 16),(R u102 Z1985 102),(R u102 Z1985 102)⟩,(R Z2760 u38 38),Z3813⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4240 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1314,Z6316,Z1314,Z1314⟩,⟨(R u107 Z2226 107),(R Z7364 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2987⟩,⟨⟨(R Z348 u79 79),Z4874,(R Z348 u79 79),(R Z348 u79 79)⟩,⟨(R u93 Z1507 93),(R Z6775 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2361 109),Z7584,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u76 Z612 76),(R (R Z5275 u15 15) u79 79),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u102 Z1774 102),(R (R Z7015 u64 64) u128 128),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2614 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3615⟩,⟨⟨Z1095,Z5806,Z1095,Z1095⟩,⟨Z2021,Z7218,Z2021,Z2021⟩,Z2782,Z3862⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4460,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1335,Z6434,Z1335,Z1335⟩,⟨(R u43 Z2244 43),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u88 Z385 88),(R Z5096 u78 78),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1536,(R (R Z6877 u64 64) u128 128),Z1536,Z1536⟩,⟨(R Z2484 u128 128),(R (R Z7622 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z5299 u15 15) u79 79),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1853,(R Z7059 u16 16),Z1853,Z1853⟩,⟨Z2662,(R (R Z7851 u64 64) u128 128),Z2662,Z2662⟩,Z3683⟩,⟨⟨Z1127,Z6032,Z1127,Z1127⟩,⟨Z2067,Z7278,Z2067,Z2067⟩,(R Z2836 u87 87),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4180 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1167 23),Z6134,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2095,(R Z7315 u16 16),Z2095,Z2095⟩,(R u88 Z2882 88)⟩,⟨⟨(R u65 Z227 65),Z4708,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1383 27),(R (R Z6598 u64 64) u128 128),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2311 45),Z7451,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z459,(R Z5185 u78 78),Z459,Z459⟩,⟨(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R (R Z1623 u79 79) u87 87) u91 91),(R (R (R Z1623 u79 79) u87 87) u91 91)⟩,⟨(R u113 Z2521 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3410⟩,⟨⟨(R u84 Z922 84),Z5615,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u109 Z1930 109),(R (R Z7157 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2718 113),Z3764⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4219 u15 15) u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u27 Z1258 27),(R Z6258 u16 16),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2201,(R Z7348 u16 16),Z2201,Z2201⟩,Z2963⟩,⟨⟨(R u102 Z283 102),(R (R Z4780 u15 15) u79 79),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u76 Z1458 76),Z6741,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2328 109),(R (R Z7487 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z5241 u15 15) u79 79),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6970 u64 64) u128 128),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2555 113),Z7783,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3540⟩,⟨⟨(R u84 Z1030 84),Z5757,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u102 Z1989 102),(R Z7184 u16 16),(R u102 Z1989 102),(R u102 Z1989 102)⟩,(R u102 Z2768 102),Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4248 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1318,Z6334,Z1318,Z1318⟩,⟨(R u107 Z2230 107),(R Z7368 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2991⟩,⟨⟨(R (R Z352 u79 79) u87 87),Z4900,(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨(R u93 Z1514 93),Z6786,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7598,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3209⟩,⟨⟨(R u76 Z616 76),(R (R Z5280 u15 15) u79 79),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1784,Z7023,Z1784,Z1784⟩,⟨Z2628,(R (R Z7826 u64 64) u128 128),Z2628,Z2628⟩,Z3619⟩,⟨⟨Z1103,Z5841,Z1103,Z1103⟩,⟨Z2044,Z7242,Z2044,Z2044⟩,(R u23 Z2797 23),Z3868⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4570,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1342,(R (R Z6448 u64 64) u128 128),Z1342,Z1342⟩,⟨(R u43 Z2250 43),(R (R Z7410 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3052⟩,⟨⟨(R u88 Z389 88),(R Z5148 u78 78),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R Z1541 u29 29),(R Z6885 u16 16),(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u49 Z2505 49),(R (R Z7631 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3325⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z5303 u15 15) u79 79),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨Z1862,(R Z7065 u16 16),Z1862,Z1862⟩,(R u84 Z2669 84),Z3691⟩,⟨⟨(R u88 Z1133 88),Z6046,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u102 Z2076 102),(R (R Z7286 u64 64) u128 128),(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z2840,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4194 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6160,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4751 u15 15) u78 78) u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1414 27),(R (R Z6628 u64 64) u128 128),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u109 Z2315 109),Z7456,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z478,(R (R Z5209 u15 15) u79 79),Z478,Z478⟩,⟨(R (R Z1648 u16 16) u64 64),Z6937,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7758 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3454⟩,⟨⟨Z936,Z5636,Z936,Z936⟩,⟨(R u102 Z1975 102),Z7161,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u113 Z2726 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4232 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1304 u91 91),(R Z6278 u16 16),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2205,(R Z7353 u16 16),Z2205,Z2205⟩,Z2975⟩,⟨⟨(R Z294 u78 78),Z4809,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1495 93),(R Z6765 u16 16),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2333 45),Z7532,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3183⟩,⟨⟨(R u76 Z594 76),(R (R Z5245 u15 15) u79 79),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1746,Z6992,Z1746,Z1746⟩,⟨Z2574,Z7788,Z2574,Z2574⟩,Z3569⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),Z5774,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨(R u102 Z1993 102),Z7191,(R u102 Z1993 102),(R u102 Z1993 102)⟩,(R u102 Z2772 102),Z3831⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4252 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1322,(R (R Z6348 u64 64) u128 128),Z1322,Z1322⟩,⟨(R u107 Z2235 107),(R Z7378 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2996⟩,⟨⟨Z360,(R (R (R Z5064 u15 15) u78 78) u79 79),Z360,Z360⟩,⟨(R u93 Z1518 93),(R (R Z6817 u64 64) u128 128),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2435,Z7603,Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5284 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1819 107),(R (R Z7033 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2640,Z7835,Z2640,Z2640⟩,Z3635⟩,⟨⟨Z1113,Z5855,Z1113,Z1113⟩,⟨Z2049,Z7248,Z2049,Z2049⟩,Z2816,Z3876⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4580,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1348,Z6536,Z1348,Z1348⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7417,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,(R Z3075 u64 64)⟩,⟨⟨Z394,(R Z5155 u78 78),Z394,Z394⟩,⟨(R u93 Z1550 93),(R (R Z6900 u64 64) u128 128),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2509 113),Z7695,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5307 u15 15) u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1877,Z7098,Z1877,Z1877⟩,(R u84 Z2673 84),Z3712⟩,⟨⟨(R u88 Z1137 88),Z6072,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2080,(R Z7294 u16 16),Z2080,Z2080⟩,Z2852,(R (R (R Z4122 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4156 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u23 Z1159 23),Z6092,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u102 Z2087 102),(R Z7303 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z4684,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1354,Z6580,Z1354,Z1354⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7435,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z401,(R Z5173 u78 78),Z401,Z401⟩,⟨(R Z1571 u78 78),(R Z6919 u16 16),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2514 113),Z7721,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩,⟨⟨Z883,(R (R Z5312 u15 15) u79 79),Z883,Z883⟩,⟨Z1887,Z7139,Z1887,Z1887⟩,(R u49 Z2687 49),Z3756⟩⟩,⟨⟨⟨Z35,(R (R Z4203 u15 15) u79 79),Z35,Z35⟩,⟨(R u88 (R u84 Z1244 84) 88),(R Z6234 u16 16),(R u88 (R u84 Z1244 84) 88),(R u88 (R u84 Z1244 84) 88)⟩,⟨Z2175,(R Z7327 u16 16),Z2175,Z2175⟩,Z2942⟩,⟨⟨Z261,(R (R Z4769 u15 15) u79 79),Z261,Z261⟩,⟨(R u84 Z1450 84),(R Z6715 u16 16),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2321 109),Z7468,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u76 Z499 76),(R (R Z5217 u15 15) u79 79),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u88 Z1656 88),Z6950,(R u88 Z1656 88),(R u88 Z1656 88)⟩,⟨(R u49 Z2531 49),Z7774,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3489⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z5643,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u102 Z1982 102),(R (R Z7172 u64 64) u128 128),(R u102 Z1982 102),(R u102 Z1982 102)⟩,Z2749,Z3799⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4237 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1311,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1311,Z1311⟩,⟨(R u43 Z2222 43),(R Z7360 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2984⟩,⟨⟨Z330,Z4864,Z330,Z330⟩,⟨(R u93 Z1503 93),(R Z6772 u16 16),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7566 u64 64) u128 128),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3201⟩,⟨⟨(R u76 Z605 76),(R (R Z5272 u15 15) u79 79),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u102 Z1769 102),Z7005,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u113 Z2603 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3602⟩,⟨⟨(R u93 Z1076 93),Z5788,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2017,(R (R Z7201 u64 64) u128 128),Z2017,Z2017⟩,Z2778,Z3859⟩⟩,⟨⟨⟨Z141,Z4432,Z141,Z141⟩,⟨Z1327,(R (R Z6398 u64 64) u128 128),Z1327,Z1327⟩,⟨(R u107 Z2240 107),(R Z7388 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨Z380,(R (R (R Z5070 u15 15) u78 78) u79 79),Z380,Z380⟩,⟨Z1533,(R (R Z6855 u64 64) u128 128),Z1533,Z1533⟩,⟨(R (R Z2460 u16 16) u64 64),Z7618,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z694 u16 16),(R (R Z5296 u15 15) u79 79),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1837,(R Z7053 u16 16),Z1837,Z1837⟩,⟨(R Z2653 u20 20),(R (R Z7845 u64 64) u128 128),(R Z2653 u20 20),(R Z2653 u20 20)⟩,Z3656⟩,⟨⟨(R u88 Z1124 88),Z5865,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2058,Z7261,Z2058,Z2058⟩,Z2830,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4172 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u23 Z1164 23),(R Z6108 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u102 Z2091 102),(R Z7310 u16 16),(R u102 Z2091 102),(R u102 Z2091 102)⟩,(R u88 Z2873 88)⟩,⟨⟨(R u65 Z221 65),Z4700,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1359,Z6590,Z1359,Z1359⟩,⟨(R u45 Z2306 45),Z7444,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z5180 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u23 Z1581 23),(R Z6925 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2518 113),Z7733,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3395⟩,⟨⟨(R Z907 u20 20),Z5608,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7144 u64 64) u128 128),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,(R u113 Z2712 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4215 u15 15) u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R Z1251 u87 87) 88),(R Z6250 u16 16),(R u88 (R Z1251 u87 87) 88),(R u88 (R Z1251 u87 87) 88)⟩,⟨Z2180,(R Z7343 u16 16),Z2180,Z2180⟩,Z2959⟩,⟨⟨(R Z272 u38 38),(R (R Z4777 u15 15) u79 79),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u84 Z1454 84),(R (R Z6730 u64 64) u128 128),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u109 Z2325 109),Z7479,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3158⟩,⟨⟨Z512,(R (R Z5221 u15 15) u79 79),Z512,Z512⟩,⟨(R u88 Z1668 88),Z6962,(R u88 Z1668 88),(R u88 Z1668 88)⟩,⟨(R u113 Z2551 113),Z7778,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3496⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),Z5650,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨(R u102 Z1986 102),(R Z7177 u16 16),(R u102 Z1986 102),(R u102 Z1986 102)⟩,Z2762,Z3817⟩⟩,⟨⟨⟨Z87,(R (R Z4242 u15 15) u79 79),Z87,Z87⟩,⟨Z1315,Z6320,Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R Z7365 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2988⟩,⟨⟨(R Z349 u87 87),Z4885,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u93 Z1509 93),(R Z6777 u16 16),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7587 u64 64) u128 128),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u76 Z613 76),(R (R Z5276 u15 15) u79 79),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u102 Z1775 102),Z7016,(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2616 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩,⟨⟨Z1100,Z5809,Z1100,Z1100⟩,⟨Z2032,(R (R Z7226 u64 64) u128 128),Z2032,Z2032⟩,Z2787,Z3863⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4464,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1337,Z6436,Z1337,Z1337⟩,⟨(R u43 Z2245 43),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u107 Z3033 107)⟩,⟨⟨Z386,(R Z5117 u78 78),Z386,Z386⟩,⟨Z1537,(R (R Z6880 u64 64) u128 128),Z1537,Z1537⟩,⟨(R Z2485 u128 128),Z7623,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3263⟩,⟨⟨(R u76 Z820 76),(R (R Z5300 u15 15) u79 79),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1856,(R Z7061 u16 16),Z1856,Z1856⟩,⟨(R u84 Z2663 84),(R (R Z7852 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3684⟩,⟨⟨Z1128,(R Z6038 u16 16),Z1128,Z1128⟩,⟨Z2068,Z7279,Z2068,Z2068⟩,(R Z2837 u87 87),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4184 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1168 23),Z6140,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2100,(R Z7316 u16 16),Z2100,Z2100⟩,(R u88 Z2885 88)⟩,⟨⟨(R u65 Z231 65),Z4718,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u27 Z1384 27),(R (R Z6599 u64 64) u128 128),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2312 45),(R (R Z7452 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3113 45)⟩,⟨⟨Z465,(R Z5189 u78 78),Z465,Z465⟩,⟨Z1625,Z6933,Z1625,Z1625⟩,⟨(R u49 Z2523 49),(R (R Z7747 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3413⟩,⟨⟨(R u84 Z923 84),Z5616,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u109 Z1931 109),Z7158,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2719 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4220 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1279 u29 29),(R Z6260 u16 16),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2202,(R Z7349 u16 16),Z2202,Z2202⟩,Z2965⟩,⟨⟨(R u102 Z286 102),(R (R Z4781 u15 15) u79 79),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u84 (R u76 Z1459 76) 84),Z6742,(R u84 (R u76 Z1459 76) 84),(R u84 (R u76 Z1459 76) 84)⟩,⟨Z2329,(R (R Z7488 u64 64) u128 128),Z2329,Z2329⟩,(R Z3180 u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z5242 u15 15) u79 79),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6983,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2556 113),Z7784,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3553⟩,⟨⟨(R u84 Z1031 84),Z5769,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u102 Z1990 102),(R Z7186 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,Z2769,Z3828⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4249 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1319,Z6336,Z1319,Z1319⟩,⟨(R u107 Z2232 107),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2993⟩,⟨⟨Z353,(R (R (R Z5058 u15 15) u78 78) u79 79),Z353,Z353⟩,⟨(R u93 Z1515 93),Z6797,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7599,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u76 Z617 76),(R (R Z5281 u15 15) u79 79),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u43 Z1789 43),Z7024,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2633,(R (R Z7829 u64 64) u128 128),Z2633,Z2633⟩,Z3620⟩,⟨⟨Z1104,Z5842,Z1104,Z1104⟩,⟨Z2046,Z7244,Z2046,Z2046⟩,(R u23 Z2805 23),Z3873⟩⟩,⟨⟨⟨(R u84 (R u76 Z175 76) 84),Z4572,(R u84 (R u76 Z175 76) 84),(R u84 (R u76 Z175 76) 84)⟩,⟨Z1343,Z6518,Z1343,Z1343⟩,⟨(R u107 Z2269 107),Z7412,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3067⟩,⟨⟨(R u88 Z391 88),(R Z5150 u78 78),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u93 Z1546 93),Z6886,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2506 113),(R (R Z7632 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3327⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5304 u15 15) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1863,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1863,Z1863⟩,(R u84 Z2670 84),Z3707⟩,⟨⟨(R u88 Z1134 88),Z6048,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u102 Z2077 102),(R (R Z7291 u64 64) u128 128),(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z2841,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4195 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1239 84) 88),(R Z6170 u16 16),(R u88 (R u84 Z1239 84) 88),(R u88 (R u84 Z1239 84) 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7322 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z244,(R Z4759 u78 78),Z244,Z244⟩,⟨(R u27 Z1417 27),(R (R Z6700 u64 64) u128 128),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u109 Z2316 109),Z7457,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z480 u12 12),(R (R Z5212 u15 15) u79 79),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z6939,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7765 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3455⟩,⟨⟨(R u27 (R u23 Z953 23) 27),Z5638,(R u27 (R u23 Z953 23) 27),(R u27 (R u23 Z953 23) 27)⟩,⟨(R u102 Z1976 102),(R (R Z7162 u64 64) u128 128),(R u102 Z1976 102),(R u102 Z1976 102)⟩,Z2731,Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4233 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R Z6280 u16 16),Z1307,Z1307⟩,⟨Z2206,(R Z7354 u16 16),Z2206,Z2206⟩,Z2976⟩,⟨⟨Z300,Z4835,Z300,Z300⟩,⟨(R u93 Z1497 93),(R Z6766 u16 16),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),Z7533,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u76 Z596 76),(R (R Z5246 u15 15) u79 79),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1754 u38 38),Z6997,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2576 49),(R (R Z7790 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3572⟩,⟨⟨(R u84 Z1035 84),Z5776,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u102 Z1994 102),Z7192,(R u102 Z1994 102),(R u102 Z1994 102)⟩,(R u102 Z2774 102),Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4348,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,Z6366,Z1323,Z1323⟩,⟨(R u107 Z2236 107),(R Z7379 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z2997⟩,⟨⟨Z366,(R (R (R Z5066 u15 15) u78 78) u79 79),Z366,Z366⟩,⟨Z1519,Z6849,Z1519,Z1519⟩,⟨(R Z2456 u64 64),(R (R Z7604 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5292 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1827 107),(R (R Z7035 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2645,(R (R Z7836 u64 64) u128 128),Z2645,Z2645⟩,Z3637⟩,⟨⟨Z1114,Z5858,Z1114,Z1114⟩,⟨Z2054,Z7253,Z2054,Z2054⟩,Z2818,Z3877⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4582,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1350,Z6554,Z1350,Z1350⟩,⟨(R u107 Z2273 107),Z7418,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u88 Z395 88),(R Z5156 u78 78),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R u93 Z1552 93),Z6902,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u113 Z2510 113),(R (R Z7696 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5308 u15 15) u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1879,Z7122,Z1879,Z1879⟩,(R u84 Z2674 84),Z3713⟩,⟨⟨Z1138,Z6078,Z1138,Z1138⟩,⟨Z2081,(R Z7297 u16 16),Z2081,Z2081⟩,(R (R Z2862 u24 24) u64 64),(R (R (R Z4124 u15 15) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4166 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u23 Z1160 23),(R (R Z6098 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u102 Z2088 102),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z2867⟩,⟨⟨Z194,Z4688,Z194,Z194⟩,⟨Z1355,Z6586,Z1355,Z1355⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7440,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u1 Z414 1),(R Z5174 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1572,(R Z6921 u16 16),Z1572,Z1572⟩,⟨(R u113 Z2515 113),(R (R Z7726 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3378⟩,⟨⟨(R Z904 u20 20),Z5438,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1888,Z7140,Z1888,Z1888⟩,(R u49 Z2688 49),Z3758⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4204 u15 15) u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1245 84) 88),(R Z6236 u16 16),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2176,(R Z7328 u16 16),Z2176,Z2176⟩,Z2946⟩,⟨⟨(R Z269 u38 38),(R (R Z4771 u15 15) u79 79),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u76 Z1451 76),Z6722,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2322 109),Z7475,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u76 Z500 76),(R (R Z5218 u15 15) u79 79),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u88 Z1659 88),(R (R Z6958 u64 64) u128 128),(R u88 Z1659 88),(R u88 Z1659 88)⟩,⟨(R u49 Z2532 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3491⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z5644,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u102 Z1983 102),(R Z7173 u16 16),(R u102 Z1983 102),(R u102 Z1983 102)⟩,(R Z2757 u38 38),Z3800⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4238 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1312,Z6298,Z1312,Z1312⟩,⟨(R u43 Z2224 43),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2985⟩,⟨⟨Z333,Z4866,Z333,Z333⟩,⟨(R u93 Z1504 93),(R Z6773 u16 16),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2358 109),Z7578,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3202⟩,⟨⟨(R u76 Z607 76),(R (R Z5273 u15 15) u79 79),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u102 Z1770 102),Z7006,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2604 113),Z7805,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3613⟩,⟨⟨(R u93 Z1077 93),Z5803,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2018,Z7216,Z2018,Z2018⟩,(R u102 Z2779 102),Z3860⟩⟩,⟨⟨⟨Z148,Z4448,Z148,Z148⟩,⟨Z1330,Z6416,Z1330,Z1330⟩,⟨(R u107 Z2241 107),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨Z381,(R (R (R Z5071 u15 15) u78 78) u79 79),Z381,Z381⟩,⟨Z1534,Z6870,Z1534,Z1534⟩,⟨(R Z2482 u128 128),Z7619,(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z695 u16 16),(R (R Z5297 u15 15) u79 79),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1849,(R Z7054 u16 16),Z1849,Z1849⟩,⟨(R Z2654 u20 20),(R (R Z7848 u64 64) u128 128),(R Z2654 u20 20),(R Z2654 u20 20)⟩,Z3680⟩,⟨⟨(R u88 Z1125 88),Z5866,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2059,Z7263,Z2059,Z2059⟩,Z2834,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4174 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u23 Z1165 23),Z6112,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2093,(R Z7311 u16 16),Z2093,Z2093⟩,(R u88 Z2876 88)⟩,⟨⟨(R u65 Z225 65),Z4704,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1362 27),Z6592,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u45 Z2309 45),Z7447,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3105⟩,⟨⟨(R u65 Z446 65),(R Z5181 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z6927 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2519 113),Z7735,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3399⟩,⟨⟨Z908,Z5610,Z908,Z908⟩,⟨(R u109 (R u102 Z1924 102) 109),Z7149,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,(R u113 Z2713 113),Z3762⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4216 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R Z6252 u16 16),Z1254,Z1254⟩,⟨Z2195,(R Z7344 u16 16),Z2195,Z2195⟩,Z2960⟩,⟨⟨(R Z273 u38 38),(R (R Z4778 u15 15) u79 79),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u76 Z1455 76),(R Z6732 u16 16),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2326 109),(R (R Z7482 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3176⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z5237 u15 15) u79 79),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1674 u128 128),Z6965,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2553 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3521⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),Z5754,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨(R u102 Z1987 102),(R Z7178 u16 16),(R u102 Z1987 102),(R u102 Z1987 102)⟩,(R u102 Z2763 102),Z3823⟩⟩,⟨⟨⟨Z88,(R (R Z4244 u15 15) u79 79),Z88,Z88⟩,⟨Z1316,Z6326,Z1316,Z1316⟩,⟨(R u107 Z2228 107),(R Z7366 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2989⟩,⟨⟨(R (R Z350 u79 79) u87 87),Z4895,(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨(R u93 Z1510 93),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7593,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u76 Z614 76),(R (R Z5278 u15 15) u79 79),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u102 Z1776 102),(R (R Z7021 u64 64) u128 128),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2617 113),Z7819,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩,⟨⟨Z1101,Z5811,Z1101,Z1101⟩,⟨Z2041,Z7238,Z2041,Z2041⟩,Z2795,Z3864⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4554,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1338,Z6440,Z1338,Z1338⟩,⟨(R u43 Z2247 43),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u88 Z387 88),(R Z5124 u78 78),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1538,(R (R Z6882 u64 64) u128 128),Z1538,Z1538⟩,⟨(R Z2486 u128 128),(R (R Z7626 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3317⟩,⟨⟨(R u76 Z821 76),(R (R Z5301 u15 15) u79 79),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1858,(R Z7062 u16 16),Z1858,Z1858⟩,(R u84 Z2664 84),Z3686⟩,⟨⟨Z1131,Z6042,Z1131,Z1131⟩,⟨Z2069,Z7281,Z2069,Z2069⟩,(R Z2838 u87 87),(R (R Z3982 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4188 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u23 Z1170 23) u24 24),Z6148,(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7318 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u65 Z232 65),Z4720,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u27 Z1385 27),(R (R Z6600 u64 64) u128 128),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u109 Z2313 109),Z7454,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z466,(R Z5190 u78 78),Z466,Z466⟩,⟨(R (R Z1646 u16 16) u24 24),Z6935,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u49 Z2524 49),Z7755,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3417⟩,⟨⟨(R u84 Z924 84),Z5622,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u102 Z1970 102),Z7159,(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u113 Z2720 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4228 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R Z6264 u16 16),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2203,(R Z7351 u16 16),Z2203,Z2203⟩,Z2968⟩,⟨⟨(R u102 Z289 102),(R (R Z4782 u15 15) u79 79),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1493 93),(R Z6748 u16 16),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2330 45),Z7492,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 Z592 76),(R (R Z5243 u15 15) u79 79),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6988,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2557 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3557⟩,⟨⟨(R u88 (R u84 Z1032 84) 88),Z5770,(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨(R u102 Z1991 102),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u102 Z1991 102),(R u102 Z1991 102)⟩,(R u102 Z2770 102),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4250 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1320,Z6340,Z1320,Z1320⟩,⟨(R u107 Z2233 107),(R Z7371 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2994⟩,⟨⟨Z354,(R (R (R Z5060 u15 15) u78 78) u79 79),Z354,Z354⟩,⟨(R u93 Z1516 93),Z6809,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7600,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3211⟩,⟨⟨Z618,(R (R Z5282 u15 15) u79 79),Z618,Z618⟩,⟨(R u107 Z1815 107),(R (R Z7026 u64 64) u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2634,(R (R Z7831 u64 64) u128 128),Z2634,Z2634⟩,Z3632⟩,⟨⟨Z1105,Z5846,Z1105,Z1105⟩,⟨Z2047,Z7246,Z2047,Z2047⟩,(R u23 Z2807 23),Z3874⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4574,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1344,(R (R Z6530 u64 64) u128 128),Z1344,Z1344⟩,⟨(R u107 Z2270 107),Z7413,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3073 u64 64)⟩,⟨⟨Z392,(R Z5152 u78 78),Z392,Z392⟩,⟨(R u93 Z1547 93),Z6888,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2507 113),Z7688,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3328⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5305 u15 15) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,Z7073,Z1866,Z1866⟩,Z2671,Z3708⟩,⟨⟨(R u88 Z1135 88),Z6058,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u102 Z2078 102),(R (R Z7292 u64 64) u128 128),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2843,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4196 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6172 u16 16),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨Z247,(R Z4763 u78 78),Z247,Z247⟩,⟨(R u27 Z1420 27),(R (R Z6708 u64 64) u128 128),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2317 109),Z7459,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z483 u12 12),(R (R Z5213 u15 15) u79 79),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z6940,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3456⟩,⟨⟨(R u27 (R u23 Z954 23) 27),Z5639,(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨(R u102 Z1979 102),(R (R Z7166 u64 64) u128 128),(R u102 Z1979 102),(R u102 Z1979 102)⟩,Z2734,Z3793⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4234 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1308,(R Z6286 u16 16),Z1308,Z1308⟩,⟨(R u43 Z2212 43),(R Z7356 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2978⟩,⟨⟨(R u23 Z303 23),Z4859,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u93 Z1498 93),(R Z6768 u16 16),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2336 45),Z7534,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3189⟩,⟨⟨(R u76 Z602 76),(R (R Z5268 u15 15) u79 79),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1755,(R (R Z7000 u64 64) u128 128),Z1755,Z1755⟩,⟨(R u49 Z2579 49),Z7791,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3581⟩,⟨⟨(R u84 Z1039 84),Z5779,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u102 Z1995 102),Z7193,(R u102 Z1995 102),(R u102 Z1995 102)⟩,Z2775,Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4352,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1324,Z6372,Z1324,Z1324⟩,⟨(R u107 Z2237 107),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2998⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z5067 u15 15) u78 78) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1530,Z6850,Z1530,Z1530⟩,⟨(R Z2457 u16 16),(R (R Z7611 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3236 u64 64)⟩,⟨⟨Z688,(R (R Z5293 u15 15) u79 79),Z688,Z688⟩,⟨(R u107 Z1828 107),(R (R Z7036 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u20 20),Z7837,(R Z2650 u20 20),(R Z2650 u20 20)⟩,Z3639⟩,⟨⟨Z1115,Z5859,Z1115,Z1115⟩,⟨Z2055,Z7255,Z2055,Z2055⟩,Z2819,Z3878⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4584,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1351,(R (R Z6566 u64 64) u128 128),Z1351,Z1351⟩,⟨(R u107 Z2274 107),Z7419,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u88 Z396 88),(R Z5158 u78 78),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u93 Z1554 93),(R (R Z6916 u64 64) u128 128),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u113 Z2511 113),Z7703,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5309 u15 15) u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z7128,Z1884,Z1884⟩,Z2675,Z3715⟩,⟨⟨Z1139,Z6080,Z1139,Z1139⟩,⟨Z2082,(R Z7298 u16 16),Z2082,Z2082⟩,(R Z2863 u24 24),(R Z4132 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4168 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u23 Z1161 23),(R (R Z6100 u64 64) u128 128),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u102 Z2089 102),(R Z7307 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,Z2869⟩,⟨⟨(R u1 Z195 1),Z4694,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1356,Z6588,Z1356,Z1356⟩,⟨(R u45 Z2300 45),Z7442,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3102⟩,⟨⟨Z429,(R Z5177 u78 78),Z429,Z429⟩,⟨(R u27 (R u23 Z1577 23) 27),(R Z6922 u16 16),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2516 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3392⟩,⟨⟨(R Z905 u20 20),Z5499,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1889,Z7142,Z1889,Z1889⟩,(R u49 Z2694 49),Z3759⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4213 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1246 84) 88),(R Z6238 u16 16),(R u88 (R u84 Z1246 84) 88),(R u88 (R u84 Z1246 84) 88)⟩,⟨Z2177,(R Z7330 u16 16),Z2177,Z2177⟩,Z2947⟩,⟨⟨(R Z270 u38 38),(R (R Z4774 u15 15) u79 79),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,Z6724,Z1452,Z1452⟩,⟨(R u109 Z2323 109),Z7476,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u76 Z501 76),(R (R Z5219 u15 15) u79 79),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u88 Z1662 88),Z6960,(R u88 Z1662 88),(R u88 Z1662 88)⟩,⟨(R u113 Z2549 113),Z7776,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3493⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z5645,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u102 Z1984 102),(R Z7174 u16 16),(R u102 Z1984 102),(R u102 Z1984 102)⟩,(R Z2759 u38 38),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4239 u15 15) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1313,Z6314,Z1313,Z1313⟩,⟨(R u43 Z2225 43),(R Z7363 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2986⟩,⟨⟨(R (R Z347 u79 79) u87 87),Z4871,(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u93 Z1506 93),(R Z6774 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),Z7579,(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3203⟩,⟨⟨(R u76 Z608 76),(R (R Z5274 u15 15) u79 79),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1772,(R (R Z7008 u64 64) u128 128),Z1772,Z1772⟩,⟨(R u113 Z2613 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3614⟩,⟨⟨(R Z1091 u87 87),Z5805,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2020,Z7217,Z2020,Z2020⟩,(R u102 Z2780 102),Z3861⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4452,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1333,Z6420,Z1333,Z1333⟩,⟨(R u43 Z2243 43),(R Z7393 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z5072 u15 15) u78 78) u79 79),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1535,(R (R Z6873 u64 64) u128 128),Z1535,Z1535⟩,⟨Z2483,Z7620,Z2483,Z2483⟩,(R Z3261 u128 128)⟩,⟨⟨Z696,(R (R Z5298 u15 15) u79 79),Z696,Z696⟩,⟨Z1850,(R Z7055 u16 16),Z1850,Z1850⟩,⟨Z2659,(R (R Z7850 u64 64) u128 128),Z2659,Z2659⟩,Z3682⟩,⟨⟨Z1126,Z5869,Z1126,Z1126⟩,⟨Z2066,(R (R Z7264 u64 64) u128 128),Z2066,Z2066⟩,(R Z2835 u87 87),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4176 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1166 23),Z6116,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2094,(R Z7314 u16 16),Z2094,Z2094⟩,(R u88 Z2879 88)⟩,⟨⟨(R u65 Z226 65),Z4706,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1365 27),(R (R Z6597 u64 64) u128 128),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u45 Z2310 45),Z7449,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z455,(R Z5183 u78 78),Z455,Z455⟩,⟨(R u93 Z1602 93),(R Z6928 u16 16),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u113 Z2520 113),Z7739,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3403⟩,⟨⟨(R u84 Z920 84),Z5612,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u109 (R u102 Z1925 102) 109),Z7152,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,(R u113 Z2714 113),Z3763⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4218 u15 15) u79 79),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u27 Z1257 27),(R Z6256 u16 16),(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨Z2200,(R Z7347 u16 16),Z2200,Z2200⟩,Z2962⟩,⟨⟨(R u102 Z277 102),(R (R Z4779 u15 15) u79 79),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u84 (R u76 Z1456 76) 84),Z6739,(R u84 (R u76 Z1456 76) 84),(R u84 (R u76 Z1456 76) 84)⟩,⟨(R u109 Z2327 109),(R (R Z7485 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3178⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z5238 u15 15) u79 79),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6967,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2554 113),Z7782,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3536⟩,⟨⟨(R u84 Z1029 84),Z5756,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u102 Z1988 102),(R Z7179 u16 16),(R u102 Z1988 102),(R u102 Z1988 102)⟩,Z2764,Z3826⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4246 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1317,Z6328,Z1317,Z1317⟩,⟨(R u107 Z2229 107),(R Z7367 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2990⟩,⟨⟨(R (R Z351 u79 79) u87 87),Z4896,(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨(R u93 Z1513 93),Z6784,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7596 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u76 Z615 76),(R (R Z5279 u15 15) u79 79),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1781,Z7022,Z1781,Z1781⟩,⟨Z2626,Z7821,Z2626,Z2626⟩,Z3618⟩,⟨⟨Z1102,Z5839,Z1102,Z1102⟩,⟨Z2043,Z7239,Z2043,Z2043⟩,(R u23 Z2796 23),Z3866⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z4568,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1341,(R (R Z6446 u64 64) u128 128),Z1341,Z1341⟩,⟨(R u43 Z2248 43),Z7402,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u107 Z3042 107)⟩,⟨⟨Z388,(R Z5125 u78 78),Z388,Z388⟩,⟨Z1539,(R (R Z6883 u64 64) u128 128),Z1539,Z1539⟩,⟨(R u49 Z2490 49),(R (R Z7629 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3324⟩,⟨⟨(R u76 Z822 76),(R (R Z5302 u15 15) u79 79),(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1860,(R Z7064 u16 16),Z1860,Z1860⟩,Z2665,Z3688⟩,⟨⟨(R u88 Z1132 88),Z6044,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z2072 u38 38),(R (R Z7282 u64 64) u128 128),(R Z2072 u38 38),(R Z2072 u38 38)⟩,(R Z2839 u87 87),(R (R Z3984 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4193 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u23 Z1173 23) u24 24),Z6156,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2893⟩,⟨⟨(R u65 Z237 65),Z4724,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,Z6620,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7455,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z477,(R Z5192 u78 78),Z477,Z477⟩,⟨(R (R Z1647 u24 24) u64 64),Z6936,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u49 Z2525 49),Z7757,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3452⟩,⟨⟨Z934,Z5623,Z934,Z934⟩,⟨(R u102 Z1972 102),Z7160,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2725 113),Z3771⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4230 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R Z6266 u16 16),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2204,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2204,Z2204⟩,Z2973⟩,⟨⟨(R u102 Z292 102),(R (R Z4783 u15 15) u79 79),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1494 93),(R Z6764 u16 16),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),(R (R Z7500 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 Z593 76),(R (R Z5244 u15 15) u79 79),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1731,(R (R Z6991 u64 64) u128 128),Z1731,Z1731⟩,⟨(R u113 Z2558 113),Z7787,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3564⟩,⟨⟨(R u88 (R u84 Z1033 84) 88),Z5773,(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨(R u102 Z1992 102),Z7189,(R u102 Z1992 102),(R u102 Z1992 102)⟩,Z2771,Z3830⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4251 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,(R (R Z6346 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u107 Z2234 107),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2995⟩,⟨⟨Z357,(R (R (R Z5063 u15 15) u78 78) u79 79),Z357,Z357⟩,⟨(R u93 Z1517 93),Z6812,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7601,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u45 Z625 45),(R (R Z5283 u15 15) u79 79),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u107 Z1818 107),(R (R Z7030 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2639,Z7833,Z2639,Z2639⟩,Z3633⟩,⟨⟨Z1112,Z5852,Z1112,Z1112⟩,⟨Z2048,(R (R Z7247 u64 64) u128 128),Z2048,Z2048⟩,Z2815,Z3875⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4575,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1345,(R (R Z6532 u64 64) u128 128),Z1345,Z1345⟩,⟨(R u107 Z2271 107),Z7414,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u88 Z393 88),(R Z5154 u78 78),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u93 Z1549 93),Z6892,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2508 113),Z7693,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5306 u15 15) u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1876,(R (R Z7081 u64 64) u128 128),Z1876,Z1876⟩,(R u84 Z2672 84),Z3710⟩,⟨⟨(R u88 Z1136 88),Z6068,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u102 Z2079 102),(R Z7293 u16 16),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z2846,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4201 u15 15) u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1241 88),(R (R Z6230 u64 64) u128 128),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7325 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨Z249,(R Z4764 u78 78),Z249,Z249⟩,⟨Z1426,(R (R Z6710 u64 64) u128 128),Z1426,Z1426⟩,⟨(R u109 Z2319 109),(R (R Z7460 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u76 Z488 76),(R (R Z5215 u15 15) u79 79),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z6942,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2529 49),Z7769,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3458⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5640,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u102 Z1980 102),(R (R Z7169 u64 64) u128 128),(R u102 Z1980 102),(R u102 Z1980 102)⟩,Z2736,Z3794⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4235 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1309,(R Z6288 u16 16),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R Z7357 u16 16),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2979⟩,⟨⟨(R u23 Z306 23),Z4861,(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u93 Z1500 93),(R Z6769 u16 16),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u45 Z2339 45),(R (R Z7538 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3191⟩,⟨⟨(R u76 Z603 76),(R (R Z5270 u15 15) u79 79),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R Z1756 u38 38),Z7002,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2588 49),(R (R Z7793 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3582⟩,⟨⟨Z1042,Z5783,Z1042,Z1042⟩,⟨Z1996,Z7198,Z1996,Z1996⟩,(R u102 Z2776 102),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4356,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1325,Z6386,Z1325,Z1325⟩,⟨(R u107 Z2238 107),(R Z7384 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2999⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R (R Z5068 u15 15) u78 78) u79 79),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1531,Z6851,Z1531,Z1531⟩,⟨(R (R Z2458 u16 16) u64 64),Z7612,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3252⟩,⟨⟨(R Z692 u16 16),(R (R Z5294 u15 15) u79 79),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u107 Z1830 107),Z7047,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u20 20),(R (R Z7839 u64 64) u128 128),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3641⟩,⟨⟨(R u88 Z1122 88),Z5860,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2056,(R (R Z7256 u64 64) u128 128),Z2056,Z2056⟩,Z2821,Z3880⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4676,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1352,(R (R Z6568 u64 64) u128 128),Z1352,Z1352⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z7422 u64 64) u128 128),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3092⟩,⟨⟨(R u88 Z398 88),(R Z5160 u78 78),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1558,(R Z6917 u16 16),Z1558,Z1558⟩,⟨(R u113 Z2512 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3359⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5310 u15 15) u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,(R (R Z7136 u64 64) u128 128),Z1885,Z1885⟩,(R u49 Z2682 49),Z3719⟩,⟨⟨Z1140,Z6086,Z1140,Z1140⟩,⟨Z2084,(R Z7300 u16 16),Z2084,Z2084⟩,(R (R Z2864 u24 24) u64 64),(R Z4150 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25638 ok25638)
