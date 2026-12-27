import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s32299 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3358995) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 7822257240352062128152) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 114354779979824) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 747687708834709540) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 92919001325703) (lf 3473749) (lf 92919001325703) (lf 92919001325703)) (node (lf 129205167038635) (lf 123155906297886) (lf 129205167038635) (lf 129205167038635)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388457) (lf 7674647265562168016932) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619585683) (lf 123157516910646) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858317001) (lf 104464342564876) (lf 114912858317001) (lf 114912858317001)) (node (lf 17114718443) (lf 936853181466918960) (lf 17114718443) (lf 17114718443))) (node (node (lf 119307280490633) (lf 8855193839290336739344) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 116561923440716) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023635) (lf 738678309348737038) (lf 2023635) (lf 2023635)) (node (lf 2056379) (lf 9003056057440805912656) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 113259898847256) (lf 15503532199) (lf 15503532199)) (node (lf 7822338331541218279556) (lf 1062965523690389572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1062942981286101034) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 9371810772940340330536) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 1044909887320358920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 8560226089090658467876) (lf 16040960235) (lf 16040960235))) (node (node (lf 114909770817673) (lf 954870335869190202) (lf 114909770817673) (lf 114909770817673)) (node (lf 3422855189) (lf 112162668904506) (lf 3422855189) (lf 3422855189)) (node (lf 132506252353737) (lf 1071946878649925644) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129722499121) (lf 1099008059235991600) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671579275) (lf 102264245534736) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244511) (lf 1004392885984198664) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 140747018207246) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902529118))) (node (node (node (lf 11074183301) (lf 3244337) (lf 11074183301) (lf 11074183301)) (node (lf 2751782921) (lf 8264916051025648255006) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 720654014831771656) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 134151156957244) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819194023) (lf 100067101294636) (lf 12819194023) (lf 12819194023)) (node (lf 100949364644900102929432590) (lf 1153025967338799112) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 1153035864956862502) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182981044251920580612) (lf 13691805772) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7986470967) (lf 8265060184905422045248) (lf 7986470967) (lf 7986470967)) (node (lf 1744981) (lf 114354578391052) (lf 1744981) (lf 1744981)) (node (lf 1153054011731837160) (lf 936853181466918972) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10551960982613777367054) (lf 112159850332176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 129756532932620) (lf 140200686117047) (lf 140200686117047)) (node (lf 1826971) (lf 801728704534691860) (lf 1826971) (lf 1826971)) (lf 9408965512754617893054))) (node (node (node (lf 11208417415) (lf 3342661) (lf 11208417415) (lf 11208417415)) (node (lf 128104447385737) (lf 7822284265248361283614) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 87970057420808) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 765702099828031524) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731956875) (lf 10939924496) (lf 9731956875) (lf 9731956875)) (node (lf 26941055115281) (lf 131952938975276) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412361) (lf 936826793187459084) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574799) (lf 1098971775351881770) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671562903) (lf 83572547584016) (lf 10671562903) (lf 10671562903)) (node (lf 3691323417) (lf 139650862661696) (lf 3691323417) (lf 3691323417)) (node (lf 729159) (lf 17180360716) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 1071984262045827132) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12953329817) (lf 6862945483724127797272) (lf 12953329817) (lf 12953329817)) (node (lf 4362592317) (lf 950352991003951142) (lf 4362592317) (lf 4362592317)) (node (lf 1827023) (lf 936830091722620948) (lf 1827023) (lf 1827023)) (lf 3293443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 7822284261949826400280) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 129749620514876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 90170691387428) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 3318163) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 139648580960286) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 747672308961034248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 882795691481989156) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 44531361898505) (lf 954870334929666092) (lf 44531361898505) (lf 44531361898505)) (node (lf 837769598262853778) (lf 7379562422871689527354) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 123709085573321) (lf 130852622024716) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040911055) (lf 1062957271447273520) (lf 16040911055) (lf 16040911055))) (node (node (lf 972865490711134356) (lf 7379472327789397770256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 855786745484361882) (lf 139651667968076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826967) (lf 936836692953399310) (lf 1826967) (lf 1826967)) (node (lf 16846315707) (lf 8781713156148537688168) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 12282290311) (lf 123155503644696) (lf 12282290311) (lf 12282290311)) (node (lf 1630279) (lf 639585914816921608) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 114359947362352) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 59926672416781) (lf 109962437656616) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886871749) (lf 801715504489578504) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846282987) (lf 1153035864822644772) (lf 16846282987) (lf 16846282987))) (node (node (lf 936836693155233928) (lf 12482797626) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 958525) (lf 113262180548666) (lf 958525) (lf 958525)) (node (lf 8855446076609906966728) (lf 93461709930508) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 13577312605488242360368) (lf 855781789896507442) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10805797013) (lf 8265006115321614434320) (lf 10805797013) (lf 10805797013)) (node (lf 69823350956063) (lf 116007604027400) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 1062927584633257998) (lf 15101272217) (lf 15101272217)) (lf 115457101795695841518534718))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 7822239229252087496734) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 639585917903945736) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 140750643003460) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16040583339) (lf 7600959372857044434988) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967695) (lf 8707800026287440527368) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 936842186350526506) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876933) (lf 14228676692) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 8265069192104676802624) (lf 105015642742935) (lf 105015642742935)) (node (lf 102762974726248130400632852) (lf 134148203610124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011597586640) (lf 140750239547452) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 105014166282383) (lf 116557896908816) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325111) (lf 122606956314666) (lf 12819325111) (lf 12819325111)) (node (lf 2056395) (lf 6567779561946705330196) (lf 2056395) (lf 2056395)) (lf 141304358904033))) (node (node (node (lf 13745036271623) (lf 3457353) (lf 13745036271623) (lf 13745036271623)) (node (lf 127554691580040) (lf 9371810767442782191646) (lf 127554691580040) (lf 127554691580040)) (node (lf 128107668971721) (lf 882793497022201864) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 1153014974101405732) (lf 16577781927) (lf 16577781927))) (node (node (lf 113809185431687) (lf 878296495538143256) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695672337) (lf 8264979114614571089974) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412305) (lf 765693303332175884) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503521126143666995278) (lf 97860561813552) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159251) (lf 7084261372214724771856) (lf 12282159251) (lf 12282159251)) (node (lf 4362412057) (lf 112163608428616) (lf 4362412057) (lf 4362412057)) (node (lf 778311) (lf 1062957271447273484) (lf 778311) (lf 778311)) (node (lf 17114783987) (lf 140753326932028) (lf 17114783987) (lf 17114783987))) (node (node (lf 15101075617) (lf 9371702677753190219800) (lf 15101075617) (lf 15101075617)) (node (lf 1441187619047702576) (lf 116009885630506) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 801722101559345172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 7527172385566955733016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 125907840344261) (lf 17180549180) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 1098968479770247204) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3473761) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162629) (lf 765686706665242632) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080992018976014504) (lf 1098968476816998436) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 44533509398541) (lf 13087637548) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273685835922) (lf 8855301948771138011194) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573265) (lf 765702099425329164) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946281) (lf 1062963868517138480) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 8264916043329066860560) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 131955220676686) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9076798002143725928598) (lf 7674584203072756809742) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846332141))) (node (node (node (lf 1409392645) (lf 3195179) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 7084306415907579953182) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 765686706262343688) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 134151156957232) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3342701) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 8855364989270316662824) (lf 59927477723149) (lf 59927477723149)) (node (lf 129756332400842) (lf 882780298319200264) (lf 129756332400842) (lf 129756332400842)) (node (lf 1941613) (lf 1044926379994775590) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 10134659219) (lf 10134659219)) (node (lf 4093943829) (lf 9371954898024021098554) (lf 4093943829) (lf 4093943829)) (node (lf 8855446076609906933904) (lf 1044928579017981964) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107217) (lf 140749434224690) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1261716) (lf 7600959357463881646096) (lf 1261716) (lf 1261716)) (node (lf 69823216672799) (lf 116009885581324) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007709) (lf 8781532962685419290638) (lf 1007709) (lf 1007709)) (lf 141304358953151))) (node (node (node (lf 2617434119) (lf 3375425) (lf 2617434119) (lf 2617434119)) (node (lf 57727112224777) (lf 7084387480700872769566) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 9002650693891923230728) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 1062977066146562152) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204103) (lf 3473791) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040386703) (lf 8265060173910305767468) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125297806) (lf 1153049057083326472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16175177901) (lf 140748897255466) (lf 16175177901) (lf 16175177901))) (node (node (lf 954846693886673028) (lf 1144046257687216240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1107989974220161174) (lf 8265096213702441074752) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 119311307415701) (lf 140749434142732) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846348531) (lf 1071964470836232252) (lf 16846348531) (lf 16846348531))) (node (node (lf 8191210140077751713934) (lf 139647641436176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 122609506451536) (lf 17114325179) (lf 17114325179)) (node (lf 6510321749) (lf 9002749779680795328532) (lf 6510321749) (lf 6510321749)) (lf 17248821441))) (node (node (node (lf 40134926082057) (lf 3457357) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 112160789856286) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560226109437932765320) (lf 1071944681372106760) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 936838887815643172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955787) (lf 774708756708950046) (lf 113810124955787) (lf 113810124955787)) (node (lf 62126769446929) (lf 8265006136212335362102) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388905489) (lf 936830091722391564) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507192090831) (lf 104457765879856) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6715326495144419672198) (lf 8264852992934283558928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064487979) (lf 116561655005256) (lf 33539064487979) (lf 33539064487979)) (node (lf 974871) (lf 1071971067906097164) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 8560226103384309628990) (lf 16577781943) (lf 16577781943))) (node (node (lf 303139) (lf 94568200896536) (lf 303139) (lf 303139)) (node (lf 140750441922720) (lf 122606955495466) (lf 140750441922720) (lf 140750441922720)) (node (lf 1585320401457315920) (lf 855765297222090772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3195149)))) (node (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 7600977376260437671960) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125907571875973) (lf 950373883335802942) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 801734202898137130) (lf 1892547) (lf 1892547))) (node (node (lf 110512261243017) (lf 3162467) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538124898317) (lf 7379562412976084877352) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 74770817613832) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255299691) (lf 1153025969217847332) (lf 8255299691) (lf 8255299691))) (node (node (lf 10035389090457605734408) (lf 878307492667850806) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 958515) (lf 8265042167208377647162) (lf 958515) (lf 958515)) (node (lf 114912724066449) (lf 882795691481792524) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913457) (lf 1062977062656868400) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1269907) (lf 8264961079325340647440) (lf 1269907) (lf 1269907)) (node (lf 4094124077) (lf 139652204838996) (lf 4094124077) (lf 4094124077)) (node (lf 5973385241) (lf 855761998687109134) (lf 5973385241) (lf 5973385241)) (lf 16779215084))) (node (node (node (lf 4630814725) (lf 3326251) (lf 4630814725) (lf 4630814725)) (node (lf 57727112241189) (lf 9371702681051725103134) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 882780298318807048) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 1098976176351641650) (lf 7852564549) (lf 7852564549))) (node (node (lf 909820593553129611) (lf 3375473) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 129753983303844) (lf 123156577386536) (lf 129753983303844) (lf 129753983303844)) (node (lf 61028331806735) (lf 1071931485487333384) (lf 61028331806735) (lf 61028331806735)) (node (lf 13429720636300764741676) (lf 1062940778772791334) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 7527172407557188288576) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 97859890708492) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 1153049059901898802) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 34636696838159) (lf 9371846788543219826704) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575611) (lf 14160461836) (lf 12953575611) (lf 12953575611)) (node (lf 1007643) (lf 1153035863346249742) (lf 1007643) (lf 1007643)) (lf 9445881521099734106334))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 8855274911780210950174) (lf 7046766601) (lf 7046766601)) (node (lf 128106595147973) (lf 7674512142180183867400) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 7231871364596804927524) (lf 7047274535) (lf 7047274535))) (node (node (lf 9961376916589078724614) (lf 878307490117713936) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130853293572238) (lf 113261241024556) (lf 130853293572238) (lf 130853293572238)) (node (lf 44535523156041) (lf 747675606019325964) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307497500845) (lf 882798990016872490) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563219) (lf 17046683715) (lf 2080563219) (lf 2080563219)) (node (lf 532535) (lf 123158187999296) (lf 532535) (lf 532535)) (node (lf 972894631594852500) (lf 127550328635404) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2007157) (lf 1071971067906097212) (lf 2007157) (lf 2007157))) (node (node (lf 15100813471) (lf 7526983234382605828120) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833759) (lf 122606552743972) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 765693304540315668) (lf 778319) (lf 778319)) (lf 3187075))) (node (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550774955) (lf 113260301500446) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 738665108900970504) (lf 1663051) (lf 1663051)) (node (lf 13282160193960214593576) (lf 1098968476816900132) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13892706439) (lf 10603487262) (lf 13892706439) (lf 13892706439)) (node (lf 11216124835161333661712) (lf 8265060179407863906358) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192777) (lf 91270202834956) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 129749620326448) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520954929301) (lf 7379454313390888255504) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638576050203) (lf 139651399532616) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777863) (lf 140753058463756) (lf 1777863) (lf 1777863)) (node (lf 8255266875) (lf 8781587035567761784900) (lf 8255266875) (lf 8255266875))) (node (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 1071972721200316458) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 140747420958740) (lf 141302345375905) (lf 141302345375905)) (lf 3162383))))) (node (node (node (node (node (lf 90117) (lf 3391763) (lf 90117) (lf 90117)) (node (lf 3020234789) (lf 102264782405656) (lf 3020234789) (lf 3020234789)) (node (lf 46734412161093) (lf 129756532932656) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 765702107344224292) (lf 843877) (lf 843877))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 9371954882630858309662) (lf 12550758539) (lf 12550758539)) (node (lf 15772278987) (lf 8781388844198808289288) (lf 15772278987) (lf 15772278987)) (node (lf 128108474212521) (lf 9002812838871671652388) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 26939175854093) (lf 819749701120606252) (lf 26939175854093) (lf 26939175854093)) (node (lf 133603213631667) (lf 9371954895824997842998) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573325) (lf 114359947362316) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 140750239547440) (lf 16040943823) (lf 16040943823))) (node (node (lf 119307817394313) (lf 92368640737296) (lf 119307817394313) (lf 119307817394313)) (node (lf 138001528610987) (lf 8855446073854818779212) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728663) (lf 87970460073998) (lf 1728663) (lf 1728663)) (node (lf 17114816755) (lf 1153049061915164752) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 100616656707719) (lf 9371873814539030609944) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 140751649931332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 10737909808) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3228009) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926672416805) (lf 7527172394363048755240) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114897932) (lf 1062924286098276360) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846266603) (lf 8707800041680603316260) (lf 16846266603) (lf 16846266603))) (node (node (lf 87970662170760) (lf 1008913531397734458) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852154917) (lf 9371864826031473524794) (lf 7852154917) (lf 7852154917)) (node (lf 123709085524113) (lf 1098968476816801804) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129454063665) (lf 140753326932016) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12550660251) (lf 9371783738148436525072) (lf 12550660251) (lf 12550660251)) (node (lf 69823350956091) (lf 1004393985495842824) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 1153019370671587342) (lf 14564368585) (lf 14564368585)) (lf 14093884496544902398014))) (node (node (node (lf 13221666949) (lf 3309873) (lf 13221666949) (lf 13221666949)) (node (lf 7046766631) (lf 94568603549726) (lf 7046766631) (lf 7046766631)) (node (lf 57729259986953) (lf 6051171642093026263048) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241477) (lf 17181179964) (lf 15638241477) (lf 15638241477))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 102266124582956) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644899552838074382) (lf 7674728314962298044424) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726093) (lf 801734195516145706) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268876947) (lf 13826023502) (lf 10268876947) (lf 10268876947)) (node (lf 105015642841255) (lf 112163071557696) (lf 105015642841255) (lf 105015642841255)) (node (lf 64327135043605) (lf 127550328537100) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 1044939574134423612) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86441664369572064459407374) (lf 8265069165716397735952) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 17181696012) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 87970862825492) (lf 1728715) (lf 1728715)) (lf 17249067249))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 92919873962120) (lf 8265006123018195828766) (lf 92919873962120) (lf 92919873962120)) (node (lf 128107668906181) (lf 801728703729385480) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257831) (lf 6567806592340562624548) (lf 15638257831) (lf 15638257831))) (node (node (lf 113809185431691) (lf 9664225296) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695672361) (lf 9372026947921477763116) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434569) (lf 1071934784021839884) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438324303) (lf 140748897353770) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268893319) (lf 6198817656675055681552) (lf 10268893319) (lf 10268893319)) (node (lf 532521) (lf 7600977402648716738632) (lf 532521) (lf 532521)) (node (lf 974937) (lf 936853181466918924) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 140753058463804) (lf 2023543) (lf 2023543))) (node (node (lf 15100813465) (lf 7527028270378879615000) (lf 15100813465) (lf 15100813465)) (node (lf 35738356260913) (lf 122606686961702) (lf 35738356260913) (lf 35738356260913)) (node (lf 2089183) (lf 1062930883168043028) (lf 2089183) (lf 2089183)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 774711505958748292) (lf 8265006119719660945432) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681115941660810297348) (lf 129756532932668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 882795697656070180) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3375457) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 7527046293573482151976) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 7674593206973476683784) (lf 1679437) (lf 1679437)) (node (lf 8855486620552901755048) (lf 936838887815741476) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 44533509398543) (lf 1008900885470511148) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376620322978) (lf 7527136375461634375738) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 132505178595529) (lf 134151156957196) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114718415) (lf 1098986069003108400) (lf 17114718415) (lf 17114718415))) (node (node (lf 972861642219094152) (lf 7527046280379342618640) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1126004372998078634) (lf 116562057658446) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023623) (lf 6125057700878335901710) (lf 2023623) (lf 2023623)) (node (lf 16846250171) (lf 1153051262549065832) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 15503646887) (lf 131951596797976) (lf 15503646887) (lf 15503646887)) (node (lf 5302198343) (lf 666607512983797768) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 127554087092272) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3195245) (lf 2885787659) (lf 2885787659)) (node (lf 33538124849165) (lf 8265060171711282511912) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323589) (lf 7674647250169005228040) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943819) (lf 1153055656032239652) (lf 16040943819) (lf 16040943819))) (node (node (lf 114359947894920) (lf 13087752250) (lf 114359947894920) (lf 114359947894920)) (node (lf 303125) (lf 116560715481146) (lf 303125) (lf 303125)) (node (lf 8265082710607389065360) (lf 801734195516096524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577312604388730732592) (lf 936846584397135922) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10738679956) (lf 105562780467216) (lf 10738679956) (lf 10738679956)) (node (lf 34638576148511) (lf 122604673794056) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 140747018305550) (lf 14564270233) (lf 14564270233)) (lf 141304358985975))) (node (node (node (lf 1006706695) (lf 3244351) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 8264961087021922041886) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 7010402333927667777544) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676901) (lf 1044949473497514064) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270329483268) (lf 3359103) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040419471) (lf 8265042159511796252716) (lf 16040419471) (lf 16040419471)) (node (lf 131405532717199) (lf 8781587002582412951560) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 1044928579018031146) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295441557) (lf 15033720928) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322663) (lf 8855365002464456196160) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974708232082422267924) (lf 17180262412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1990771) (lf 936856480001851452) (lf 1990771) (lf 1990771))) (node (node (lf 8191075032088930599054) (lf 8855446040869469945872) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105015911309471) (lf 14161281072) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 738671706776043540) (lf 1663131) (lf 1663131)) (lf 141304358904001))) (node (node (node (lf 22541666230281) (lf 3490121) (lf 22541666230281) (lf 22541666230281)) (node (lf 127554691563656) (lf 109961766567966) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107132035209) (lf 936836692550746120) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 90163980402724) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671497359) (lf 900827138058944536) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 102266795671606) (lf 35737416572945) (lf 35737416572945)) (node (lf 62127843434513) (lf 81367081844748) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541573198) (lf 936846584397054000) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671546503) (lf 7379409277394614468624) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 8265069196502723313736) (lf 1531963) (lf 1531963)) (node (lf 778263) (lf 140750642249740) (lf 778263) (lf 778263)) (node (lf 16577880247) (lf 140753461166140) (lf 16577880247) (lf 16577880247))) (node (node (lf 123705863905425) (lf 6715389545532692463640) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744801) (lf 122606955397162) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600517712) (lf 7010564470111323176980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3473695) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7600959361861928157208) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713432342661) (lf 17181597756) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 91270202916902) (lf 1876131) (lf 1876131))) (node (node (lf 92919001391241) (lf 3490145) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538124898341) (lf 7084387486198430908456) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388872717) (lf 765686707470549000) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 140748494700580) (lf 7449976939) (lf 7449976939))) (node (node (lf 44533509398537) (lf 1144008874291871788) (lf 44533509398537) (lf 44533509398537)) (node (lf 499763) (lf 105565599039546) (lf 499763) (lf 499763)) (node (lf 132505178595473) (lf 90163174998028) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946257) (lf 1071971067906097200) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080595987) (lf 8855211853688846254096) (lf 2080595987) (lf 2080595987)) (node (lf 9224227823600260169882) (lf 139651802185806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1777753) (lf 8781388847497343172622) (lf 1777753) (lf 1777753)) (lf 17248985325))) (node (node (node (lf 2483134469) (lf 3244331) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7822176178857304195102) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 74770012012552) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 17181179952) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3162479) (lf 13624270987) (lf 13624270987)) (node (lf 90671650296583557193433100) (lf 113260972589096) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 129756131049668) (lf 936823494652952584) (lf 129756131049668) (lf 129756131049668)) (node (lf 62129722466349) (lf 140748628820006) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403094675) (lf 12885426211) (lf 10403094675) (lf 10403094675)) (node (lf 7852236837) (lf 131953878499386) (lf 7852236837) (lf 7852236837)) (node (lf 8855446076609772716176) (lf 1062942977795899404) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419363561) (lf 9002866889763781591090) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1310868) (lf 8265042144118633463824) (lf 1310868) (lf 1310868)) (node (lf 11732417495893935570974) (lf 122606955347980) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 761883) (lf 1153029266276384782) (lf 761883) (lf 761883)) (lf 141304358887615))) (node (node (node (lf 9597689991) (lf 3506497) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 7379535385880762466334) (lf 3288670217) (lf 3288670217)) (node (lf 99135754527527676485877768) (lf 1152999579059339272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9003074085041038983332) (lf 1071984265401319528) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 3506559) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583311) (lf 8855355984270085161004) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092566125265038) (lf 1153051256106614792) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 801734196187250730) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1237015) (lf 1144046259834699888) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 8855392024062220468288) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771093) (lf 104457765879820) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880243) (lf 140750642249788) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805829785) (lf 6346391613663047041048) (lf 10805829785) (lf 10805829785)) (node (lf 140200551866527) (lf 1004393987374891044) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 1153011674492731412) (lf 6510321741) (lf 6510321741)) (lf 141303419248833))) (node (node (node (lf 79790579942186610048679940) (lf 3359055) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736873683535806474) (lf 9371864810638310735902) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8560262138234951729288) (lf 1098966279136378888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040680) (lf 1044925280483147812) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13892706443) (lf 878296495940796446) (lf 13892706443) (lf 13892706443)) (node (lf 11215908654132547092496) (lf 105565330604086) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 62128917192781) (lf 1062930883167813644) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 107756703416368) (lf 16175194347) (lf 16175194347))) (node (node (lf 1253401) (lf 86871082516496) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 8855446071655795523656) (lf 67624059232299) (lf 67624059232299)) (node (lf 103367511432038938879508502) (lf 1098992666072973324) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1144050111280365750) (lf 1153035866567475262) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 319523) (lf 9371720692151699734552) (lf 319523) (lf 319523)) (node (lf 140750441922720) (lf 950367284923760682) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345441489) (lf 936830091722719252) (lf 141302345441489) (lf 141302345441489)) (lf 3244301)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 8265060162915189489688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1004417078864248894) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 93469226270762) (lf 1892515) (lf 1892515))) (node (node (lf 6198790635083801870468) (lf 3228003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59927477723179) (lf 8265006128515753967656) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947140) (lf 855758700152225800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960491) (lf 7674728330355460833316) (lf 7449960491) (lf 7449960491))) (node (node (lf 88520417992841) (lf 12215148598) (lf 88520417992841) (lf 88520417992841)) (node (lf 4094058533) (lf 8855337977568157040698) (lf 4094058533) (lf 4094058533)) (node (lf 132506252353741) (lf 936838887815544844) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 1071984262045827120) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1269899) (lf 100065222246416) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 131956428636256) (lf 4362575917) (lf 4362575917)) (node (lf 6510288969) (lf 882783596853985294) (lf 6510288969) (lf 6510288969)) (lf 17181868268))) (node (node (node (lf 10000343173) (lf 3391789) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 6715389548831227346974) (lf 3288670247) (lf 3288670247)) (node (lf 15503777927) (lf 936823494652559368) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 104464342564924) (lf 7852564517) (lf 7852564517))) (node (node (lf 42332338626571) (lf 3457393) (lf 42332338626571) (lf 42332338626571)) (node (lf 15839109290) (lf 131952670539816) (lf 15839109290) (lf 15839109290)) (node (lf 100949364644900102929465414) (lf 1098953083654209544) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429734148748914294828) (lf 1098969576328626214) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 1677893651) (lf 954873085252239432) (lf 1677893651) (lf 1677893651)) (node (lf 3691405351) (lf 8265042170506912530496) (lf 3691405351) (lf 3691405351)) (node (lf 1728707) (lf 4026925068) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 1153052358436831282) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10551960965571011592206) (lf 7600977371862391160848) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140200686117051) (lf 14965768204) (lf 140200686117051) (lf 140200686117051)) (node (lf 104576584825608356753915930) (lf 8781695092272004923406) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445881521099733975230))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 738678308946083848) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927719) (lf 7674593222366639472676) (lf 7449927719) (lf 7449927719))) (node (node (lf 9961593089371192508422) (lf 918841536031588368) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130854635782286) (lf 8265096202707324796972) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750412365) (lf 78068546912268) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906480301) (lf 936842186350624810) (lf 15906480301) (lf 15906480301))) (node (node (lf 2080563207) (lf 17047249022) (lf 2080563207) (lf 2080563207)) (node (lf 450601) (lf 9371954901322555981888) (lf 450601) (lf 450601)) (node (lf 1098997070630109332) (lf 129749620326412) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 7852564565) (lf 1098992666072973372) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954585) (lf 8264852997332330070040) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114325151) (lf 116009483075620) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 9002776801278559600660) (lf 1040479) (lf 1040479)) (lf 3195139))) (node (node (node (lf 84122371432583) (lf 3539279) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 8265096195010743402526) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 738665109706276872) (lf 5302231115) (lf 5302231115)) (node (lf 132506789404873) (lf 140748494602276) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892837519) (lf 10940039198) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333628944) (lf 112162400469046) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 53331750363153) (lf 93469226123276) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 130849266171952) (lf 17114734831) (lf 17114734831))) (node (node (lf 88520954929289) (lf 7527028265980833103888) (lf 88520954929289) (lf 88520954929289)) (node (lf 94905178124558541550665754) (lf 8265069198701746569292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023641) (lf 1099008059235991564) (lf 2023641) (lf 2023641)) (node (lf 2089211) (lf 1153035866970128452) (lf 2089211) (lf 2089211))) (node (node (lf 1368227) (lf 100065759117336) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 140752455024682) (lf 1614019) (lf 1614019)) (node (lf 1153045214564909264) (lf 1153025968144105492) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293455))))) (node (node (node (node (node (lf 90119) (lf 3178773) (lf 90119) (lf 90119)) (node (lf 88255274378863047984037892) (lf 9371783742546483036184) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 55530505183301) (lf 140751649783858) (lf 55530505183301) (lf 55530505183301)) (node (lf 876645) (lf 90170691289124) (lf 876645) (lf 876645))) (node (node (lf 110512261111943) (lf 3359067) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115115) (lf 131951999451166) (lf 15772115115) (lf 15772115115)) (node (lf 13893197963) (lf 1153011673687425032) (lf 13893197963) (lf 13893197963)) (node (lf 132506789159081) (lf 1153019372147982372) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 44531361898509) (lf 837764099630121004) (lf 44531361898509) (lf 44531361898509)) (node (lf 133602945163411) (lf 131953610063926) (lf 133602945163411) (lf 133602945163411)) (node (lf 132505178595533) (lf 127554087092236) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 936856480001851440) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 720660063086346376) (lf 9371702673355143708688) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 102816351084699) (lf 123158993305676) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827015) (lf 87970460172302) (lf 1827015) (lf 1827015)) (node (lf 17114816747) (lf 8781713142954398154832) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 127005875314855) (lf 8855392002071987912728) (lf 127005875314855) (lf 127005875314855)) (node (lf 8412670170696942895236) (lf 1062965524495695952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 104464342564912) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3309929) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 33538393350157) (lf 8265042157312772997160) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724082885) (lf 1071931485487235080) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 8781587017975575740452) (lf 15906726091) (lf 15906726091))) (node (node (lf 114358941237384) (lf 12482723875) (lf 114358941237384) (lf 114358941237384)) (node (lf 499749) (lf 8265069188806141919290) (lf 499749) (lf 499749)) (node (lf 132505178546321) (lf 140748494503948) (lf 132505178546321) (lf 132505178546321)) (node (lf 13577312605488510992464) (lf 140753461166128) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12550627475) (lf 7379562399781945344016) (lf 12550627475) (lf 12550627475)) (node (lf 35738356211743) (lf 950352988990685192) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368537) (lf 882783596854083598) (lf 14564368537) (lf 14564368537)) (lf 14093884496544365527102))) (node (node (node (lf 13221798021) (lf 3326257) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 6863008537417445982238) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 6124958618387998687240) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241445) (lf 936853186835775550) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040419495) (lf 105564659515436) (lf 16040419495) (lf 16040419495)) (node (lf 114912858300559) (lf 1153029265873731592) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726061) (lf 93462515286058) (lf 15906726061) (lf 15906726061))) (node (node (lf 117108257235091) (lf 1080980471888609364) (lf 117108257235091) (lf 117108257235091)) (node (lf 100617327796375) (lf 9371864829330008408128) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 129749620228108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153054011731837136) (lf 1062953972912341052) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 88521357615247) (lf 8855364976076177129488) (lf 88521357615247) (lf 88521357615247)) (node (lf 17114341567) (lf 122606285078542) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 1098966279941685268) (lf 2056403) (lf 2056403)) (lf 17249067233))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580068) (lf 8855301933377975222302) (lf 127554691580068) (lf 127554691580068)) (node (lf 119310502109321) (lf 87970057519112) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911047) (lf 765702100633337892) (lf 16040911047) (lf 16040911047))) (node (node (lf 87420906365063) (lf 13087408144) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605713) (lf 139649520484396) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523123217) (lf 140747017928716) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826438291535) (lf 1153025969620500522) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282175639) (lf 6346391609265000529936) (lf 12282175639) (lf 12282175639)) (node (lf 532505) (lf 8265060189303468556360) (lf 532505) (lf 532505)) (node (lf 729111) (lf 140750239547404) (lf 729111) (lf 729111)) (node (lf 8523800691) (lf 1071986461069115452) (lf 8523800691) (lf 8523800691))) (node (node (lf 12953329809) (lf 7822176175558769311768) (lf 12953329809) (lf 12953329809)) (node (lf 4362592305) (lf 116009617293350) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 1098959680723877908) (lf 1826975) (lf 1826975)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3359007) (lf 1138821) (lf 1138821)) (node (lf 1026915284316102818) (lf 105563317338136) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 97926681115943859833552900) (lf 129749620613180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 936838893184614436) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325701) (lf 3408225) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538393350187) (lf 94569274638376) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928551710789) (lf 8560036922513145774088) (lf 59928551710789) (lf 59928551710789)) (node (lf 1049465172316979368) (lf 1044925280483246116) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 26939175837705) (lf 1008913530458210348) (lf 26939175837705) (lf 26939175837705)) (node (lf 1089971177395601554) (lf 7822284280641524072506) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858284177) (lf 17181179916) (lf 114912858284177) (lf 114912858284177)) (node (lf 9372026984762366017742) (lf 140750642249776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 972865490711134344) (lf 7600833256674315042832) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1126004372998078618) (lf 8855446074954330406990) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1630359) (lf 738668407435853838) (lf 1630359) (lf 1630359)) (node (lf 17249034485) (lf 1153052362060709992) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 2483101701) (lf 3326247) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298439) (lf 139648178307096) (lf 127005875298439) (lf 127005875298439)) (node (lf 6912811079) (lf 87970057125896) (lf 6912811079) (lf 6912811079)) (node (lf 7852597349) (lf 129753110380592) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3244397) (lf 2885804043) (lf 2885804043)) (node (lf 59927477723173) (lf 8855355982071061905448) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062963875027697860) (lf 1153019370268934152) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040943787) (lf 91263492030502) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 954870336271843392) (lf 1543675923) (lf 1543675923)) (node (lf 958501) (lf 8855446063959214129210) (lf 958501) (lf 958501)) (node (lf 8855378520966094717072) (lf 93462515236876) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192107241) (lf 1062947375842558002) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10738679956) (lf 9371810759746200797200) (lf 10738679956) (lf 10738679956)) (node (lf 69823216705591) (lf 116009482878988) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 7674701296663068655630) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 141304358985967))) (node (node (node (lf 2617319431) (lf 3277119) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 100066161770526) (lf 2751766537) (lf 2751766537)) (node (lf 57730333745161) (lf 7674485120582419595272) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 1071971071261786192) (lf 16443547845) (lf 16443547845))) (node (node (lf 1171471) (lf 3383707) (lf 1171471) (lf 1171471)) (node (lf 12819161231) (lf 109962706092076) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297862) (lf 9002947931467330224136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 1062942977795948586) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 855784546461073558) (lf 113262583201856) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 102762974726246480931749908) (lf 97860561813516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577896691) (lf 1044942872669356092) (lf 16577896691) (lf 16577896691))) (node (node (lf 8191210140627843104918) (lf 123154966773776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200551866551) (lf 14966587452) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 7010501419716539875348) (lf 2056347) (lf 2056347)) (lf 17248952545))) (node (node (node (lf 40133852274697) (lf 3375437) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 7600977379558972555294) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 1044923083607834632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 855774093315014692) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892722831) (lf 10939990040) (lf 13892722831) (lf 13892722831)) (node (lf 62126769446953) (lf 9371783759039157452854) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395977) (lf 801722100888010764) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 1098976173398310960) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12282224791) (lf 7526983229984559317008) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399027) (lf 8855365006862502707272) (lf 34638710399027) (lf 34638710399027)) (node (lf 974919) (lf 1044949469739221004) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 140753863868476) (lf 17114783975) (lf 17114783975))) (node (node (lf 123708011454617) (lf 7822194189957278826520) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953567392) (lf 950357389318963242) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457348696) (lf 7674647256766074994708) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 10846928731713944436742) (lf 8265042148516679974936) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 125908377215173) (lf 17180647484) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 936839992696242214) (lf 1925351) (lf 1925351))) (node (node (lf 110511187435657) (lf 3514795) (lf 110511187435657) (lf 110511187435657)) (node (lf 24741897609229) (lf 102265856147496) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162573) (lf 7674611221371986198536) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 8707718976887310499876) (lf 7315742795) (lf 7315742795))) (node (node (lf 10035389090457605750796) (lf 1144021519279570988) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 417829) (lf 9371810782835944980538) (lf 417829) (lf 417829)) (node (lf 123709085556937) (lf 801730896981164044) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 1098992666072973360) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3959676955) (lf 94567664025616) (lf 3959676955) (lf 3959676955)) (node (lf 4362575931) (lf 123159530176596) (lf 4362575931) (lf 4362575931)) (node (lf 6510288981) (lf 7231871352502177021966) (lf 6510288981) (lf 6510288981)) (lf 17181917428))) (node (node (node (lf 4630618117) (lf 3260715) (lf 4630618117) (lf 4630618117)) (node (lf 2751782949) (lf 8264898036627138740254) (lf 2751782949) (lf 2751782949)) (node (lf 13490512007) (lf 74770817318920) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 97867272781874) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3285391) (lf 11476885643) (lf 11476885643)) (node (lf 130303739125925) (lf 116559507521576) (lf 130303739125925) (lf 130303739125925)) (node (lf 129756332400836) (lf 1044909887320457224) (lf 129756332400836) (lf 129756332400836)) (node (lf 13429734148749317144620) (lf 882796790993616934) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 12013707411) (lf 12886237248) (lf 12013707411) (lf 12013707411)) (node (lf 7852236821) (lf 9372026955618059157562) (lf 7852236821) (lf 7852236821)) (node (lf 696403) (lf 1098971775351734284) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1153025970157371442) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302559) (lf 8855337954478412857360) (lf 1302559) (lf 1302559)) (node (lf 11732696719620923932726) (lf 14160363532) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1007691) (lf 8781587005880947834894) (lf 1007691) (lf 1007691)) (lf 140204578824383))) (node (node (node (lf 10134560903) (lf 3522881) (lf 10134560903) (lf 10134560903)) (node (lf 7046832169) (lf 7527109338470707314718) (lf 7046832169) (lf 7046832169)) (node (lf 99135754527527676485861384) (lf 720657313366704136) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1071986464424575084) (lf 1892455) (lf 1892455))) (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (node (lf 104465014505614) (lf 112161729380396) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092016033906830) (lf 87970459795468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906676941) (lf 9002812842170206535722) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080579607) (lf 17046683683) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220062870) (lf 116561118134336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 134704470204565) (lf 107756703416332) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846315699) (lf 1044949469739221052) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805829777) (lf 7084261376612771282968) (lf 10805829777) (lf 10805829777)) (node (lf 12819292319) (lf 950352990869733412) (lf 12819292319) (lf 12819292319)) (node (lf 6241820749) (lf 765693303735009300) (lf 6241820749) (lf 6241820749)) (lf 1157564758318907584))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 8265069173412979130398) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560262142083443769480) (lf 140748226887688) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807456308923179341512744) (lf 1062939679261065252) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10671480967) (lf 1008895937332641822) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661736) (lf 9371810780636921724982) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750395921) (lf 1098959680723648524) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058063) (lf 114354578489392) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893641) (lf 9371657637358869921808) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 123158724870216) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777875) (lf 140751447654412) (lf 1777875) (lf 1777875)) (node (lf 8523833403) (lf 1153049060707205182) (lf 8523833403) (lf 8523833403))) (node (node (lf 352291) (lf 7084369463003828371480) (lf 352291) (lf 352291)) (node (lf 17181450400) (lf 1044951123436044330) (lf 17181450400) (lf 17181450400)) (node (lf 123709622460577) (lf 1062930883168141332) (lf 123709622460577) (lf 123709622460577)) (lf 3293453)))) (node (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 12282306727) (lf 112160387203096) (lf 12282306727) (lf 12282306727)) (node (lf 117111747289221) (lf 140751649882174) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 855777398426681386) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403964941) (lf 8855301938875533361192) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 882780298319101960) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8255266859) (lf 8560172045895129923620) (lf 8255266859) (lf 8255266859))) (node (node (lf 114908697059465) (lf 13087719478) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094058517) (lf 109963645616186) (lf 4094058517) (lf 4094058517)) (node (lf 123709085556881) (lf 1044925280483049484) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 140753058463792) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1532059) (lf 7084387473004291375120) (lf 1532059) (lf 1532059)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 6510288921) (lf 936826793187737614) (lf 6510288921) (lf 6510288921)) (lf 2089087))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 6862963501421172195358) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1062924286097981448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 114359947362364) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626565) (lf 3482023) (lf 42332338626565) (lf 42332338626565)) (node (lf 129753983303844) (lf 139649252048936) (lf 129753983303844) (lf 129753983303844)) (node (lf 100948774286038799349235726) (lf 140746615652360) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177963) (lf 140748628918310) (lf 16175177963) (lf 16175177963))) (node (node (lf 1677893637) (lf 13423108168) (lf 1677893637) (lf 1677893637)) (node (lf 4228309031) (lf 109964048269376) (lf 4228309031) (lf 4228309031)) (node (lf 1990867) (lf 104457765781516) (lf 1990867) (lf 1990867)) (node (lf 141303419347153) (lf 1153055656971763762) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10551960982613777399830) (lf 8265060158517142978576) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 116011630624780) (lf 12953575607) (lf 12953575607)) (node (lf 1827019) (lf 1153049057485979662) (lf 1827019) (lf 1827019)) (lf 9445881521099197104318))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 9371783745845017919518) (lf 128104447402149) (lf 128104447402149)) (node (lf 119311039013061) (lf 747685508200841224) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040927463) (lf 8560036937906308562980) (lf 16040927463) (lf 16040927463))) (node (node (lf 9961593097067841052682) (lf 1008913528579162128) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 130854635749518) (lf 116559775957036) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843434573) (lf 78069352218636) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 1044928579018129450) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 7379382255796850196496) (lf 3691241495) (lf 3691241495)) (node (lf 450585) (lf 131954281152576) (lf 450585) (lf 450585)) (node (lf 1098995421161226388) (lf 130849266171916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 140751447654460) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454623) (lf 86871619387416) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751548574) (lf 122606552842276) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 778271) (lf 801722100888240148) (lf 778271) (lf 778271)) (lf 3219847))) (node (node (node (lf 92918464454791) (lf 3375445) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 116558836432926) (lf 15772000427) (lf 15772000427)) (node (lf 13893214411) (lf 7231862342004387381256) (lf 13893214411) (lf 13893214411)) (node (lf 132506789404841) (lf 801730897652367396) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7600770206283894702214) (lf 10603749406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 113261912113206) (lf 1466419) (lf 1466419)) (node (lf 62127843385361) (lf 10737811468) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 134148203708464) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520954912905) (lf 7600815242275805528080) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550600218) (lf 8855365009061525962828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777815) (lf 140753326931980) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 8707908152260916215888) (lf 2056435) (lf 2056435))) (node (node (lf 1400995) (lf 7084387477402337886232) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 14160461872) (lf 1630403) (lf 1630403)) (node (lf 1013431976446263456) (lf 8781587009179482718228) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375377))))) (node (node (node (node (node (lf 548871) (lf 3375385) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 7527136356769936703512) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336097181701) (lf 116012436029500) (lf 42336097181701) (lf 42336097181701)) (node (lf 876647) (lf 801730904363253796) (lf 876647) (lf 876647))) (node (node (lf 84122371432581) (lf 3391835) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 9372026940224896368670) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 15772246155) (lf 747672308155727880) (lf 15772246155) (lf 15772246155)) (node (lf 1080992019110461640) (lf 855774093315112996) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 26939175854089) (lf 954857689941966892) (lf 26939175854089) (lf 26939175854089)) (node (lf 133603213598867) (lf 139650191573046) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858316945) (lf 129753110380556) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718439) (lf 1044942872669356080) (lf 17114718439) (lf 17114718439))) (node (node (lf 7969714099905612644488) (lf 6715389541134645952528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 138001260109995) (lf 131955086458956) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023647) (lf 855771899660582926) (lf 2023647) (lf 2023647)) (node (lf 17114816699) (lf 1153052360450097232) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 116558433779736) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 140752455336016) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1597603) (lf 107762877497392) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 59927477755949) (lf 8855337967672552390696) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306155323595) (lf 140746615554056) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 9002947946860493013028) (lf 15906726059) (lf 15906726059))) (node (node (lf 114359947894926) (lf 12483584058) (lf 114359947894926) (lf 114359947894926)) (node (lf 499733) (lf 8855364999165921312826) (lf 499733) (lf 499733)) (node (lf 132506252353681) (lf 91263491948556) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577312605488510795824) (lf 140753863868464) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12550627467) (lf 7527136352371890192400) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956087) (lf 122604673695752) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 936826793187835918) (lf 15101272265) (lf 15101272265)) (lf 14093884494345342271550))) (node (node (node (lf 882795696851320965) (lf 3391803) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 3288670245) (lf 7084369466302363254814) (lf 3288670245) (lf 3288670245)) (node (lf 44535120437257) (lf 639585917098639368) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443613413) (lf 140750240350270) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887797121270329483274) (lf 3219847) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819193999) (lf 7527172396562072010796) (lf 12819193999) (lf 12819193999)) (node (lf 114912858267791) (lf 8560226073697495678984) (lf 114912858267791) (lf 114912858267791)) (node (lf 130307900154029) (lf 882798990016774186) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (node (lf 135801968418983) (lf 7822347334334842257472) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 130849266073612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731804368) (lf 1098982770468175932) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 88521357582479) (lf 113259361976336) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200686117023) (lf 116008006680590) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 738671705970737172) (lf 1728667) (lf 1728667)) (lf 17249067201))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 105563719991326) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595131529) (lf 855771899257929736) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707628904894762926116) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 774708756306296856) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 7084387493895012302902) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 738671705165299724) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 1153035865225297962) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546515) (lf 6862900443329807499280) (lf 10671546515) (lf 10671546515)) (node (lf 335897) (lf 8855355999663247949896) (lf 335897) (lf 335897)) (node (lf 680007) (lf 936856480001851404) (lf 680007) (lf 680007)) (node (lf 8523800631) (lf 1099008059235991612) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813457) (lf 92369177608216) (lf 15100813457) (lf 15100813457)) (node (lf 4362575921) (lf 140752454991910) (lf 4362575921) (lf 4362575921)) (node (lf 1843297) (lf 140747420860436) (lf 1843297) (lf 1843297)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 9371810764144247308312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 130856044576828) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 1071946882005975076) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370117) (lf 3440993) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131661) (lf 7084369471799921393704) (lf 26941055131661) (lf 26941055131661)) (node (lf 42336231399437) (lf 1153012773199069192) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110232232) (lf 1062939679261163556) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 44531361882121) (lf 11544059948) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 8265006138411358617658) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 132506252353743) (lf 747687700647411724) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 1044949469739221040) (lf 1974385) (lf 1974385))) (node (node (lf 972865490711117960) (lf 7822194185559232315408) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1126004372998013082) (lf 123159127523406) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023575) (lf 7231862345302922264590) (lf 2023575) (lf 2023575)) (node (lf 17249034477) (lf 1153052362329145452) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 4630585349) (lf 3162411) (lf 4630585349) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 6862945487022662680606) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6912860231) (lf 738665108095467528) (lf 6912860231) (lf 6912860231)) (node (lf 7047258181) (lf 130852622024752) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3309933) (lf 10403045515) (lf 10403045515)) (node (lf 59926403915789) (lf 112161460944936) (lf 59926403915789) (lf 59926403915789)) (node (lf 114362968260804) (lf 855758700152324104) (lf 114362968260804) (lf 114362968260804)) (node (lf 15772246187) (lf 936839987327270950) (lf 15772246187) (lf 15772246187))) (node (node (lf 82814444134824463330082835) (lf 1008913531800387648) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 958485) (lf 123157785346106) (lf 958485) (lf 958485)) (node (lf 8855446076609906966672) (lf 882798990016725004) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 141303419363565) (lf 1098976173398392882) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1310874) (lf 7527172381168909221904) (lf 1310874) (lf 1310874)) (node (lf 69823216705567) (lf 122606552645644) (lf 69823216705567) (lf 69823216705567)) (node (lf 761931) (lf 1153025967741452302) (lf 761931) (lf 761931)) (lf 141304358953199))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 9371765731446508404766) (lf 7046766629) (lf 7046766629)) (node (lf 99135754527527676485877828) (lf 8781289765007005958152) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 140751448309840) (lf 16443547813) (lf 16443547813))) (node (node (lf 17043571204107) (lf 3408255) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583335) (lf 7600977387255553949740) (lf 16040583335) (lf 16040583335)) (node (lf 8191291231262545068174) (lf 1153035862943596552) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175177933) (lf 1098971775351783466) (lf 16175177933) (lf 16175177933))) (node (node (lf 14295408773) (lf 16107724912) (lf 14295408773) (lf 14295408773)) (node (lf 1107989974220161190) (lf 9371873836529263165504) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704738771141) (lf 1098976173398310924) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1062957271447273532) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140627843104910) (lf 131951059927056) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325087) (lf 116012436684880) (lf 12819325087) (lf 12819325087)) (node (lf 1126021966727823514) (lf 7674584206371291693076) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 17248952513))) (node (node (node (lf 40134926016521) (lf 3391821) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 8265060166213724373022) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7969930299079227113608) (lf 1062937482117349384) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 882795691481890852) (lf 1908841) (lf 1908841))) (node (node (lf 10671480971) (lf 13087473688) (lf 10671480971) (lf 10671480971)) (node (lf 62125695639569) (lf 7600923349557583544374) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418185) (lf 81367887151116) (lf 62127843418185) (lf 62127843418185)) (node (lf 13503584176538450182222) (lf 140749434142768) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282159239) (lf 7600770206279531741200) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399019) (lf 113263120072776) (lf 34638710399019) (lf 34638710399019)) (node (lf 581655) (lf 1062963868517138444) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 1153029269497610302) (lf 17114783927) (lf 17114783927))) (node (node (lf 8265006124671624741008) (lf 8264916047727113371672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17181450430) (lf 116009885728810) (lf 17181450430) (lf 17181450430)) (node (lf 1585320401457348688) (lf 1153019371074240532) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 10847144912192706764834) (lf 109961363914776) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 117111478853765) (lf 17181696060) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 93469226172458) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3539297) (lf 110512261177481) (lf 110512261177481)) (node (lf 59926403964965) (lf 9371783751342576058408) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458639373) (lf 1153014972222357512) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742763) (lf 9002866882067200196644) (lf 7315742763) (lf 7315742763))) (node (node (lf 10035389090457605750792) (lf 878304194132918326) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 417813) (lf 7600959380553625829434) (lf 417813) (lf 417813)) (node (lf 132505178579145) (lf 90163980304396) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 140751447654448) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1302683) (lf 9371720687753653223440) (lf 1302683) (lf 1302683)) (node (lf 35738222026797) (lf 131955623329876) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385289) (lf 78069352497166) (lf 5973385289) (lf 5973385289)) (lf 17181917420))) (node (node (node (lf 4630683653) (lf 3309867) (lf 4630683653) (lf 4630683653)) (node (lf 22542605918217) (lf 92369580261406) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 855758700151930888) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 855781796473192498) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3342703) (lf 13624500363) (lf 13624500363)) (node (lf 11611226276) (lf 8855446054063609479208) (lf 11611226276) (lf 11611226276)) (node (lf 1695823) (lf 1062924286098374664) (lf 1695823) (lf 1695823)) (node (lf 110016382146554406048989228) (lf 1044926379994873894) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7748434236364146507923) (lf 12885450816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7852040213) (lf 139650460008506) (lf 7852040213) (lf 7852040213)) (node (lf 679955) (lf 140748897206284) (lf 679955) (lf 679955)) (node (lf 141303419363537) (lf 1153035865762168882) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636696870927) (lf 109960827043856) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115691405495) (lf 14965669900) (lf 106115691405495) (lf 106115691405495)) (node (lf 614427) (lf 9002947934765865107470) (lf 614427) (lf 614427)) (lf 140204310388927))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 7822257243650597011486) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 666607515668217864) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449944167) (lf 747687701318516772) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789794823) (lf 1597475) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635782310) (lf 8265069181109560524844) (lf 130854635782310) (lf 130854635782310)) (node (lf 1712209) (lf 738668406630367244) (lf 1712209) (lf 1712209)) (node (lf 15906676909) (lf 1153019372550635562) (lf 15906676909) (lf 15906676909))) (node (node (lf 3691192343) (lf 17046986878) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098997070630109380) (lf 114354578489356) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9224480056519836713138) (lf 1062963868517138492) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12953329823) (lf 7379409281792660979736) (lf 12953329823) (lf 12953329823)) (node (lf 17114325175) (lf 116009482977316) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 6567806583544469602324) (lf 794719) (lf 794719)) (lf 3162371))) (node (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380117200906) (lf 8855364983772758523934) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282160193960348811304) (lf 1071946878650023972) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113810124955783) (lf 1080971123556745246) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124826914660876304) (lf 109963377180726) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 90170691190796) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194343) (lf 127550328635440) (lf 16175194343) (lf 16175194343))) (node (node (lf 10330573011789929414664) (lf 7084306408210998558736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624193450035) (lf 131954818023496) (lf 67624193450035) (lf 67624193450035)) (node (lf 1827033) (lf 1062977062656868364) (lf 1827033) (lf 1827033)) (node (lf 8255332411) (lf 1153052359242137662) (lf 8255332411) (lf 8255332411))) (node (node (lf 417827) (lf 7527091320773662916632) (lf 417827) (lf 417827)) (node (lf 1597507) (lf 1062965521945559082) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 1098959680723976212) (lf 141302345441441) (lf 141302345441441)) (lf 3326221)))) (node (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 11342766215) (lf 9371864807339775852568) (lf 11342766215) (lf 11342766215)) (node (lf 8412670172896167502018) (lf 950373883738456132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 936842191719497770) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3178857) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538393350181) (lf 105564391079976) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344827885064449117683724) (lf 936823494652854280) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7181262891) (lf 8781532974780047196196) (lf 7181262891) (lf 7181262891))) (node (node (lf 114909770817679) (lf 878307492936286266) (lf 114909770817679) (lf 114909770817679)) (node (lf 7852236851) (lf 9371846811632964010042) (lf 7852236851) (lf 7852236851)) (node (lf 132505178579089) (lf 1062939679260966924) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129722695729) (lf 1071986461069115440) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671579283) (lf 7379535378184181071888) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 139654083887216) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973286937) (lf 1044913185855242254) (lf 5973286937) (lf 5973286937)) (lf 69827243729007))) (node (node (node (lf 13221568645) (lf 3211569) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 7527046288075924013086) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 140746615259144) (lf 1646665) (lf 1646665)) (node (lf 15906709733) (lf 129753110380604) (lf 15906709733) (lf 15906709733))) (node (node (lf 42334217707533) (lf 3506545) (lf 42334217707533) (lf 42334217707533)) (node (lf 15839109284) (lf 8855256905078282829868) (lf 15839109284) (lf 15839109284)) (node (lf 100949364644900102929465358) (lf 7674701293364533772296) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 1153029267886997542) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704458261) (lf 13423370312) (lf 5704458261) (lf 5704458261)) (node (lf 4228309015) (lf 7600977398250670227520) (lf 4228309015) (lf 4228309015)) (node (lf 1728659) (lf 107756703318028) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 882809985133166652) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10551960982613777399822) (lf 8855355968876922372112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 116012436029452) (lf 106115691372703) (lf 106115691372703)) (node (lf 2056415) (lf 738678309751390228) (lf 2056415) (lf 2056415)) (lf 9445881518900173848766))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 7527136360068471586846) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035269) (lf 765699906710355976) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1153012775078117412) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365067) (lf 1080971122617221136) (lf 87420906365067) (lf 87420906365067)) (node (lf 35737416605737) (lf 123156845821996) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523155985) (lf 855761998686830604) (lf 44535523155985) (lf 44535523155985)) (node (lf 1957999) (lf 1062942977796046890) (lf 1957999) (lf 1957999))) (node (node (lf 10268893331) (lf 8264825971336519286800) (lf 10268893331) (lf 10268893331)) (node (lf 4362526745) (lf 9372026958916594040896) (lf 4362526745) (lf 4362526745)) (node (lf 729171) (lf 134148203708428) (lf 729171) (lf 729171)) (node (lf 16443547861) (lf 1062977062656868412) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805780625) (lf 9371657641756916432920) (lf 10805780625) (lf 10805780625)) (node (lf 1581121) (lf 140752454975524) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 81367887380500) (lf 1843423) (lf 1843423)) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 102815948431499) (lf 9371900839435329765406) (lf 102815948431499) (lf 102815948431499)) (node (lf 15772262603) (lf 7674584199774221926408) (lf 15772262603) (lf 15772262603)) (node (lf 128108608430249) (lf 7010564478907416199204) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 116560447045686) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192721) (lf 10737909772) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485263) (lf 17180360752) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 119307817394325) (lf 8264898028930557345808) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015911276715) (lf 113263388508236) (lf 105015911276715) (lf 105015911276715)) (node (lf 1728711) (lf 7674512145478718750734) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 8781695128555888640080) (lf 2056427) (lf 2056427))) (node (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 14965768240) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909216) (lf 1153035863748902932) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3522833))))))
set_option maxRecDepth 524288 in
private def p32299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f6c346506d8c7e1b72835c0b50b9d20d642688b5106941a60148c7f064a32ca3ecc1ff0fb1419634d9064a0cf016c2c84fe38af215ec7f15065815a09ca206c3f909321032831c1ff0e9e0c32830c1ff0eaa0c3242fc88910bd417e1098818a0bb10cc23a505b8cbe18a235ac7110d6922663888898a0b310d4013505787f2150c205504b8aaa1d8235ac6930d69412605481030181411e2d18590a02318fc344500f8e5a1a2a031c063045d3f4e0218fd2a01b2104451c8c11145401e0d381a5004d400e1f382f48fe3231c3f847d78fae00227dac823118a20f417947db8fb600227cdc6571f2b1c643394ccd918222b2664d05105f5331e1fc86390a861032661c1f91f2932ae2e484b091331a4c32b8898842307e410848998d6a182445488c5113108463228210992b192c645c1f904212a2e02f8590884f0fec21348b180c6164242cc7f1118e20fa417c64f041b07e410647e383f2403a3efc1f920051f6609a901a805332cc0148858842f1aec0fbc7e3116100a60148135064e3162014c1f700520dac0fc901b06523332109c8c5104507de0fc81f503ee3254655821319660c9c1948c59199a04d4808421383ee32ac0fa8c9503f2084c8068c588053327c0fc821700520a24645820c8053085c0fc80290c9608440208cb320963162014c217189a330c0fc8cc90fbe33348248a8b1f3632543ec8211005230ec0558499200d1f6610b87df199a2a2c7cd8c95199218cc64f8645198e1c7c7da88a90fb220bc8234c4d83f2011432882109517332464f81f9203208346618645198e30ec25a871f09322b4c6268a8b05a21d0a824c7df199a332464f86930d2e332c64a8f9b2032330c61d84b5059612646264f9b83f232cc18f83351956316402081350422183c13c830e8fbf33240fc864f041a08440078029008a010461d8cc318b23e6c3ef8697192a32cc18e8cab202309e480d4f9b9992327c387871f1f36331c805c65d0d111f7e664863509320fe432786b7115a1f7c42e840d0a8232cc18e8ff71955085e10b885990b232aa804c8230fb222a435a48278fbe209a645cc3b0c960aa46644859862632ca418c69704e1085e8088c5903f20104805901118b207e410b8f930e9e402210bc21719660ca482447dd8d461a942e74217a0ae325482388310fba209441787d910b220f419c901118b232cc6648209051208c464f832907ce333417a870f0e3e3e6c663865d04ba322c7d88ff7042a085c21f85410aaa000400386030816330a823d047193d415e8088c59026a07e415a827920360c3c82ac7550f31414e17a90519046231441e422d8c52009c1168629004e1dc4809c16f06a9084e80981f9042600340079051061e1874143505182720e140d8504f907a0bda826c1f90c9e1d3c109800f0619412e19a9049999a1e4c667504798764116055828f04dd410e4129041918e20c281fc19d071940f60fc8212a07740bc3f7503987f601143288422a06f1ecc3ea503587f601143288424a06707cc10b503183f21914106502f918a20ba816c57d06a940ae24084b0a0533f3c0d850278d7240960649023915e1fd644487f4a043168c2ad500784ea20bc3ec9006a03f1fcc80ec8c110b9406e3a7830e841707e4105501983f20114328820ea02f22b440ec8c11039405635780b7050d404e3278ccd066a32ca808c3271965403e327874f061e003c109500d8082402e109864f201333341948cb29517322c337823f04d22a2a803c7ef0191226e3ef889b0c11401635b882f118a22a2801c3090616003c3078212989b30ec62681250206262a800c5a10bf91ff63fe8fff919a20327fec65d1f613fee32e86869fef1d3c3b04ff59ff63fdc7fa84ef09b227127fdcffb1fea26d426e89b09ff73fec5b384df16d93fee27b84eb16c53fe60ff8199033a0c3a7fbc4fd09e213945be4ff5937626fc27189ae9fe7013432c82189fe32a343388acc9fdf2cf47f6c365142d3fae13482630c8a1a1a7f4c19b1fcf02dc2e74fe5815e02cc2e74fe38bbe17dc2fa87b90b921332434c8bd10d13f862ef85a70a4617f2072c0e51fb91a4639f868f8d22182c3474fdf8bbe14e42d085909fbb065c0e54fbf8bc23efa7edc46308b216427ecc6a90e193f5e2c885cf0ea218a43c287729fab1e2c3c4862888ef067c0e881a1004d11c623b857908e13f4e1fd85550c9a109a355c1f90ca2084a354c6ab0d52173a7e8c5ab03153f3e0cc819b004d3f362d5818c9f97223433cc8c910fd19de33c86030ced3f260d080b8893b11ec24e4fc7890a13522b5c5710ad61e8a7e2c5e1086211f428084ce9f871e047e0c279071d3efe21884d29f7b1e1c3de4fbb8f021e62631c47d09590cee62e833b18c53ee62f1876f0f0e1f04165838e9f6f17740ca8775037e0e2e3d18815112a234a0c7c7710c5106160c7857d03090e261c585cd07113ed634b86b4833f059c0cf81d09f67082434182649f6319043434faf8d861b543144fad8d8a1b5c3144fab834607327d4c09908e53e9e0e98fa09f4b0e947ce4fa38bae16542e885ec9f43065c0e64f9f9f3e0d941ae8af29f3f28341ac89fa9f3b05740de4f9b9996332438a8c9e9f33175c27f859d0be13e5e2e985d709ea16742f44f958082084a7c9c13506193e460f8820498733e44019802d18713e4668c802b18f9) (ReplayFast.packedGroup 6 0x231c40d4889918e22aa438c8bd10e12006464880090072324401486f919221ba41dc8c9107516ee46685ba825f2334097484f909e22da443c84f114d218642788608ff722243fd47eb91121faa426c8b510991f5e46287d6910b231445947f9918a1fe2304c89d0c1116ee44285ba9003221c2dd412f900204ba401c803025d443e3ba8195221d45a632c821b83e6086a2f4c5d70bd1459e0ae81bd8bba06f28b2c59d0bd7175c2f55163803a0c3a2abc5a30aad45860cb81d302c207323d3c5db0f4d3e962ee8fa4a1bb177c86e50bb83fe42ea83bc53920ed43ce2f190f2a1eb177c87a4cc7806e331a832c1f520c903962f280e49fbb17947ee4ff78c9e3fda80dc1ff20353ef62f18fbc9f8f17847e3441f87f6107a212c3fb08491d5e29e8756826f14fc09b420f83f2083a117c1fb045d18062ef86008bfb177c2fe45fb8bbe17ea2aec5390ab9156629c855889130ffc244442187f61082211c3fb0845133e2f084ce887b0ff421e428783fa0a1a268c5e109a113362f084cc89a7178426944d58bc213523e0c5e30f811ee62f187b88f7b178c3de4c7f805231fa187c1ff061d0c460ff8310861b07fc186430983fe0c22185c1ff06153e4e0ff8f929f4317947d041cb8bca072a0e6c5e50399073e2f281ce8f77178c3dd47bf8bc61efa666c5a7199944661e59118877f075c1df50a58ed2429280ac1fd2029067e2f2819ea1ef177c0f390f6a2bf177c0f385270f9a18028aec19722b705b41ea81d18bca07428acc4330b21455e0dd85b709794556218850d08e9454e23d849aa2a3005c0a8514f88fa12c2857c5350ba242ba8a6c0eb03460f3c2f281d5039d42de2f183d9216d452e09080a2a2931e4c25a51478c2e1a228a2c6bd2209037e2f280de999b177c28a85fc90bb333442e51438c8a1a2a432c865089d4506238846f0c821984344513f82c23eaa2f6c5d70bd944f62ee8155037944ee42883e8a2731dfc3be8628918717343cc48679186219a89bc6c90d7a18a285fc7c3217d2b4626c8ad0a23f1dec1ed911e8bff177c3e685fe919723342ed88cb0f4542b62f190aca26b1dd42ed83ad0ece1e8a83ed07d226715942b1838aa2631dbc2f186df07ae1f02897c87310c5151e29a8546a25b17942d481db0bfd44ae3388ca0a2531a8488247e18806113a004c00911121f82885c781221542362ee908ca24f18fc31451258ebe18a22adc5390ab5442e1e8911e9f3b17741d88f9c90af178c88547ff90ae1ffa439c8cd10e5448e32e870c93270bb41758992a2431f34880511f8bc6447a2abc5390aad41d629c9074a23f1f0c37d87bc917722f445d511d8a163efa88dc6cf0f3141c62ef83cd0f8a41c2887c3af0717176c1c543c18782443a88cc5e502da068c0e851178f9e0fba88ac47d0b9d444e0a28026a22306741a7c14b03610d361a6858f069d0e2e1c581bca21f1dbc855510d829605942d28188a157178c3e390aaa11f1794847510b879a41c283cd07907d1442604a8fcc810f021c03d8026a20f1f3c1fa50218a724082423c8c9108d220e38091048ae723344418572a20b1da43b68628a12716e484951038a72052c2adc5a50ab544062ef85210b4e17ea87fc19d035d215642b8854a1fb234443cc8bd10f143ee0cb81aea1f3147c25850f78a4e180287ac7d10bfd3eae2f283d31f5543ce3e285fea1c7177c0ec90e2a1e301b4877c13f02ed43b61978176a1d70edc1f643bf832e0efa2f4c59b09f217a2848c781212143a629e85cea1230f241c6838f06064242873c6630d1542f629c90bca1cb3f3c0d750e382da0f547d050e181de009a859c06d02ed224e2cd84fb0bd520364288853119a22544068893216606f2846d08d02aa225c0de881790ae205a86fce41065a382286ec51d0bf9436e2e68794a1b30ccc74250d7911e202e461880a834323340d050d58f021e52869c85110a6233444a880d112606f42d985eca0f341e44654fa78bca05841e78fa6a15342a440650d18f0a1e0c31450a58a7a1e0c3ab4815902a42941f450cf8bc61e1c1e987c0a19b14e42ad4557881e155a865c50708fa12ba864c15d2101431e1f38e24a16f05b485b50c58a72155a861c77b0f29430644a8892a17f178c3bd90aca17b052c2ad506d8d421cb483650bb826a0c2285cc155210142de0ea8fa0814b10d42c840a38146002c05250b58ef6178c1ed87baa01f197431f900ea16715942f650b18e021c1c31450af827e1522856c6fb0f7142ae3bd87baa0fb176c83e50a9919a222a0d0c5db03410efe2f283bf02da073283ec5ed111623340d0c80d119641f2072c16b01c9037e0d080df0395429e44990a5912a214a851c88b21432334465509f8f0242763678796a137176c3b383a70f4542664458fa2a12f052c0d65095864e05da849c5db0ece0ec43d15091850a18a2847c3cb02da3eaa846c59d0bd9422e0a48143004d42262ef85fea10f10c423a50858b3221fe29a85d110fd42062ee83a1032a06f243fc13f2101115622a886590fe232443250838a6a1654840c54920ff3f2c7d1480990fe2324404507d837a15c43d1507b912a205283cc8cd10a140060b2876f06a108162ef9000807300e410250778b46156283ac40f0ab141ce03a8823904623143f2466b8cd619a42c850718f0e1dbc3dd406383f619ac031506f8c86)) (q (ReplayFast.packedGroup 6 0x67455f87cf21aa0ee41c68ae38e9e492255fcae3157e49967d19263a126222a930c4f509f62b1a92fc3b9071949267c981b08c4b430c3e3877b0f2e191c3b086250c4649227dec03f084d0eee86187c70ef61e5c32385e3033a0eec7de838f21561a840fe8581220a49761ff85cea4b71bec3df52598df63ef292bc401095d495644b87ff022d494e1dc83eea46b17442f551a78df213324f7d0a91f4510a656281e915be27c4562842913de48d456e8f99111e202c566806d234e47c2928c4031e95493e2c781d0a49b0874809834d0602009a923d0d10f71242e1d58907832a222c7ff916688532b142148adf13e215f42bd923523e23e644458fff248e242c7ce83b706aa0874483490b92162b02925d1f115822b0c0ca83ab227910a62148ade920f0d9c5464429958a241c4f7842913e149160ca83af0eea41f28e1c549215f04e443fc19d036110a6562842915ba21fc7cc888d0cf242ba7cecae523e2476c561498f843a09924b2c269010a2426048802690ff21fc4c74429958a242491a8add158a13fc3ac8f99111e202c4468679111621cc7ff85d11222243c57291f1085205548ed8ac3033a1e041db8799071e0e343538303027e05dc1b391c3151a243633f86830c5124264848f991582222c485d0a11ffe2b947ce91f09213263c4b29098920f27bc483890d12164922483c90711ce23a49244907a48a21fc484890724930f148945247878224444878ac122520e741dd9167032a2b0a894d0c30ef61f1c3cb8647215644a43de52458eb2430e3e390c2932f0e343cb874f130f191c3b04965a1423ffc4b289871f3a265a921c6a10c5149061628354a47f0034814523d8f0e0e3291dd01f081147a606991e9097d47c60eb8a42a387019c0ba91f0885310a421891c315b148e6142838ea46f034c0dd51db832a476a4cbc1e5132d48d60f2899495b70ef41f7498783ca261a4b2c1e503ae25924f7c9ef13da167456d49ef8b3216544f7498f83ca263a37fc7050dfe18a2919c649084548b63dc87bb0dbe0e7491684c0a46310f42c8517d82ba45f2917c0d3233548b643d8817037d48ae20084b2a3ef47dc0dd5229890212ca913d0c10bd948963c387c0a447162c23a52218cc23ec290fc1650319487621884cca437058c0c35219a18217ba8a2c6c92289485e2c78188a42b172c258521381a606fa908c42b2105483e2e8859509da100c8c3518ba3161522906c4250c9212c2905c1d1241303bc07a8026a40f472c3cc4c638a0a318a902c3cd0f810396049818481bf058406f80e52115480e2c087c0a4030c0c3ab51ff8e1613528fec651084d47ee3678517205547c68f88546a3f321e444851f78ade12f28fac4db210547ce0dd8191036147c62008472a3df0eac8f6c19522cd47ae37084c1097e15bc8f4c5b70375479e218852ea3cb19bc39551e38d421b728f0c05704c9477e2c584d4a35f1dec3e191ae839b0f640e651dd8b921e6222ac4030baa11542a351db875e44f28ecc7551f25475e37e84cc90ef05540698177101621da07bc0f71fb9475629085a70bf9474e0cb91d182da0f540e651cf90ce11428e6c16d0ede0f641a851cb8b9212ca8e4c2250ee219b28e3c76f07b21f028ddc19d0f0246ea8bec19522f94716029809ca387055406988c0a3831eec3dc839d0dbe070425f91bf90f2204a052c05b014946f689c85cea3771e5c3ca85cf0c8e1a9436e51b987aa45ba8dbcfaf08fe12b22dac5b50f4146d62dc87a2a3670a0c1c750939ffe42847ced0931f3946c63e2877b235f1dbc1eb87baa35b16842fd51ab911222828d4c03b013921de4088877118143be2cc90eea34f055487751a5807e12d28d1c0532343027401d81b089971aa42658488a33f10c4267519d890212ba8cdc42b0979466601f8420a32f11fc2e748c582de23128a4c557081e45228cac7590f31464e7e58544a323222c7ff81baa31f428c2f6518d8a8e462e33c888d0bd946262018547093621c444051878a8e19e444685ea90cb175420188650a8d46160b38026a30716742f851818c9a108a8bfc47d099945f63ba83ab071545ee2db84bca2f3065c0d551778c623e428bac19d035918262f58fcb0a9100260048608a2e7190c2115171843a0b728b7c21d06a9404e1119012900b00ac82487f510860bca3ebc7d7100945b635682868d570114355516b8ef61eea8abcfff111617c2869c77b0f71420e23d84baa08b010c2114ff3843a0d327dcc4a70b9d3ede37084ba9327207c3fa80ca919b00ec01f8558919305bc463c0590b2123160b48026918317648ab48bd8bae434a406c5d7101911de2f28476916f174484148b583c243ea459c3c91f7122ae1d78fb6914f0b7c4c948938bae224a01cc63d00711ad631586b4881b18d4206489d848a3fca44ac1f5208920c60fa8830837f17740df421583e608522f8c5d70be108660f9821884e707d4139426f83ea09ba13ac1f504e909c60fa827084ef07d413b440987f21022205c3f90815152e29a854a897b176425e45498a6a15222a2c5350a89153629a854c8bdf175c2f747a38bb61e8a0e1c5dd038506ee2ee81ba838317740e047a58bb61e923d0c5db0f411ea62ed87a88987176426144c18bb2130225dc5d9097512fe2ec84be90d7225443547e991821fa23edc8c70fb5216e463885a9037) (ReplayFast.packedGroup 6 0x3e429a9c46120714d4634d82f7208209ca9a7c04f269d031617b885901894d3e32c934d85ee4d2e8288218a69302ac139534783c206ca86ec5a903d643729a2c0d309d2455c0df53438856138425e534181f644625b6cb6d16ce13845be4b6389e62d8a99fc4dd09c62d925b1c4e709f22d8a5b6c4db09da2db299ec11d0a654cee37a843709994ce623e85050d96106c256533781e23f2299ac1e323a94c9e2cd84e10bd504ce09980af004d42a62cd85f0913318ac44c47778ac215bc2f590a9037915a62b385690eee06542dd512989ce1b8489487a10ac615b42f591f9097544a646888d310f2430425d85610bd542ae2cd84f924d5395669d8e6b055e3be2729c03f0c86119c2114c8d8d4e192c15a86dc930f3954717871f1ca5241615a932087e3052c2ac42938bc60a4c89483ff215616043bd85cf07f615ec3e383f1130d09064828e5d04823202482c235049a323217fc8bb11210a4e17f81ff03f207f4992829312094c960fe9326a62710fc343490583fe0bfc3e38f3503fa07fc1c489050782240c3e383ab262623c2991c6490c9a1e6a643cc87049608fc12b8c76990f4c8c1288239190d349669293251dfd4c8e9918c78a64b39ec1558d4a9fe339e41558d489a4b349474982a11ac1349614f82a51a493a367f88e8d1ab20a8477b4ff19fe2350c14f8d1c9fe30aac1528e729cd310fc2044e638daa1e5a68acff115c10a4e68a82931da60aac695429385260a546a64d159cc639f414c8d149237246c7348d3705563b8a48dc91b05320a4c692491ba64a3a4a14bd335123634b414b8d1692370a7448d53359ab63a3c14a8ede9ccf4cd414c82ab1ccd4cd669982931a3d4cce3bd8796a66305f404d532f8032006c882532d8352173a74ad32d1d2a0a9c743532d853e0a8c7a2532b86e23b92304c5950c114ca63ff8896a4d3165493443f18ab21f1c1f8532783f20ada1f8c1a907e14c966b082951dc53c9e0f690f49ccb3a2c6ab82a11de9246e1578e6485ff0f0417f891b123a44a217fc3bb05fe249c49591289bcf3bbc18c8317062a3c9c6f392ab1cf54c8e1228e568047008c0129104a643192c106531fa5663e4298ec5a121114c6e32f8772a633075c87d5317897e4c562d785eaa627075c1f947bd8f7a1efc3b690d0a4f71a1493d53118ba617aa987c74909921d02986c0410ab94c2e02080450ab1498e93185eca613145c36787488943128444653078b4649ea982c43508dd43867d68796839f059c8bc8fa1032e073c0a7816b21c14c0e13c82b8a603067c98081d108ee172c21c84cea60316340b584cf25ff121401352fd89a613442c685cb03a141d62d19074a5f71a9424452f98c2a1a1a97bc14f03654bd60738122a3b30e3c8ec8388a5e744143df52f181c2039c01352ef83360664976c08900fa009a441d0d10f771eec44187bca5d71aac13352e98b3a17b2973c675110e2082972c77524d5459e0d181ce93df27bc8b3505f8c623e4482f8218a5c718743b052b1812e4ac295ad2e3256a0c8418e8e08a5c7370471a83311c0d4b863e7909ca5bf1e5496ec5cd0361462e2e8918aa5b7075c8bc416782ce3e8296cc27905754b5e36d8796a5ab1b6c25952d38cea01d4968c7eb11494b3e264852ea59b11ec25f52cb8da21e5a964c27907114b1e2e487bca30b05ac8c24fb789de11ec2158fb6a58b03ac0e74deb863637aa961c51d0c014b0607d81cea57f019c23752bd8c3a1b7295dc1990912173a0e1c62503854ae61e287bea56f06640d652b59b860c6c6df4877885621da959c81d0fe54ac6342852508e1398636882be8517398414592b11d8a0aac694428b85160a8414f8d2ca5630a4c14a8d3a9cc34ac47358d1305323982958d2b11a220a9473252b1851e0a3468b52af826205c2956c6170ec13b3e77e8d4905323b3a8a8c00b22a14aae02092a98c9e40f2861c00d003a05424c3d0c30ef642ac3cb874d130d4a9e0218426a54b1d9c4fd487780da21da951c5b10bd9055e0ae815713b94a8636d82bea53f17542a4529d8cc2197c2c8528da51a133a94dc5d10a9111562778454942b4a642ca85990b2e285294cca270b3a2e52946c2d3099943660a88199035d3cf63278760894321bc2504eab9d563cf486c8f309e7b0c7c1918e929d573aac79e8f6ca5174a1c946526ba4d617aa943d287063e4a2a946ce41251a38e294bc13502a1497e0ce925ea52b1e041c652938806151a948c74f1f254a3e056826ea51b0c6c708528b8666381a943d2871c694a262878600a50f0c8c70452858b6616c41c54f3d86363cf2941c27907214a061408628a4ff146c300527d8b4e4222820d041107d310666a8c41021a360a93dc4310a1611d293cc4ff0bdd49de0ce923ca4eb105c0a79076a4e7134c2bc85fa9f7b3ef4236527183ee1ada937c51b0d9e32ac84e526d8d9e318a935c8cb111549a68549234a4cf1b3c25652658a3e0492925c00d013946262cb9188a49302c40134f9d81f61352214cac503d210a24cbc50f0dfa1d1a312d1bf098110a62148ac50c4a2b7c4f88add15c21f3c4cb83c113de3e724cbc19d0f020edc4cb90d4a3e3476c0ca83af0eea203c40888471016445e0bb9095062e0dea55fc3bd222d18963128adf03ae2afc4f689d313d649944f94abf95ba2afc7d1888b1ffe492a55fd1f10f02))) (q (q (ReplayFast.packedGroup 6 0xe3aa25c70b0911512681c855ca88f13b44da5441877a5102a22c479099d510e0aa813923e551060f283ec92cb07f410e8285050624344b2543fa11a1e8aa1ecf9320c6183c30e86dd0f3150ee1d792e495db15ec2be93bc94bb05548874a4f874a0e845764a45948a293c52e54398b4e14248435437914e0b94546543588f6034c0dd91bf097950ce17682e715194a0e0ce8781250550c671685f91e2150bea138e3ea85b051c0a78026a85706741e48fc2919721442dc88caa853388c77f85f91de9509e7b485f91ead509624c8f04a2d71f148b5542387a21e1ca0f5421843a231413d82d4a83f06747e0541d833606baa0dc3fd0a761642a0cc5cf0a72430a95dc01d0a7e4aea2f4c5d30bd1505ea0b8f1d0e763c8aa0bc73f0e7a3c6285ec3f10b4a460485e54159a92150c67552178af6485aa09c19b090a02e2a08c1ff03f60d4aa07c5cd035d50367798efd0a86377a527c3a1149d502e32184269dcf3b9c79b83711eb9502627b84f309ba270a03cc5350baa200203bc077000201e2966d0fd2599501e1eb876f02ca45ba0c3c1630106061aa02c14b036542d6844857b21694b8e30692e2a33f03b4286919ea8071bf47df50dba1b606baa00c76f0ed20c329ffc5a70a1217f29fec5790bf94a4e2ea9292949f0e7c1d18a4ea02f0abc80b53fb83be425a9a7c23f269d49be3e6926e88ab165c22a40df83aa037a432c59710c90eb61d383aca7770a3c9a44b6d96c62db299fc4e7267d4d7e320900aa66300ec99846098ba21822401c32f26bd14de29b8802825f14dc09753378c9a4eea0f8c485266d07360b681cc807307c401c440d806a10328c3c5950ba2461a9eec5a10ab13c9e0f19360909316a4793437b86f62124423907b119e4f729fcc815037d4bfe26984d108724bfa9fbc19703a606b2823c539208d4fd629c84cb8b9e02cc26553f383ce3f829f8c05908b610f29a1c47b268544a63ba9128a18f0f8486352c583aa065c962481183ca06cc8848013004a0544408928b8fa24c72796c3c5052520460f2801327da184440893e30db640f4796879307e93cb63118025061e4a2a408c3fb03ca06cc0099109004a05440d7819102724c648838f2d07ea0fb43c9839d218a23fc2c985a311de44f40aa8811101605dc033812b02464fbe07685289e5b079400993ed220e0ffc1fe86111e5a0aec15f83ed05920b1c64584d5024e048c04b8528a7db07949f5510983ca43fc1fd83f10c4618443b09108a7d70ee41f653a987f60ffc28f84aea2134fac0f083fb07e2004c308903d19164ea404983f507da04ac09183c309ae1cf407686db0fa214a48848153035e0e740c8894d11fe49a44a453eb8c46009418781e125154ea6009861105760afc645809327520fb29f4c5a121894f9e1ff83fd0a2203b426753e587f60ff430c86110b4e148c236846f012e1a229f1c3fb07fe12ca7bfc5e1279d236e1fd83ff09ae13cc25688da9efb3df478787151efd3cb63088013207a188c012830f129e24ac4a089110d660e6479683151d1d4f8628c84aea7bf17343cb53c18a4a4f02120cc8704814f760ca93db875e4f663d193d78ae206f29eac201052e0ab473343818702173a9e9c7810f2d3ea62d583fb07fa1a147d453d18bc614ec1fe93bf8ede4efa9e7c3ff0a764f360ce87810b9d484e1d79212a7971414933c3fb07fe499a9e4c5af097d0fc62d283f0a78f1dec2f193c587fe14ec9e1c1970b9d12862e984db08f6128491a53c187f60ff404a85ab08dd494626c9250a77f05942c85269a4d206f29dec21d07920d529ddc55508494ee62d490f2a147428c89a53b78bc2177c9db93b915ae139456553b989d213ec56453b78bc2177c4c8898d09c22622846c5b10b724232550c1e108512a3e5508a3107622a3a59dc9a9168213c459d53b58dee1bcc31453b3895640e29d8c21d06a54e9e5e193a7182d4ebe0ff81fd07214d36027934c913b07cc44e53ad80ae026a9d5c5d324894ea6163812297bb0b1c1c842718d3609c25d7cbdd176e2eec14f8bae97bb4ea45ec82a517b94ea615082ab17fd4e9e1558bdea74b065489e53a38c8a09849d0c03d041d4e7e03a939d8fd6207a9cdc6150db94d5e1479356a73317042df8fc0a023198c5d3c73920212e865d08bd9049a2e9a5d0c253048e2e829cbc46b013d4db63ca936d0f314e564ba89a38742268a5e2c0d317892f8e58a8a6895cf0ebc5734bd397a62f6411a8be297a708ec1238bd297472e8c5f18ba7046e2f625d1cba3046608f45d04ba3974609245e953938d261ada9c8c03b013d4e3e2df92caa2fb1d9c8be538d887e122c294538b8e320bd29c4c43f0a5129161d483a707462912959d2b301814e1e3fa9048a70b1fd406053838ba249129c0c3af154129461d18a38875b0ec41d68a50a6ff01349b84b1587562c529bec33d2065206e40d883f05ed02b60568272a6f71a6c13953798e32195c33a5377809e4dc29bac04f04292a5e1d48a96a6e7013c10c534b800a4d2a9b8c65b04314d460569350a6df1b1c314536d8da21f529b5c04f26d3196410c5367911648d62ca9234a6cb221c416536392fa136c4bd53618b5242229afc32706563a429aec0350812407c061535b805a3e429acc7cf1919405e31b9355202e1ada973c65725cd4d5e0559350a5cf18c497393558066) (ReplayFast.packedGroup 6 0x47aa20dcaed033a1e041c7828505060e34a52841b0f313fae30b809d1fd5106e20d948caafb028c347824088370c0c866814f218a106c251557b8a663a2aa46c781071e3234a4694daa8c303cca3055798db655de46181b0aaeb172c259522b8db606c409c922b230d55ce2c58064a4af04e492b8546aae308ac16e556daada47a627491e8aadf034c8f4956d8ade1302a21d44302ed5206a678783290155ae36c82bf0ca212caab4c47d0a024872ab3c3d10f755596367847d0a0a318c99d909d264644e298ac8131ffe21e444593150979558e2f0933b21d155362e484b10a2e17342e4954d036147de27485d30bd6222c7ff887323ed538699c94e0a1d318a47ea90e8aac316cc2f551f788f6034c8fb52b9881e12ba8b2c1bb23d216cc439888b22c9469e8d3858b25714c5e4098fff10f2222c98b52b98df24ae28d3c47d0a0a469aaafc7970f2a1b243b05327a98a12ba8e7c4e1239e4c9aaaec6df2a05551610e9544aab710dc2c851b3a00e46cc01355598ef61f0c84e51b78a32025c2ab840f0eba11c433f91b71219555e10e8262aaab19242135553833a4eba58acae7162a2bd2aa7d3f32a9d55461098218a40b1dbc902554f8a3a06bc2e5920caa9b12cc99bc043266d552e1118064aa930b9c1f4543d826a50f2aa3c4f90be1551613482630d0240f2aa1ce3307ce390aaa0c88b215154fe17b905104292a5e1d08a96a30315648c090cca8d30f24a345227a44e214aa9ec15d074a0702527c70b0a511ca61d48a4e85ff0bfc3944b1f87420ea458f516ba1e615ec8b5553b8d0a1f52a9cc75d240154de11e937eaa6b0f841f28e22a91f05bca475021a85a4082a99c0cd1f89431e8638e3aaa6307fc0fe8388aa5f0104a36552d8eba5462a95d0ff13fd54a636982be88a310ac26c8450963721ec40b81ba962f2c5c27c84e1164d2c5e58b84e7163543e62e590f8aa4f172c0d75525a5e2048a833cc4d0965017e02f9066a41b483425755238a3a08123fec7fd022d548628f84b4a86f21541f448a7914e50dca198980aa3f0654909551b85ca0fa220ec41d2a35547620b951b919a4c2c0234815902a06f2908c4d92421546685894ceaa2f103c1f85515a2a246a290dd3fb0b4a052c1f8819b0332107401380872435544e2bf85ceaa23209c9b8550f87a249da9fec50327fa45faa86c19d0b9d473e8e7888ea91f1dbca47550b8e16533a9a2c19507424d12a84c3f1217a052c01f818495cf0ec4573550783c643faa82c7c51e4d540e3bd94ceaa03352c65381011b4153fe1e49170a4f7026493d51598ee24562a72c0d308f65392a7ed0d50f021e5c323819d29fa44443b04ab785d62adaa7ec647275e53ee30b8623212153e67e990d4a9ef1dbc1e69224a9eb192420f54f382ca062aa77c5ab03be052c93a818707e20feca7754f18792507aa77cfcf27f553b60ef9404a9bf11ec06994dea9ab1f3428791ac9f7b10c428485a71f7a11b432694d50f3153ae41387f2a9d308741335445819a5112a73c5a70a1217eaa72c1c1237e537a944c76f07ae4a227f3c7871fce538e1c786af8d5e122224ec4df093953867ea85cea9bf137c25e522f89e211ec917525987a24962a6ec5a1219941661fe9058a5971f3496554db8f020e3c7e182850db9536618184a2a9af1f2442b54bda27252f27dec5090862169c7de9438a9ab192431f846ca9a7100c2788e490bea3deaa68c7f10fcd533e3b783d70f81496e3b783d724b553360698c52a5131f2492d4fe38f921be428792891fc617eaa65c801101d532623d8078a98f22740269072a98b172c0d854c38ebe43328a2c75f0dae1e6285fc77b0f86451485f54c18a1a3efaa5fc77b0f864b2aa5ec7970f2a1d747d64b5b8336173a2b3c47b10e616ec2b39082961f2d6c58783a916612d6e1d083af16b552ee30886190d11506e30c86230ee6506aa5cd29d0d0d50460cd85c702ca5044a0d88c9211552de0f083f4a2df45bc0a1821d242f0d541a6876b061d45be0b2921722dd47f602291fca96b108402181b2a9674c8c20f54b183d252be3e883f4a95b183430a8688a957010464554a983320c42a53c04128dd52961fd93cf0aee4312a51c135061d18863b8876b1f59184e30986210db947868f0808504d552863bf8286a51707a4945549f83360a1aa4ec461119a108aa4dc6b305d202fc6a25499a0c60e3295ec60f2579525e3538286a92b01f41118262a92309ac4869490894707fc180822c893f127c2d784a2a9273fe40d8549184d6098c3318fb0a2e7117c8b9548f84520d5aa46c63f131d522e0ce8787071d52260208150a90f087c133548581a612f2a41c053013552063b7947f843a51f61a6835502d20c3aa3dc22906a951e6385852ea8ef055491b52b5a0364ad2a3ac43508e951ce26d9310a8e31da47c9546f8c9640f2a36c64f191551268109448a8d710e426a546984f20b6aa33d2dd0f2d51962f08431208d518e13c82d6a8c303e4013545f86623aa28f0d1e104d551760f281b2a8b7079488354038a16500aa2cc3030ec1515e3608628a05b15ec81651e1a3c20272a2ac3bd07d945168a28796a3cf11cc8f38470a8a723340c5522d81a648b2a28c649254d513e2018f7aa89b015c04f519389da100c8c985eaa897134426a84310a651aa62e786a928953f9e2f187871fce)) (q (ReplayFast.packedGroup 6 0x222c3e08fff10e61b7cab6518b8b2a0c9c194918aa45750dc44b441ba126106a912c42b2629479636984b2a32b0e6c1f451418aca158c94241a18752068284fc4e922f539b60df81c10b7215aa55ac4fb2151289627485ef22f6222a4f6c73f0e7212d24f2c6d30a2e12c245ec70909a908b60ce822d0bc61e1c4f688bd144a0f349028a270b2a3e8c446867910fe430c8a8870713c922f64f6822d117a07947cf8365079a079443f9277060606743c393af027216742f1925d2a322d5436a91952315289611683bb1f3d27b645e81e5045a1e1c0ce85e30a72173c240925d10fe053c9d78f9f118a5602465c3d1244922f611685e7036a0eec0f7422d845a0d9451688bd045a0d941d48ab51cda15942b18595144a427c4f6839b05ce205446583e89cdb08b41ef8365117a2ad4736509f8db64b623d3cfff21421e943d385b927ad39b62f387d51f96289a55ac8bd045a06d42f383df03de0d941d483df0bce1f5451588ef11da1e048a08797142e1b6c2cd89f108220e6caa448bd845a0d9445e887f0272289c45b87810d9e465245ec22d036a179c1ef909f03dd10461d4885110a622f485090c1254615aa116c411141a1044970822c88530aec64a82b685030aa468b422d83ca06740da8961145628b447788ed09fe21fc09c82812186289c2ca85d11f46462c93188910eb227ec45d878124560edc3cc89f1071a1ac436a86c305d204d418187270e5608b436f866f2b2d0a0643f88ed11de28b4515819d029e051c3c08429076e0e341c78ab50db609fc140959d0f312ad63c08147029e23b447789f12aea1e040ce83b7071a0c0c29c8baf17be182caca44298f0206744fd83b108521b6c3cc879720c60fac1c644298f0207944b089f12aea0ba421490d520c6497a214c3eb1de20c94736441b911617ba208c41110fe10a420d4965804a004c0a844a3826a5222214c1e50b3a06742f38b610faa0e2c7e5878115e62d543cb85392b161b6ca5384a7158a4e9c2e7441b90fe10440ce85e7036a07bc20d81390b3a05544e88b9f12b61e047cc888f101605dc1ae836700da2c1c55e8b79076e0e341c781350606259220dc41110fe106c1c581b50bce07bc09c859d02aa0674a2c888d111e19e4405817706ce019c3c08ab507d60e3409a815100824a842518428956b563456d8afe89471e04aba819d275e516444888bb111a19e444588731ffe06d42f381ef02720fac1c6838f175e4f3c14284a30f321ac436a8ab5212208ac3b8826306aa2aec4c1858309fe173c576847d15652ad64cd8a91160a0ba413584ff23c9128e3ac874f29224a6c55a441b836a179c0f784a30835435e11082688947053c0ce87810db64f8c3cc87970aaa1d743af83eb09660e34240847f09463e4a6f3d0d702ed2f7e92e85cf090211fc116441b8a720e2c0da85e703de06741b387812aea106c86a87970eba4ef45ef85cf094e562c6f38ac097bf305c1928bde9bcf266c7c982e91bcd4ef656d8b0488371e04aba838b036a179c0f783eb083616242c38baf15824ef4546441b833a1e041c693af028e053c29c93cf0b9e120423f847d083656742ab87990daa53642ce8af713362bf4036954701a6510aacec75d0ebe08b4831441b8f0206741c68abb160a106c181875f094555d695594a70f3151667d185f1172e13fc4e45149972213fc4e34411ab5607940ce81b1213e147c5b0959d0f021b3caba83c9071a1e6425a841128b1427e0ce81b10a3e1e0484f91492ae93386670810d1b3956ae0da85e703de4b863c092e0ab5313a427089c920ea26daad3c53f0a7a0c32a2fd45f1eb9569601e92a883871e943d385b90ae215b40e155a38c8a097487355a18eb222da3b3c80710163ffc4478766a27b430483d8767a5d216cc89e438b8b3a05541d8876724c642342d9838a9f973e8c7e5958cab3f00bc004559d8b3a055457992630b6616c42e88aff0762566e3b3838aa433486446951b78b2a46daa21c155111e202c4458fff28851bc63c586f12a2545ee4398fff01a607040df856f22f556660aa81c0aa27178423e85052a2645fa853c4ff214d3f9e2f1819d0ef614e42e783cd240a1c2c7f350a7a14e17c2ab8c3c92ae24242acbc00b002618a43b8822b0cda0b7421b80fcaa8b50acaa249e582724f3c1c6838f06064ebc8488301058a3ebc0138799007601043ac864104824a6c13389e4ab2b0e3418193af21223ebc3af8798a4bb14ec92e4ed185323b42ac9c43b2391470e2e88fa3111a19e48e1559182fa09a2ac7c4ff0be1563643f90d5027246de3ac929aa28314642d1840f20ea155c8db919d228201fca16558b833a06c40a7814729c214e43c090d5275e1d742aa8553095e46742de83ff004e23147d7877108761642ac4c165276149061e6819d0f020e3c902876f02ca4902ac3c6110c461d82ac2c6cf0a2e12b2ac1c53d0ec156063b7957f879a4814920838eaaeb147c36784b5266e1e62a7dc19d0f02435473193af29f61d827e8c0831fa1553623e84d0aa371b6c3cc54e1896a12c42aa91dca4571b6c91586090b924652a52d575036152362e88544a22b11f4a8984d4a1f30e5ca8d50e98da643e2631c5390bc211f4282933b29c11b2e2f091148d7f178423e85052676318c36586bf21d142763e786cf213a55343cd52b988fa140495c4aed81a6) (q (ReplayFast.packedGroup 6 0x8b45014bdf832a1dd489985f097bb42847ff8e6c971707040df85652ac128964398fff2add2566409931710f2158426048938bde17c42d793c8834303fc0d0889309d255648a4489392b2289444992351716545c8548b6e9127224c4ac81e1169a0e840d0888b112e3ffc42a91ef15fa501c55982eb148b0e541f44a2583421dec449895917be07841d583a115e61dbca6786df253647e49d34893834225640f0822d16262ca427480d3144a45ec44592351656545c58e8893027a16cc0df4a258ef6034c27483a515d61dbca6786df2536497c43d88730b66205c44581bb0aca17c20d0c95903c208b475d81a109d228920d0c95903c208b475d8a45032a2d345c9877520fa06842e8888b17162ad47e54a2583c229145ee8a249d772cdc5898b291d2b0ea4731c4e917bf45ec512c88b144929161d78a4497bb3ffca8f917b148b0e845b0495981fe179c0da8958942b179c0da80ff02e625660f78f2d019d255e8ab93a492ab1f1485a47298e5229124a3c595291924a63b59200924f165c94941878b56061a492c73326bd236e1e4924c8f974bdc87247bf89fe236a382c06d222d1bc68ef87be8a031f2c8d34301875e065406984e924261ddc98a413d8b3604f20e1c40f24ea41d42d1919d0272051c82c92bf02ed04f627d80d32449033e0da85e701fe07bc11680cf027a222c7d18b2b128e25245cc9299075e516451287cf2aca2e2a09ec0cf045a3ffc7d781c3027a0c04a9986f0827b08b40678faf038621cc7ff8a031656249409e81550b3a1744446847d1f8a140433c80cd24ae47ca0e1cfff01fe179c50a8e6328b2223c40581c30b0228b45cc815521e1070e07f85e7142a5164447880b14062cac09f8bde819f08b47d780cf11162ad438292b9124a0c0440b88d5124e28b45108a2b075e034c27486e10385249e2ce8f990be213a45c8492594063e64599470596ee3e6450b40cf9f5e08b47ff8873019e4ae409e83018e0a3a5209ecb3716662ca427f8aec819f3ffc0da85e701fe07bc1168e630b362ad4447880b06021c145ee86f123de3a5406680cf01a21604516895712b625544ac815500da0ef48768177212a0d9c09e813b157a1f6c75d4581832a42847ff877527b50c061168fff1cc62ad4447880b09f6166c4398faf036a179c07f81ef1406249c4958b37124a24a41808b330b022f7c0aa838b15da510c59480cd019e0344197813b212a04f41b383bd0fb62a5475dc825043a085416e834d1d761c0c384874f22493ebe0da85e701fe42740f74e959726476c5104e6396f2285c8ed8b1c8de306540df81bb075e1bc25efca030b0205542ce817697bb47bc4fd91db160d1c160698195242606ec378c1551459160658e806d14050c065018aeb07162cda116c22d0b02077c18081e113561e040ce835913361dbc0b2957e8b0308b40ef81e10602160235fc3a90dc21e9a2c0c781033a179c4728581138e1b2c35f91110a7a1f5486a8e630ec116064e889ab07521e040ce85811116225c84987a710aa266c37089cf0d9e0f24a158799071a2654888839b1fee3a541f445819f4627240a595172b5242a44db4301845a0c049208bdd0602178c9e7819d0f024ebc11686f10d9614fc29e85810e0a1bfc7d78e630f321ecca4c4581833a1e04116830117ba1bc4365858111951bc62f19111279e55640ce8781275e2f7c178942307a21bc41c787010596445488d83a51de23664069839b15b1446e57e92a115fd44563d78e6322092f7e5828b9717220e9488a46f1833a1e041e886f107192f7618095590f0208b40f08b5d17ba13fc3b79205274e1b7c445887325361c2c5a64bddaab21e040ce8af316ba057427f93a711163ffc43983d117ba2d34365870b24052f763c0819d071a47a436f86f18f8251c443f4301845a07845ee86f10f0206742f383010bc21b2c9e785390d7e2f7a5eec6f117ba08b40f0819d0f024ebc2f393e327ae178436593cf0a7a1afc3ea87970e123eba35fc47d0f024ebc35f46f1845a078488d819d0f024ebc2f38b611272470c23e86cb0a722f7c35fc6cf0a0a1bc435f87990c9a558a88dc22d03c2446a8f5c15d2b35446e3c0819d16c22bcc8e190930d96222c29c8fa316a94456274909f26cd2f768f58781045a07840ce85e717ba0c0436595130a722f7e3ea94fa860308b41808fa3156a2f7c1d494369f97545c5b74bdf9732545c5bc4301845a07843c085e7060221fc09c814b1716165445b8fcb0eb2446c3ea4301912e1ffc445819d0f024ebc2f380d309d2427c1ce83a9071a256c181830128562b94172811706c6019c9de8abd10fe16042c3814917be55143ea8e6297bb1e040ce93e327ae17843658bdd22294f5e9eb888b1f462ad4a1bca2516de545c5c54a2581a613a451285f10b6616bc2b081bf237e52129ebd09f27ad4f8e1d283a9160d4f5e5c9909315f947ae11681e123d52f76ad38bdd07194f262b28b1aa77b05940ce8781275e0f241c78355050608a4845887ea3d71e040ce85e716c2470c36595132ad214e43ea8b3d16aa166c7e551c3969a034c27493a71116470c7ff887323d62d729d3cfa321524b865aa95171679470e3c086cf0f321d648888b550b2a470a951c5b30bdd4a862e8925e9637034c58d84bea537034c9e4925ea50b1c2c465525f81a613a451285ef073a) (ReplayFast.packedGroup 6 0xf6c9625099aa8a426289dc581227543d62759236947f43d4a828ae521ea2b344248ac521fe4ffc9f99335199a4b3451f8ae12a0a475251fcac515a6262c5678a3f05e21b840b091611fba0b4c71752cda36a135c570899515b248de1d481bea3ab2b0c2d485fd09ae4ffc5628ae514862b641d1877502c21b847ee87a5019a4b322dac16128b106fe37085b501a606fa87acacd13e247542d390f527e64ffc2fe90f315b22b1426b899515ca48dc0e0c15501a60ea42da81c0a46f0d7c52191d3158128f687f8a3ca0f341e43d251d5a3aa2b8287acacd0b4e43d2312c42b0dc2034c3129236a3e711ec2dd91f2a167167c859555fa6164aa2930c019003e03f49d3509d916242724c4d261131613b44c44b8b87221d3caaf413d81a604f484f8b8aab2b07941fa430b8ed20c2a75dc02f1d752b464048926839f075c1e181ce95972b2c2708ad095972b2c26d8ac6ab1b03643fd882aab17173c3bd8fd8ab032214374557f8b4a431282bc03720ad55be14486aaaadb013432c8245043555a6144803d04154d9632c804f26c938862ef85e30fa9386e32c93649c0700fc91942959c420a5470182ab1c350a5614c82951c1138861448e21294e06ca710d5691c420a6471f556985620a7470d5563892626baab0d5632ac155963258cc32891558eab182a5051e386aab1ccff051a33eaab0ce1719fa0a647115559887e0272aa7c755061d552636893d2aa8b0ea43d34f79999611247bc5535a17a10828dac1e3236916d640b88d5102621e406986e10b6915ae467880f0eea15ac84055338b46028aa6cd4d9124d4c36022930caa4746142c8551d829616940c555198eea1e9285ad0b524693f363ff811700ce3f32075c16103a603ac7ee551383a6065c84b541b8bca474ca0d54fb83a6058407d8fdca9df1b6c9e954d990fa21cc90852c78346173a378d2c70de107760ee90f4a9334fdc0b094590292050c904549183c206ba06fc19701be06aa88bd11729de42f2a46c58b08dd481e36d9206a90b549c259548183fe07ec1a64ebb8c5e3aeaa38c1a30f0e0f4c1c752058cb61a6c902545983a63f729b2c21926ca19ca6ddcdbb1b6211246274c39805e30e2a21c40f095950de1ed80fb0f8217242e684d50b1a074207bc16301ed41ae80a86a720d60a1a9f1c52f0aae14c29edc3a507422baa1c9c1ff03fa0e4a9ebc53d061d07360cb81cca7930b9446f53c586b2266a9dfccfd0202318280fd01f01914ef6224935ca75f178c9df53a783f607f416c46a98bc61eb4354539d86320cb473e508390e6428484187a18ada1e829bec1e121d54d9e27985ee9bf73d2419283271d3252ac6fd43f387860fca93fc7d324fd0dee3ba8195075e0dea9afc0fb09114c5e0d19316a6ab08744c795a504d14ca62cd9227a44e0fa28cbd1970c514c5e1e78fc2a62b076487d52e183b24222960c3db22c146d62d485fca16b42d4445441190a2104440690a10ac646d295fc3cb22c1479e1ea91e6a547145c99b52a1833a3f0a5efcbdf0b02222a94dc179026205424aac1d912a9493e92787c0a39f166c21591cea18f54d4863529387720a1a6e2cdc51b860cbc7204dc5864e0ca46e240ad8d2e02b236ec2890db9495e70e8e3b06da0dd470d4e1d86da0dc470e40638cc6018a926c6d30969018e031822f00c21642920c65b04664d32918c2b5274548960828cfc9ccf0054006809a9a230a5c73382b10536344290dc7152725484e3899392a34f00bc8d38074907320b441c92058432001413952038b4e17ea900c5ab20b2009c041846ea3f30f0c96043c78a3a0f1c0d781b30b96010c25751f390fa249a1e3d5232a9d0a4e1e38292a3d307547ee51e782da03ec759c19703a107b60f693609d0b0f548b04237846e09247594defa3ce14ca6e9d1e91bde374c18e8e849bdf0cc418d8deea3d33a4c6fc83211e61477e65e84491ea5470e21984729f1f1c6438f8f8ea34f4e7401c5157989a322c3228472822b4ca408a426f84de410c81951498042007c00a81e50f9544ce64a82bb041544ae8958f1d0e2e3c5a895c71b0e323e0a892c74f0615446e0f3931ca22f077c90d5115809600ac0808074a1fb18bc44e840910b62092156c2ad058e0ada156c041192a0b1c15d4281855a0a02878c5650ade114a797c5a32a393a0e11d937c97a32f4474183251e5d2f4618983151d212f3e5e78bd10b9d43b62f293c4a1cb05249a350b590e642842da4e75807a084272ac24b26a9347e02b825b01410ab61568d1f053e0a846ad4d1f855a35141558e54855b0ab415782a31a750a0668f82811a260ac472a4281854e0a0268fce751a3e0a94747509d8cd648c27e5c77b0f8a1e52449c3df1f3d1f5e0cb81d5035d05063eb81408f53174c27a85ee8b7322e445f8873218217bc2f885af0ac212ea2dbc76f0f8116d626084bf0ada16d2261c4e9144a222c9518892837f07040df856f0ae216dc2dc84c321fa1ea25c5c88b17153ebe0ec8fa09d7711242044bdd856a51ba280c195074206fa1e2c3a917b9033e1e280cf03c22ad47d192e0878b0f140f0888b1ffe06841168b1323de2bcc2808e6d8e16540a280c22d162616045b043c591163ffc0d08a1501fe08b42f381b503de033c73691ef078a03fc28089fb14561c2cab48a172902279c051868f05de01bc8954e6d942a))))) (q (q (q (ReplayFast.packedGroup 6 0x33406b80d50dbe0584203840506be2474a7b895b0dc61b941d4943f0eca1e7c83e819300110586477859d28e6222c43992110dbe24e42e991cf00e22404a7f889280370a4c00d4025a4ba23fa00dc01b02c223fa00dc025128604f44958021003606d407e88e511de253418086df036a0a5c0f78bc5279d0c060aa80d309d225648b2429791ca23bc1dd895b01a60ee416d827912220a5ca7f838b12390a5e47788e50026006c480809b00d60b84623402591ca04f4495894307f600940b088ff0526253427483f1129248d44458a25213e1b7c1ce8297123a0ec44ad88cb280249da14bc6df29ee256c1d4937d12710a4e09e93b91255058609e925d125504f60b0813d129e0c0447f88eb129a36844728293052e23ba149c29312b63e6444590a1226a0efc48e4301827a253c0b08943032a0c044a681e9251621243e8860124fa23bc26b893f02aa3cb44ad8775127618944a092c311c90c060ca813d129e250c27385eb12b61dd41d7907d0b0206fc2e9888b11ca250485493d5127d04f64a181610dda0c0447783c3129a04f47dbcf2d12b504f62ce83fb07fe0ebc8ed8fff111651cc4a093a924ce561447284d7027a24fa180c3fb109225347db8fcd123a0f044ad83f12212252447285d10b2a0c027e6c849129a06541fd83ab02ba49a41f889488ddb1bb447f43c382c207a44a187d3078643dc880927f221a24fa7dbc4e909c223949e0893e9f5316ac1fd83fd08da11bc04c94ba9b4320440b048eb82c221a6945958703d21f4486d46ed82c21f3c1f9c1d707e50f0e0b087d307864b822f5cf2d02c10a5e45a816083970fec1ff92d4838316ac9d74161838225344a1816109d2139c26d88e5129e4ea44a04161927207044a68943052e058447786ed12923e8c4458fff217223fc44b8855214221cc2e885950396256c3ba83a324d621a484d856d129e24740b683d5258a3acc47280cd21f212f4488847b23ca25020e5c939038225344a1829702c223bc37689491f46222c7ff90b911d505863768949129a17442ca85ab1b42253c7d493c11202239417584e90bd6225c2748161268a23fa0b0c19702c2074c0e580cd1f9936864a684e7246a222c850886912b64f4448e81db11d74f1c47f41db873e515a0e0c94312720a5c0e088ef27e64cd4a8288e5129e256c0ed90f511fd070649c829722424f944728943129e13ac47587c512b6070447f81d923a60d7c48e48eb92720a5c89093e511ca253c17885a71286008400d92e111fe03f40698da091a31dd41d186e120f11bb61fd84c187e20d9447742979272250c14b84c111a2253c4a6893f0b361bb4477954711163ffc85090b910d223fc9e3895a91a324e414b84c1128625344a7894909ce48d44458fff214221a44ad93c728ee23fc47290b923de1404477891d019a077c9e88123030206ca28dc5312419130626090ed03b2503a260c297129e146c49c8943127e256c47f842b09c621a437088d111a621e483d84c11f6e476c069894111de4374472451b9272541428d836511d5146e28d81e70f8a446cac390da8a374f1ca82801b1286008407e8013003602743e288ef11fe239403694cc852f0a5c49f915f0f9a146c7ee8f2711dd3f764a18fdd221b10ac4a088e511fe13648c94fdd8b3e250c0ec92e10c024c742be84d71fba03344a088e5221a252214bc93f129a0a5c4a1859b28e6222c4399343019a42847ff85d3127245748f4891d073e44d44ad93c723da23fa8f4d59b11fe05b48f4559ba48a46bc4ad515d929a0a5c4a189390b3651cc44588732686428406688e528ee4f1c4ad913522ba247230fc16d1d650a5e4a0836b0c3e00848f282871272004c30886cf12220e5c81e8296ab2f3b8c77f82911ed1493628f924ca8ef253447f893f09d20e8409e5435a7ba4aac9f451e587f60ffc8f25193832a0554a1a4e378b2a464a70ece3b1c3a38da9f0c19528ed4f561fd83ff27c14e7644594729a234f546884bd197a20ca49ce5219a43244d24dac4e909ce26d249dc47b032a17648ed880f102601e443c89451f6e24ea434c3a328f911464348450a8fb1dd437087a4a8af06544f7510d80da443292ec78124b9146e28d9266a83706741ee41db8b52076c0b0941aa4bb17940d1925ca773177c9e74e7584c239d2376c3fb07e11bae37586070dd92cd61d08b34906b1b34a2b4277876a20d413b46ef896e1bba892c76f0fa9415e316844920ad063e3a79125203651f4012818ea46f1a5c9dd46ef8d361bba8dbc139236d44be0818c2ca21b10ac201847b08a244bc25e50838dc2420a85ac4e70dc242d20eed23703ba1f4422ac3591589077622a910d27722b140ee83c38afa0f0c7d7545986be27c29dcd12d11254e4632c826ea46f1154560510da46e07a491b845503c62b1488689f0a46f115491b8ac114864ee4572917d114d48de22a89f1221a52c4562510d86be2b0282cc47508e2104c82c445588aa27c42ff8a3f8fa22b6a453d0ff158517fe1b28ac488ab078c2d485ff109248dc0f18a3f087e34548da8f270d222a3456281650b5206240c68455029201ec02b820b114e3ac411a8e7288ab078c51f843f1a2a05942d4910d0312063409c8067272243745708add08aa2b52966d553236548de2d481e302ca06340408189029248dc48789111f9d48de0f181aea3ab) (ReplayFast.packedGroup 6 0x2ffe37e800927692fc636893028bb31764a644beb9d9e2fac6af828f1dc12fae152828d1a692eee3278c8b04ba07e4ac392e31fee23147288352976f2edc19383171dd12ede6ef83131bb92ece147828d1ac10a7614e8bff176e0a645f5429d853a2fc41528bb2853b0a3c1468bba85370a6c92e8d33051e0a72699d25d1dbe0a94699525d854e0aa41488d2ca4af00f4a37516f8b4a379276ac16522dd379635592569bb70a3c6ee83191bc9375e6eb8ddb062e3b526ebc32f0632375a92bd55f2189458e3be916329414956306860f249f458c143510d84ba40c2494c47b1251437e089810719c142260ce838e9c8319143444e398e0e1db446541bf837e422271ac4ff24aa3e6208ac4ff022a3e62703c7830e9a1f026e2d067035d370e98e8f2702a137066e08dc31c221f646df4dc39b8a37066e18e351b820c941948e072a5e38e26e1c31506320c4c18b8e411c1254bc6e14dc19c6a0c9c6e050678b9a4b5a830c38920c20e3a6dfcdbf1c120cac6e14dbf864a0c9c6df4e11a1be0ca41928e109c3b172c8334aad955a2604279897a955b13fc27a8aac9b8b38746e2901b001e51b270ec0412946183c6454e199c3a495c886836f1c313f460b18fd08f6b17243da84d49ce709341298e72a487222c3d451919f2e05548c8485d8c6a478442e86b8a47f0b9416f8982a47b4f6c526839f14b5132e26581d0a4231b5425951ed82da0f5490551e9a7d24114a6e4da187a636828f2c7112725478631a80350811473e7148c6b021a340a411c07310464dfa7eecfdd0fcd46ae31882511f214626305939aa2d309148af51658db6436a8afc02b298d220e00488830e19457694c85950b3228a2654cff51c9d0dd66578c9306ea32a23c2c7830f0a42c49795147a9463742893cdd129462f42886d2571c693cc67a4910d1e61446e0fd81fd05ad44361ba8ee2a213190c32090c4a1fb003c04f50f585a23af27bfc53f27ad30967bf8008983f0f3c9054bef97de307c61250dd821a032a82dc4612331410e08182f690b3216417b4fb5858209a2605c2a9181527aea2c89ea9f2b18d4663c7150d26126435b4c2183fa14f429d86a7224d2fe611f936a97ef08fca75936a97eb09941218a8c97e714e42bf85752aaa53d401f847497df124c6104be98cae18b412a8f9497c3196c8194bd584aa4e2a5d8d01f198d2e9643087f70195216e10995368c1354dc11e8fb48687046ca41421b97de2fa48218bd50b8e171429e85390a7e160c2ba885b071e0e44186833906860edc5f083e7176241e409c8bed008205445d29133031a077c086826903c6272419490f513522fcc304844704352fb62e385390a7e00f40a8817d035d216e5f7853d0a7e2fb210dcbe9021a00ac86e8bf5047a01348218bd503f201d43f287e70426216c10d95370caa180c5fc840920b62fda87ad04317aa07e429e853b0a7247f481a86ab189a243436382baa1bb2fa411e804d20862f5429c916910561fac03a843f089240d45f94bed861e0c4c5f650db807e5552867c6310472196433a50a7887e028a843c71b05ed41f631f873b0d1530e62248c38a0f3171c0d8505b8a7a14ec31f9242a0a3012c083807497ef12645fb5043864a2fba7eec7f101853f3602784b91d9b4ddc762c82b0ff6036a694c447092625ec34289ae853b0a346ad429b9d9a0a74694829b1a750a76158829d1d893b366a28ecd05323be260fc499183d308624a8c2096cf13ec27f8b669f5714e42e74eb18b5602648434b6596ca13dc27989b296cb26bc27f8b648f6f162c3db84cc9bef170c2664dd19ba2200c6e5832d1bed397632087609ba3200c19283291ba1395e21f923290630854821883087071a6c055937f208609ca1c0c38307013956015810f00e939463b5905a9c6f505469f4da1834648f268fc62b0cae1ad48d5867488230ea42084cf58f0e559a61cc02f21f92f7e1d08bde852f167c14b4c1b854239525e2c5d31c6d007e010801e815b0a440564aed80ce30e207bc1d301ed2b9e01e8d1e91d71e244754a2587ae523a4e2d3e700111abe05b86ae930f4f2c0044959a74e55c24a1c5c1282125062758aec8acf17642b3493f8016478249dc1d5024d24a62ea9188803f007c91f49018b36551a475c76b2a71235e1d48ae691830bc440a83e90aca429a43bc22b06a921263c489288d7718bc24c840d0e3e217435d47ab8c6e3e42121c7ab046a08ec1218e728f571eac123824f1d611eae72b82551cb91e7e26d89c484170834105860d001a0a1a378ccf5063233b2376c63726b51b962c185ce8dc7261c37187150e323942371ce2d0e2238aa312cf910c064dca2f5c2f520a240ca21ec43f08791016307914687ef3eac2c790ce87871c2ca1b430187b61c2c07d86f1286e1eac927429789ca21da149c781259506fe2bd90d2832713ac0df413d84aa093c63c4025a1525514445401b8b364844439939c801304f44958025027a24ac87f8009003604f449581e7045a2532004c01b027a24ac004816183be43fa004c941128604f4495801b2772253426d88ef0b3a002449f816103ca0754a39893911fe222c9e785e312b60e2c1d486bf123a253c1e485251835058609e90ff1255002687f842b12824ee44a684db0ba623bc2ce88d707ee07940ea9473127223fc44581551ffe21cc85088c12422)) (q (ReplayFast.packedGroup 6 0x1c141b44a5383aa390a4d1c4ef137925d657489a316611c16382897501f616d48f389df953228a24d1c39f160525d607d85b523ce22ae578835d14150c060cb8300902b14bc7ae88151706272c26f8b8c902b14bc7ae940913451c160eb8e4286d31c144ef88ab162a2c7c52990f71e4e1c3c5af897512c226844e893a502aa065440a856b102e0da442388d5161d2d7e1b291011e4e280c0ca83a116be285c5108a1d237e28b25afc50f0dfa3d742fd857909a603349fc81111ac1294e88090f71e4e28345a18b1313562cf452984f10a1e3d7258fca671e4e4f522f5c9e10bd5276e9f389db25a92c564558fe300121bec87b9261217d294e5a189ab167a294c5a648ab9c8622ac0ef80ff0e1e2a045978b591452065458f83a102aa42e440a8369101e205c42388d524b62e74587d2011ac122ae9c38b5f162a05945408b0f165e27345ac8195173a44ec2b5877506f60bac42382fd06fa09b455c821d27621d8c45580cd0216041c16c8f5d197a1bf404c852a96bf496c59acb5906b22c0258ad3e713b6298a529c42b225d27f61258e9293bf51f479689df1501276e1ee8b151e911c1652989db166a2d7c4fe87051c86079c1b2927c902b065440a527d92c2280c515941514591c165068b5d02aa390c0f38b61162626ac2c083af0eea065488791db100e064c2b1880f169a211ca738705167927f6533927d03ce2a144fe8972a4fb4c7493e94b31ea6295e53893a914f9295652a8a56a5ab29a41ee8a47075a3d225afca5313b62cd48d88f9e968b04fc2cc929e966b50445ac4b1f96b22a661af8b0093b751f47968a5313b6277e5ce8b2f22fa0ebc4ef49db93b60d7456d8a4a94a73c9c96a8e4303be2d645cd89cd13fb0bc477f49e1817e35824efcf49077a2c024d1c9bd0a5e2dec2758f5c92cf0e8c4b349758752268a038c07113fa27841d18a3912ea01ac4ef49e194a627844b349fd95322752038c9fd152e2c7c1d4807113bd27f654c8a0f075e27f252cca5929762cd45af4b23a91e2d141d08b2294b3299454383a314b152ee1d483af1621523e1d483af161551f60f48e42a8ef07947215459832a532a9c3c1ef1c854b0e1638f48a07703b440f93871b55233e81d937a90eb18ac70d44bb88f61b8426e84ba8f431dd42ec88cf258512ee2ed880110ea233c3d084baa8970a847044e5f847a397a43bc77110ed47ae1d891ea95332a644bb807113492a66036806b15314efe7ea93bea8872314a32543f8ebe54b2265c5e5099550d664c81011b2d307e0d18c1ea7cb48cc15f51c38d8a3eb448691c290f30884770481390f2204a9dfd281071d2786036806f13c1347e3888d1e8dd3196c37452ff9bba4bfa984c7cf26114ab630592ac9fe303ec7f851e58c5647928b1c38722c53e761fe8f9c837f1f140df51ab805a46aa8f0c49923c1306e3188c1a803f005400f51938b4a4f924a1c18112851aee15486baa25f137c8c9456b875e15aa06fc1d301bd310662093bf020e44ba502c2250699277e50283a113bd21e643c919aa867040c62953b58d5650d23b4c76921590e4e8c2839291b750cc9da82df15c1215e10e88db119a4c2c13146a990ae1aa4a7b43c38ede0f0aa1bcf03020636ba900c77506fa4d5c3d241458d9e145c0a29442a057147c81550758bc21dc4aad4145890241d42078517028a48028cdc47b23353e7630886231f395056178913a8f770ff41ff92f28f0b1e143dd481587422052a08c365145150060b7822306a5466e26c919a810f021ca9253e787ba1ca47a453e5829a10729edd0b111952ade1788ab68727068c1e783932415465e7ea9196a7af133c00453d586ca27729e8c00925e14db62e6936ca79f100c56653cb858e3d1293dc5ab24f54f0636892d8a2770ea489d47e189da1f82574c3a707462ba27cecbff07fe3e7400453b98cee4b4403b4a5594a6100c52a536f8a0645fa7e0c1a3079e3f0236cc6d926dd4ed6a198abaa753100c53548658856136443253a787ca3d229cecbb31dfd4e6e3bd87c0a1a7434c3629104a1631c2c00490b0a727501c5824b2d85e20bb44bf4b258272568258bcb17165a2c5c58c8b1709c62c929c5c29303b9045e03684e5022d46ce3698742834b1e1c1e88fc3034a46ca9bfc163031946fe91791bf2a3d4df6a25852ea6d717242e5838ca68b17243ca53098d0a4c229a1c7171ded15c62b888aaa66b406c7b653038b02222cac785650ac6443a915d22b24f14bf61658124a5e7135400452e18d8e09f415d52d583c2390a969c1d90c0148ae178922aa58f074c72152c58da23eea1a5c6af07010d261a4834b21394b0e1d7947ca533179418683092b4e1d549634ff1879e1bf497e4e9186ca0d8c4f34d239a463a4414f82a11abd3a467f88efc9a473a4473c82a51a454a2e6e383351cf11dce3a68772a4ff51bc954879aa4d7013432c92d2a4d333249b552678af215ec336525d99d605d461951d78f020e42768cbb31dfe3b446a54ecb9d96350c14c8ef6a2d33bcc69f82991d8d403680682fa9dbb0a3c1528edc9a6f11248b44bb397663b8c1528d369dc32ffc16b424d849a39ec1298c84849b09341238ca69d9f1fec4214ddd87fa0ffc26680089a6b0ff41ff80090a26475a56bd4a10f2d2b3e0fe8bfe95971df43ae879495932b2c56b8acf09da2b22699ccc917c1) (q (ReplayFast.packedGroup 6 0x1cb49188f6b13173b8c055937a9157103438782171ac200d419b8eff1d26349431e8453103e20843fa8887085a3d7439d87311ec63dac12586570ce5114e7498039183608c41198f631d7a18fc331868c881b085c6b083371dfe00c42f3840d191a3b8c5d988ab1eba114c29948ab815600d4088842d13861fbc7b1902f07724dec7b5440d9ac200d477f80310bce3a4c692840d103e1fd48248dab085a4cf47ae442d82222054065440d8072306c11882331ec63af431f90e6842f358401a83371dfe3da41548635093222ac7ae840d0e1e10b44c580ff0196085c3fb498b9ed218d477f82a9006a00c42f3852b131636ac82487f703ee331c37e8f6a931700f4029930f04c2027a216c40d11563d746b0833700ce00c415f842d08a70484721442d9ed2126477f82a9158e166c3878f5d0c6a179c4c5852b02062ad425b8dab111e132498788671ed619bc3498cc708a622a42169580881b22ac7ae8d611ed2126431a8eff055200d419b80310bce14cc07f811d0242032c6d581b30fe602a409c901d26ba10342cd85d1246a223433c89e10a910ee632e83b893c31d643cd48ab9ac23da424c86351dfe0aa401a83370062179c088872113be032c7b587f3203a47842228f630cba22ac73a8d611dfe3da415482bf0dfa2b22455cad3057e0ee61309142866f27847a99039066e32f477f89e11ea640e474982491a4a0fec4558f5d07723584015810d1ed21bb440f87f5209203046d580ab023e3b8c0d994b503fa010c0a392f093c322ac7ae8cbd1dfe35844f08f6914c61c3c537c73b0e623d8c4c48f6a94c7358477f8cbd115627847b48f5d077200ac08680310bce14a425b8a63191a3b8c5d980ab01821fbc81787f926f63dac2648dab0096036a531cd61197a00ac77f8e931a4a092431e903b1f2129066b0802b1dfe04347498d25049218f498f80ca93c33d74015810d0062179c15486350932032c3f987ef0fee40743fc81f71d76331c7b18f6b0e6a14a425b84c91b56012c05480da91570ee46b08cbd1dfe00c426b8125115627847a990391d26092419b8a4094a7001472a4a419d261c3c26b8d611ed21d1424a901705961a5c77149e1888e124c5b448ab81da2db21dcceff1ac232f408680310bce0ee44558f5d0a661cec398870f1ec63dac12b89891ea640e47498d251037206c60d498984ae04349ab8ee300561124317937924d6229475e87eb222a0b0c6d548ab9dfe358408688ab1ea640e419bc64924663a4c822800f10fe37e419b93351ba513e627c84f3288d22ae22395628773358465e8eff021a00c47b482a911561c3c1dc8f5d13123d4c81c8e930492206c3764989806232f445582a90056043420084990c6a26bc06591df0fee3d8c0fb8735198e3daa1dccd611dfe3da4154810d092a26244d782bf088e0ee24e1c4451385277e06590232425270e249862f26b926a63158499277922ae2f385331eba043c24a84f9937e13e44d74815892a124c7b48e031ea51c1624a84991eba17ae2308f5287eb0b2c6d543b1815204040604369867a4dd21a5d4ab03610ae60868d608527198c8a1403180620da41d8829306960ae4562819d0362349495590d486970da401883b105263bfc9d3819d1826305c1e4834b07ea435482691d687eb246c0ee434b858e0b241a5850f24e50ee681c8f5287630da40ce87051f8606741e490d515c64a0a15cc1e907e900c60188a53076200c41b483b9257e44641df934101ea17ac748934107960ce43878231043a3bfc75e82b9102a10fc3428f630cb240cc4168887219e19d4749862f0d563d4a40ac52b1eba2b2417289c2857354c47ce8fc104f2518c3c486f717fe20d415c43b980620ee41b443f3887e14aa1dcc3cf22c20fcc45583cf22c2277a1d8c03106d20ec484781d5268220521d8c369006245343828815033a0f3c07d8279033e4182018c36900620ee477f8b5907620f249d34999812e4ac434292ea87632d641d88e4303be277a1dcc369006251dc1d8d25907620ee44d483c9133126a61d88b3487730ec477f897114c60b94aa48a40876349641dc8f4913522b6c58083b1173926a64b88a6f077206747e189e1148126667a48b5904e30ea45ce403186d20dac382828904e203fc6b08eff04f23b8c0558895106e1fd40608031006a37e4a7c8f5284e30da477f8ae9270e09c49d38b5884e33bfc4d4823106d21c1413c8ee3102a12dc144836b153636ac16982cd1ed63af434d82710cb620e4419884f104e1ba4a9b871b13312a6e77f89a9139a042c0838998935326a455b8b5705de2a6a4d4c9cb165a26a2574c70513fb0ee495049999eba32f404c85328e0b304c60b91ba86d30da4574870492eb084c827470586d2294c382495fa69e3af2382c3690e0a257c1ea916107e6479c0b6819703a203d42f593a71dfd17ae19c870f168226a45a484df1eba14ac77f8975046208743428ebd1ec619642f54975941626a454d806b197a11ac04d8f63007a27f24afcb0f06d22c7c59889751e922c545988b5f13320d7c4af4b5f9b563bfc0818d609663390c0eb88aa963f4b1c1b44b158392390a15cc20905712c3e1b4911f0e092c0e1658740938726f44e184d913651ed637c87b50f712bc68ef8f628e0b0da43828ae983b2390a54cd33f16d613bc5bd47058e0a205452983688e0b) (ReplayFast.packedGroup 6 0x210c75d8f630e923af4026823d2a6e3dac1798ee32692181c10c47499ac212ac7a9848b0cc6097483e843f081218149a489051dc518ce19b8cbd1dfe3da46b082a9005600c4245810d01961fdc0fb87ef0fe6209c3f487f5108640bc91b8ee309160aa43198f6b05e7043401582cb1b56012c1628ebd047a0854039835f05e518ce90d953723ca18d43198ebd1ec63d4c7b6825d008a51b2301ceff274e0fbc5624337997a3bfc018848b1d2600b412487491ac23494520810d1ea6032c25587f30fde1fd47ae881d104e40bc421935b0c0618143cf8f6b066e0b2c1628dab26e63af23cfc10d210d1d2665e8eff1d260924016803109163da415187ab103e1fd486e8d608e6b00b495991aa8e0b1c644c446f988be40e21dcc73507711bb639192688d573bfc771891b26a11a7637c89b88c771cc48f1462d805e18bc82892d126f113e627c852b89ea2d9a205c79f137d0abe804953683070b0c75e4051820e0bda018cd6100a210fc0c18f53055e00c4230803f1ca63d747b1840b17ba3b8c0558eff02221c8c31d939d05ee210441e88a3205e09cc30286070ce9102e7498d2503063d4c0188e531ec6358402884611eba3bfc088824b0e46206a018c1831ea60abc20580451dfe2f745d98d6100a20abc0c18f53081601145ee8ee3015632f477f863b021a07e401583fb087e00c47ae845f1ec603043f987e90a5601d431680491eda3f4c8144031855e32f420581831ea6011477f863b1ac20434028843f0d3a00c44528f630e4619da31dc231192900c665e8d611dfe04340c18f530816011401582af00a210fc018869d108618ec3f987e91caa013464a825d1d7918ee06584f305ed102e6b08cbd0056060c7a98051087e3a4c77f8d25021a09242058e931f2218ec7b68fd31ba61d3ca49469d80561fd43f58a53018116ee01585498762534482842af83063d4c0288d611ed215242308e530e0a3d747b1871d055e3bfc3a48111137e025c62642af9ec63da47ae871d1ac23a4c15782bf0e922b4a2a4cf6903063d4c1fd8051087e358465e802b0a9207e402291fd1dfe043415485bb1b561a747ae845f1ec6095c38f862b24d63af402e9029285a02c415d86aa8d3b32f46b0805103063d4c7b485491dfe0aa42dd8dab021a194402291fd03f200ac1fd843f092a032c3f987e919161aac11882bb1caa02c4024942d205116ee0c18f530ca201146b0802b00a210fc1d887f30fd244541188c8a8a9332f4015843f1d260abc77f810d04921bb4205c81f0fea1fac0608379800a01d20c1c0511ac2060c2a4803d1dfe085c7b4817b00a2060c21f85491ac23bfc10b8f69115611ac7b1862f09ae00c42f388df1dc602ac1bc8dab023a21847b5937b1066228c12a937886f318bc0558673091e174c01a8c11182a41243f987ef104e40748178bf9081609cc9bd928f1d7a48d434e8f6b11160b3c2dd83791e91237e01e8bdc91573bfc6b08f5d022222ac144939d274632347b1874713860b2c0548daa9157124c0888035102a032c302862f0fde3d8c8179231066f4d247714217887e1c1431a91e10552085c42f88150ce6040c4578f5d015636ac19b8ee28d3302a434c43f59ed60fd477145498306358401a8051087e00c42f38e930c7a15247b48eff1a4a20547ae846b1ec6306c125881f10421fd4443904926f236ac7b5811d10c31cc49674815806a0444374c4930d3f48ec0654699820a270a339c035203e10222a4ce93006a10fc38291e1055e217c43088af0fee032c06480ab01523b8c6d583371eba10360888efe866f11ac1658f6323ca3daa0c1c40100a210fc6b08cbd1dfe04340c182171ed210349ce8c8d0e1e29bc19b8470881b3584028843f1dfe32f40868035081a3d8c12b862f0a561fcc82480c11b56001405580751dc61fb4165888726f23daa295c25711461fa49bc807520a23dac216c04d21ea36aa206cd6100a23bfc21f8cbd0306103426b810d042e3da432581f9006a00c46098c11182a305c337873b191a3b8c05580c10fe61fbc80e902f26924dec302869d0d3e3dac204840b0cba174c2ca92351116223444885bb0cf222ec0c88725036204e42a487590f2a172489c958b0a1a237a206c43f197a043410b8f69006a10047ae84710926032c3f987ef203a40bc204860526923b8c64683378d0a241210bc035055212645d291e08307358477f810d006a3a4c69282490072469c40f8005270901466b08eff066e01447a99039233200fc7298e931a4a42f47b180331836207c3fa9049085a36ac7ae811d2389014619b8eff1ac2085c20688ab007a01440bdc28928dd04b60548bf9009e3b12028c03d0e1e20547ae873b0e623d8c7b5862f00a21fcc3f787f5114640bc421812d02f636ac02981830883047404f418384620bda0bdc64b20ca3b8c17b82b50462083a096cf630cae00f407f81031b56014c04f82310ce5014632b803d006a00c42f390491b56014c08e91c5013e14ac118825b096e131c75e805101824d2c17b405182e600d431780311826304460a8c171c8605f40c1817b1bf216443b189e101761ea444590a100a24de444f8887042622144228be10dd21bac5ea8699213501460f983f90b361104201857300a204b40a049e18192001470d4815806a205421687f30fde407481789e11ec618bc222840893c3)))) (q (q (ReplayFast.packedGroup 6 0x4eb2063c8c506a502b605480ac8007031c00180ca88a703f419b8a8a88834f24498442d805601d21fac66d248d0ee661a811100510e061c08c35020631221c0c107021a337219bc05b01f90be60e481ee85e740bc90242cfa0a654da151c10718c909ce12a82531969085e21f852c83db0ff497940dd887e108a064c4490c5902b601581010191027e025810901b500c677f82f3015a027c7ae80dd03da00f432582171ec61c8c0188289041e08c412d8ebd1ac22ecc08882cb1b562fe4109883d05f60b249d340319dfe027c7ae82171ec61c8c0f680dd015a0bcc018848b1ac204441398ee30156031c3fa884304aa0bda139c64b007a0ad4165820f1b56096c4af421789c607b66928e931dfe07b47b1809f1eba00c4245842c83db3a4c6928eff00620bcc05680dd042e3af4119809f1eba122c0f68ee31ac200cc08880cb0fe61fbc40e902f1f2218149dd42178e5a197431f86a103f6097c80782d10fed07b606e809f1eba3bfc018848b1ac200cc08880cb0fe6207441382cb1b560b1475e82330c49037605682f301ba060e14492571a49037604f8f5d1dfe3dac018848b0306037405688df05e5060e771869b1ac24d2408880ab054620da06ece93013e3d7477f8f6b0e36060c6d5810b01ba490475e40dd813e3d7477f8e93030636ac0858f6b0e36037412386aa81bb3dac77f8dab013e3d7425c810b0e3600c424582c11e92358405480c70fde1fd43fc88851086037437583a905f1060e04f8f5d1dfe3dac38d80310916060c75e82331ac200cc08888590195060e7b5803109160b0c7718d61006607da064d37729d6030a04fc2f3030602b401e817b015a060c32582f3007a07e40188d6109563d4c01a8eff0916085c7b587310d420ee47b1862f066e3b8c05580c90ce61fcc3f7843f104e40bc13988950c0e0dac04f8ebd047e2fe48198dab0672047426491c5001214c489681ed13b60b4c3c2409f807a07e402b825b0cce027c167850711050cde1798183042e3dac1dc8f63015a192c01e80311ac212ac7a980351dfe0ad4165820f1b56096c8248bf71d79085e05681830c960bcc01e80311ac212ac7a98035094e3bfc2458c13182e07dc77186a724620ad47b1820f0e3208c43018381050e0b1c0538dab020603120fbc0ab119e03220c1c0ad006235842558f53006a3bfc2458e931a4a18f40c187f3103a407473484528307060c7b580ad006234946b084ab1ea600d477f848b209203246d580ab042d060e05680311a4a3a4c6b084ab1ea600d477f848b03ee3d8c1258c1b0cae206440f82130fea41240648dab000a02ac7718219030507de05680311a4a3a4c6b084ab1ea600d41798eff091611ac2298819103e084c3fa9049019236ac00280ab1dc60b0c75e823326e102b677f803109163da43198f630e3e18ac0fb8f5d1ac20aa408883371ed602b475e823f0cb24d3c1fa43378c5647944ef88af00060a8e3fa80c6842f0b2c77140ad9ed23bfc1688dab058a3b8cacb80ac83ef3da43198f630c563bfc38f82a305e600c42458d610552085c0fb8f6b08823af411f8659066e3b8c1658dab02064d3a220c03d00ae096c04f851f1a2a0b1415d41f79ed200c417982a30c66358410b8eff05523d8c38f848b0d26195c8f288a9115e07dc109902f110a1fd442284411d7a08fc5fc920517c21b9c17a8dab1dc60e9c9614441807a00c4245805704b6110404f8dab01fe02a4063421785e63bfc10b85ea8c6f193c5ff46338546138e73a82f28883014c22043b988d60ee2216cd61022200cc4c98c1a87eb36ac1658ee3066f1a5c9388838815b1a5c80280ac85473da477f8e930062122c6b082bf05463af41fa8f630e3e092c80b86930d2e3dac1628ee2854700cc77f82a30c6e00c424582330f56206440f8821205e1fd40fb9237066d0fd61798e931dfe0a8c12f824715190cde824921b07e90bce77f8031091632f419b863305e610b47ae81131ac22ecc2718f6304ae112c2dd8dab0586457c75e45bb805602a47ee911489c732f40188eff066e18cc1798289085a3d746b0802b1766044c245910d1d7a013411e85bb1ed61cb41658dab024a02a406187f30fde1fa43fc8e5501b6138c4e745bb847a00c46b0802b0226122c38d9537104a084c3f8883d01860bec0548dab058e4e9a216c2890c9607e4018848b09563d4c6b08bb3005e0434353842d1ed61cc41658dab009602a406187f30fde40743fc8ebb1ec6197406d84b70592220a216c0311ac204342558f53005e122c3828f63221a3af4026823d2a6e209441587f10fd6030c03980a7292e1e043ca92ab02ea37e2179c633066e32f477f803109160bcc7ae81131ac200ac06587f30fde209c3f4902f0e921e7c7b18257089639542dd842c8f3f00c419b86331dfe32f41798d610056122c7ae811301961fcc41387ef205e1d243cf8ee32692181c40d8ebd009a08f410c481b8e5a1974350864b03f20b4412e900f0fef3f1416788828f3f18cc01883371dfe32f41798d610056122c7ae811301961fcc41387ef205e1d243fc82b5059636ac09282c5009602a475e81dd047a26442dd84e101b51d266b08cbd1dfe3daca9b8ebd13163dac77f8cbd1eba044c15a82c31b560494aa684b913190bce018848b09563d4c6b0802f021a032c3f987ef0fea209c80e87e9205e) (ReplayFast.packedGroup 6 0x18ce5c485d302aa263caab80671ca62f8c87781390c662e62486ca2d12c228ac9818a0292132434135893f12112c561b38abc942b08240c7951b13df1df489c87711671261e2d28c4d261651b4abf48fba6160afa2f4c5e911f6061c0eb8a4c8bd3061c2f488fb06ba242e0eb89dc91f723ec0da81871e5a27f40f48b1491f706d42f4818711f6266c4fd859d142a2bec2e98f2d13fa2ecc58348fb830e17a41ef8f2d11f6033c4fe890b22fa0e2c50148fb92c20e2c4e845e983c2061a2d8c5b123d5061e2f4818729624c645404187930e17a48838f2d28aa4c649f58a89150a23fc5268a5b214613fc47d8f99246a277453e8d29030d261e2f4931912e517a6a2a94b10bd23cb45808b9d27d645f459745e98bd23cb48838987160a2c1c98193eb15d5261e2f48f2d036a261c849917d11161ea49f58d0d1a522c824c3c5e91e5a4fac59b89ef23de34a47ff9243171117a6a579107139e3cb44e889cd13362384472838b12c24fac1f689871cba234c4e090c109e617a491a89b719ca272272ec6db035e503c0d98799242a521415f82bb266e118422f8fb52a5d14ae5cf917d166513f629584fc8ffb1ff4acc4e558b5237a48454b7382aa47c21dbc3b7211113f627e8b7309e22e0a0b4d46502d249d472a9461156d395693a9442830f425c0c3950899cb061c84b4729aa021ca4083810d19c92c5658a8b2e9c6b06c43699214962b2c545404e338bba51649d24e1b810a51d26fcc1a7071b3f548038027071a0c1c9df4de981024dfa23bcde90b1a10e423b4de99f8e13542e585ea901320248594de789920b5a6f1c787200e0e3a6d5cdab145133264ee8cc9145a28742e9943a9217242c59b4dcb8ba617445c04db586ba29326d5c35d1601242e5168b8912162c1a694c6db290a06bc0d98555118534564e893ab138127be0ca83ab22fa27bc5cc4d0d96562cdc2ca85d117650c8e7948e8706463d1a485c90b1f2d2c5658a8b9c830f052c93a81871f9d340685d92b70611332659b8a5b14060e2c5754cc7a6563cd2642c4051cb9305e0218a46846f321460b82371cbd323e7818cc1021a3592642cc17190a08cc6474c17994e08dc73d4b6389560afa0d3c1a7003a2d8a60ac87f0852010415b43219d0e0c847944c11845a43fa5f1c59d02aa379c9744acf959e1d0a5f0c2a91de92f6e350870c976717b44458bb30b02424c5754bb394b62c7c5264ba59582498c5724b6d802e43f217fc2ff0bd9188e3858a2083db18440f64185aa5e188c0c24b6b8e223c4a156c2ad02452d9e63a8e33021a34325b2c06b05de38d25b1c27f20c1291e81c93e487ef0fdc5239470930f268489a899a92cf137484148d792ce235a167c23d059d1aae11886aa8b7704042dd412d820604b20fbc28f03ed05164c381449373527482d498993124c0248dc91b137113f607f84fc935314fc4d44315864a0c521d8c02b0761032612b80c882df05bcaa54b5785523e52065c25b01952d260878d2892b31eec4ac4145a326051259fc24524d52ce61de947e90bb126442e4b35847e4d92598c0fb001248223c5c78b24712cb61459497050110461d48410963f463c89a4b15a2fa2c02587d245148521462748b3e88230fa442884111ffe42842d985b127b12bd66f18f090a863c82574c3d922c12b8e27d84f51671187e1ec861e95a301b40aa813f15a243ba569cf1715933c342498d4a8ae3034c2b894e48e5350cc61f43ad8e520eb2563cd651ee60444781409d8b42233454d809c86fb1dd41be4ab784f6504a54dc05500b23f7a3d0c1950f412a662d4921e9527183497c4a8b8b8e017a4d6ce251a020434633499d94624e0454943ad875a2f8c57a4969935a235e4ce8968875b235c1d64a478596459a1d6c3ad148d29be10388c494c70f5458249678752259a529c359160926761d7899c94830334acc49e18216044461449df821e336a4c8c99119c6043c6da49db805a0944225939f2355264608481011ae11a3621f868c92f313d44bc47498e9226424e1c40b139526fe26f84f5169119ce385800903fa19ca4dccb6d16e62e0c26c8b8c935306642e74993aa1a41aa4c8cf55196611247a5495fa2721d5c7d6491b96c62a62467c91b119e257a4c6c28f1aad262e0cb941a93130ff41ff93d69237246c66e495f9b2e041477a491b9a76042c6ab4905802a492a46fc00f0611131626286ae919f04440818da6918f06bc87f949e91572f6c5fe82a11771210e42181b2914b33bc6aa85431abd0ee61dc8c99110734ec0878ef490c333bc18b8d4c8f6f13343db8437248d0fd688283f490b31b5c86948438362065c0f7483988d6452a139c2731dee096464c462d84ba11ac01e944c87030e0431648378b1e55ca410ccc92a6d206e32c800504310a8e1518e228fef10fc29942cf8e2a0b3a3fac055118d188e01e946c885b013421641ed8c460ffc85881ec8f570cb47ad44fd89fa2d923cfd02523c91d263a48f4d089632c23a4c445088e32d2382c4f109ea2a92375c3151cfa0c5c6e54315862a0cac6f4418f83fe063a355ce9106ce283234bc57b291919ce16487848c6f02a408089a88c6741dc7d8855c8c5b50d469d43b989c60ee2312c1f90c6d18167958e8b064237ca301c5e52a4517ae8c281d089c7044c0868d5685470a8c6c24387870e1d5418840cb807a)) (q (ReplayFast.packedGroup 6 0x11e4ac5412995ca033e4858add028a052c4f88367151a06b456281dd0b3a04a44ca88a7019e2b0c922930316e6174c570806d15aa4c2456640cf92162b740a2814b13e206b456288a703ba0e2c56080cf21d506b64858add028a052c1b289f0828b06cc067c1cf148604a40e7890b15ba07742f38995121e033c56281ef029621fc561924526062f7c2e98ae109f62b540a28acc819f0774488890f025226544858add0f3a0f7c0f080cf13e22b542ce85d3174a49141b383bd15862a340ce8781043a1e2c1c7902d0506379442b898f221239420bbd2f7222d04a60bb85ff025251720bbc9f10252077c0d6890b15ba440c0ef8177025206648b792b482ef21fc094c90b15ba052c4f8812903ca17fa094c90b15ba052c4f888a70452243c30c890b15ba04e40ee859d02aa423489e876702ee234c03387a50dbe1eec3e581dd02aa0e2c2ce890b15ba1e741b38a8d0252135c2f8888b1ffe06f42d989031bca15e40b78ba49207525456048a7839e290a114c1cf114e08a456283a3147908a69f6890b15ba073c45388f30296274c1ce890f0c320d7451d91490f9608a416a916d05b9229e1d788a68c33242c56e8147029e243c24141cf8c322b140e7890b15ba240ca8989ea9207073c74289f08c33073c4858add2a2618620e7c5ff077e242c56e890303ae065c8fc8009039d240e1ae89029217243448590fe921b24340cb8ac3121607742ca85d1163e4744560490d958607742e88b0e9217242c56281dd0b2a17442f6888b111a19e448681df13520ea484c9245078a1b7c0668ac3129642bc2a349a9921a074c52149a3879221dc848494b83ba16542e885ed111626545618941213e08b45708ad915aa44749e749418ba2462c915490d93e217fc485c54107be2a840ee85d121f6290c87f9245158523a675591b71ba5239e1ae8ac083bb077456f48d58e124dba32acdcb248918968d290588c3323a447381ce87ef0f4c1fb455b8caa200a296c1fd25010dfea70921503610d4e8958f251f1a1c8c7c342638ee2185c30a81650b4a14e4296916f04560d541a98263253a2fd4145837f249d098e3b881650a721694115835520ea177c2f18bd3175e2a345fa82630cfa19fc04993b70a62309c1de87d48a5b1dc430b81650b4a14e429686191f76156c3cc94a30b7e19ac1a946198c32021c29685bf0f2e38842c286171cc2261c33e8625239118662d2853902ca1dc40a685910876186c30c814b2051201e4038f0f1e321c4c78d4807900e1c7438b8f1e900f2dac78848039efa1c6c3908f888cab1c643918f848a5b169429c816520ea1dc432a814d0da21b6c4018987191a089440383530f2623548ac929d230209a4ac880930a5a32a246ac23105120ce42e08bc317f62f9c055826f06d61f640d848038db60adc40188078db61b4404381650b4a14e42ad957f182e45642df8e210f29200e0a687911006169429c816520ea1abc3b8861b0c3245642c885cf230210ec05a9112829b05940a648038b820d3a381c61520ea1222320c28d19d2150c6974633854a0a646ea85431d8d17a61de8ed48abf36fc5928e1089fb0ac479144f999fa33fc14f8cf6829b16940a643ed8c8a3fea0a6c14d28a5054e28f91b2810f054ca2d94b107da054c04394411b550fb60a9959503ca51743e393ed07da04e404384fd28820e743eb8e5d0abe36d41c584f90ba62bea2afca2b254a06bc0c89527140628743ba85d309e642ac6648a170abe467c25d8a2089fb021c0a981e507da517409c95950f8e0e743eb8e5d145a2a2427c85d31711021e0a981e5035e0664992941d1022439404344f98b3a1d9c974815502ee222c0338fff1482048a241c0ed27a10ee61fd90cb00110c5627e84f91366268c4e541c3862a0c9c1898dc8830f1b6c96b90670362472c3cd877d2646412a0a9c5e9147e061c0eb815282d344e487041538bd20f040c381e102a628a45408b9d139a2afc4fe83bd17362cbc52e8775075e476c3b185630326205c5c788d50f4a1b7c5b9894d1296019c0358ab9043a45c4aab835501e629ba0a9c5e9077a52040c381e113fa2afc1e08169121625cc54488ff150a296c2ce84ff1f321dd4445888f10ce202c0e18a7112ce29e41b38a371fe608740a98209040e27bc2418b3906aa0c14a30942082a70ef47f98adb02a61df43c6914682a7555c033898f0cde087447f83bd0772054c878835514d63ecc24143b9931e087447f83bd21de05dc53e88030eba19042418b38838723fc1de94810db64b8415f81c31fe6087450a41c386ce28da0b4c5e9077a52040c381e113fa2afc1e083df121a055431981c3019e201c599892b0e0613fc7cc8ff3043a222c4478fff10e6202c4a08b29162a082410389ef0772120c59c901302d23faa241c5e12902163c3b8876b242e18a424189a887732ccc7cc888f10162cac7fb918b21de1e6403382b507020ee496782d6962b2c842e981550b3a263caab80671ca62f8c877909502720cac59590772af5201e92293030ba62e1a381c3671529070e0aa859d1342273c92285811a2a1744403888b139224042f889b709ae070a319c1870bd20f040f08abf13fa24342ce83bd29020f7c4e8895b166e2c545cf80cf032a3fcc10e8f99171246448fb888f019a2e4c405917105aa1c243818633056a08240c789ef0f31) (q (ReplayFast.packedGroup 6 0x2e5c5c885350baa47ca49cd4b1173524c6a7880ce925f4c5c067454da856033a2a5c54d2282152a45ac3c910ae0f24a3d41ed83da2a1445a8b5c83db07b49608a8483db07b454385b512a24fdc0a48143166107b61ef879d03da1f52496c5b501de03d41dd892b8dd64fda0f6ca850b6a07b407780f507761baa491c397227524861538d76905f245c18e8dd5053233aa171c31d19d10b861058087019e0b84140882f0f260ca469142e1810e033c1058d2504160b847358087019e0a043c9832d1a450b8604380cf054220bc3e782e1010e033c105828b05021a9c171891f810e079446342e3810e033c55d82e913050b861058087019e1f3c17082e3139e0794704482f810e033c692820b810e20bc105491d8cc6390248cccfd054e341a48bc9171a720a346954917854a0a6476148a5914a190632082a5051a30c2452c917054a0a644524917a4ba0a340ba8ce8922b32f464b8299187d244ea4b8ad6914b05d46ea464198660a64648420b810e4c84320820b03b9190604393211f75150e4898641054a0a9c6b48d7b0a8633ca319cbeb0c665034452828f1bb2150c76c464195ea0ac471b46338c66190471b42f384260bca489d40d114a0aa46fa8f4f0a863d9a488c6ad0bd9002600489a2921f002472a4909801224221c9c0090725243600494bc82d300240b4452d801214b21c6c0090719242e0048df892070024a304477801211da47fc00912bd0fd600483f48f6f00243db47bd80121ef2063c009018d180e00486028bd700242f548f7801250fa479c009277d23c600491c291df00248cb46d980121b6242cc00910b1069600481a491d300248f648e78012482a472c009183d1e16004878491bb00247284835801220d246dc009226d236600492ec918b00248c248a780124082434c00919e9215e00492cc9023002463147cb80124bba3e1c009217d188600486208f7f0024a1647bb801223123d5c009237904ce00481328f4b0024803478b80121f2a37fc0090dfd1d9e00491388dd7002484546d180124412314c00921a1189e00490288c3300247e7461180123f522ffc0091fad17c60048fac8bdb002431440278012009a0bbc00902ed157e0048de28a773c6477b82b11a8513069458e6a8027021c009435b86b62bca13cc279019d12fe25f87ab1d1512fe19283291d4d120e7488a9e88f304449ab44559bae0cbc220cddb0de1102e161812287fb102c1fe844109be13a45c144419386102ea04840b09ce13ac4de440ba81226ec1ffc4ff16f50ff65c6840b09ea2df21fdc6d1019d0f063c39552877f419c06743bd872a44ea0e1c1c30dd50eee0fe81f9264a0a2c06743b98f02554a1b3cea31d4e1e4c75442bba83e033a0f6c1d922f1073600481fd2491072e99081dc835b1f6482a94a2804300240d781b302923f3a009cd25019d002600483fb0026253443484c11271004e00483fb07e223bc00983651271004e7db800907f60fc4477859d184a24ac3ba8021123a0efc47f83af0b0244f444588d30be2004c3d2402180120fec1f8835d11dd004e26b86df1bb9002600480210026143c0d6401383da256c0098939184a24ac1e083b911ca253c1ca941480430d9c47f81ed12b6004c6128021125a247c9c1892e8043008400983b9184a0d9c0f6800907f60ea40e682bb24da072c4a780cf07762374491839728290eee6128bdf12550aee15d894c839b00241ff83fd09ae377494686fd0faa3c0c72381cd03de033c7d486db0629008600983b906ce07b4004894d00421efc26b8ddd0dbe1bf449888f712a642644a24021804225340f683c112b60aee6e58013184a491448f8921037a426444586df05760f12010c3fb001249b400981ed0faa561c3cd4013984a00840098087019e184481e8b2c877320441dc8c2506ce07b41dd81e703be25348ae8dcb0bda222c49588ff0b02256a1ddc3b9184a07b41dd83bd26c225346e583c1125649144ad43c186ce23fa1decd35138a1f521ddc96503650d9e87690fb25ba074c4b241ed8ef600242f0853b07fe173c0c893c7184a0d9c796894d11fe0024313870b03da3774a6780cd09ae0eec4458fff03760ef40ae8918877b14047d28916877748d44a4438b8f2607721b3d5871f950af620d8b04857703343dd429b85960772114d423019d077614d81cf8576033a0e6c44105d20b9c46c41bd9b9617ba0d6c6fd1bb904a65868b0908062c2a072c2bd1a22033a06fc4830245033e0d689f10252033c87f81df1329033e0948995019e2b940ee81bd29da2b747d1888d0cf2037c0ef81dd07821f1c8728d0124fe23a206fc0df037a2b0c0ee8ac50ef653b456e85950ba2077c1d083951c86489c3e188db0abe55d407240df835a033c06f81cf13e5037e11480cf01be244c0e688f08453033c48a93c711e5037e06f8a42839f47544e9417783be05da094c1ad0252073c4f881cd8ef607740e9951327ee073489f8add027255d46809287116d073e09481ad019e2454489949913e504a60e78129045253dc36f876f03ba290c261928515b108a609481cf15820eec22a41cf9486073c56181dd158247bc1d594571ffe398c56e888b15b21ea455a8ad525722b320e7cac3025207740ca81cf07822b141d083951181073e09491af15c106f64f881ad91ce0d9456283c10251051636f8707097e) (ReplayFast.packedGroup 6 0x274a59815b21ee4c54793878100320fec1758cbd198a0e5c52a42eb87f624145618ed080331dfc3c0877d0b9a17242e294b300da3c9c2ef879b14ae331472491a1002e006402c805305d617d446487710bda193ca8a84f1a036374a175cf7b099e13942788a6c813b440479390f724de150429c8acb12920bac8f483bb0aca1dc433e809d19a230fc2b8879125ba334c8228cc50d76329a2b8c5df13a61e5c56289148acb236c24dc7670f2d113e0ad835f262a29320adc36502b50d262fd8575235a49bc2ef93cd0d5e113a0adc2bf0f9a4404793926f142e056c28794d529660d2450e444f8f0206745c590d4869313c4a278a2682b70afc1d487cd1e4e49bc0ad8541143a3c9c5108a11085615c20adc7cd22023c9c93794b3144e49bc3e68f27057e056ca698a1c82b749bc3e68f27112627ec03782bf075215941188a1d0bf6135c8808f270e1e177c2ea84031442308c7b7842b22f611eca72834910c621b424d815b1d7e21d42274565a2023c9c93785930aca15842b185fb221e143c2cc88790b2e28467938a2705d6280a2ccd1010b3e166458e82eb16e1224e3e683391e4e224a43cca1129ca284a175d26f29aa14e42ef938b279a21fc3578cd4857f1f341b290f71e4e2582037c7cd21ee3c9c1b2896106ca1f3479389e706ca1f348808f27057e01bc50b42bf85d61f34793910121ee028c653428185020afa41ac21d10f23b8441a820901c918960068011001e189243cc6170c1621e2675cceb193933d6020817b096933560ee89cb0515309e55f903514792fee36984b4878f079c1e34bb388e211b402c933096db257c4d184b482172ecc0858cd50222360a085c10b2449277e7df8b6d25fd00a64ef8029184e2fec6234a85840e0afa4f0c9df20d22fec4f08c4693bf2a144ef49978f9a265a679c29f1d3933ae14f8c7c99d30a7c74d44f999d213e4152944a99d313e471182ab1c09339621b8ce18cfa4722119cc5d18c208cc62d4cc987f61d0a661cac3056932a628787cd0e89325e6b782a71a81324636d84b498c701348399536986319f486b4c2793c2437c014435d960a0d7451549e1a1be2782488c65d1221309626c8f7a8d570b2c09344838d56120a60fc04f1d99028621f80a0934f3a7c2248c82934b27244d28403134d305e31487c0929717944a54247848e328260ac4450c5e20525fdc10b020a30ca542c1091509277e670811313bd2fd621c861897e34acc7c84be78ea6528a5d8c03517612f8e08f81ee97a71dbc1ab4bc3a7de14ca5d9ce291a06040c6c441ab832e16d40e980f501de06aa465c6d111952e7e1ac8a4c970f087416c4b3f96662c74a018b2883571bac0d549578b3a255a588c137004d2ade3c09088950b437c67081011a8129963568286900f068c1e79294900710ec0b7455b900e156c38f88028c2b185423f87aa94a70b242f549478c5e112459f491384f602e22f4c4010a5741fc4a342bd83ca273a0c4c18903c243fc15e81ed0bd214ac58245e9831207842f48dc0857b52dc0c4cb5d057a16a40f183bb14a6059448981891b8250744874913aa0e0af21dcc7670be21e6215ec7d51e4e00c45cd8b5d14ca43549e98fa70c8e0ee40ce8913173e2e1c54285d30736462c5cb93fb121a273c13184f5057929961ca8b329227061c1cd8399162206747d38a65045a425c8c58b5285130a2448941cb8512072a067cab7019d2e968a280ce965b0a2459648fb91f6033a486c90d019d14b629680ce82a7054c0674187830e033a4f2c9e5019d0e361c680ce9217242c0674b91a592033a5c6ce35019d2e0e60a80ce96c72d8c06742ad855a033a0d3c1a7019d021e04380ce948f291c0674b7da1d2033a47fc8ff019d264e144899296f70a249d048c78512231a5b5c28920d92666144899896730a248b7463b851218ea592c28927692c569b680ce91e723cc06748f191e2033a587d2c5019d2c2e9e080ce8db31b640674b099f82033a42cc859019d06960d280ce95eb4b5c0674ae5851249fa570d2e1019d2b7e5f880ce95bb0a2492a4adb8512462256cc28922c52b5e6e280ce95ab0a246f24acda2ca033a562c28920d52b0e1449496906b20d40674ac1851240c255fd24d019d2ad6144956495430a248f14a8da40e033a543d4ef019d29e6a5f80ce94df0a249494a4385124d52520c289294128fea3180ce885310a40674a3daa52033a51dc2892ae9285614492a893fb4b6406749f3851250f24f8d469019d27beabc80ce93d755ac06749d3a596033a4e5c289294d271614492bc8c270a2430946218c42033a4e1d283019d26f614493a293774e3c06749a9a732033a4d1c2892641265614492aa931f398406749658512330a4afc2892031256e14490148fc70a243f14953851241323efc2890fbd25467e180ce8be317c406746c78d8e033a362c6c5019d081e10380ce929f0a2481e42b5856a033a13ec27d019d09ee13d80ce841b0a24106420f8512083a360c6c1019d1b4e36980ce850f0a2414342bf857e033a36bc6d7019d082610480ce8d9b1b3406742b7856e033a13fc27f019d2536a8d80ce8db71b6c067494b82da45620b4c169019d2526991875f27d125163ba8e328bb7273c5cd81e7173624e47f083c716ba2e7c5bb8b870bb606bc87f81b303222ccc09c877506ca28ac8da94050a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6bc87f819b19850c361868e3f1c5a0a94683430d861a0ac448c430d9c460aa467f42bda3fa333481a420b810e075c4e5820b185606c2105c2bd016e1e3c0eb820b010e272c3c981b3268e007c96d81e5211255bc0bd87df0aba18cc993800b007a272451388a5070203f410e8de6857b075c04389cb11e5075e552828b010e2b640eb81351ba1075e1408087185630e418687d10f9e02dc0d781e503ae021c3788baf0362004c3658fb9218645440a880fd007627844e682bd045a25c425f430d850202dc61c80870a72155c1458c2b18b215748628135029e15dc2bd857d0f1e2b1445a830d0c1e185c3e387cf0d0e23fc1ae4c59810e30ac05b853909522ebc3c785ce91ff02dc04386f1175e3a343658fd91f7223fa61cc2812922021c1458c2b8b9a17042e3838515891aae3558742984b00f40bd4c2384f61efa605c73725f9300e161812496832d0462c811118552d06089810d19e126fe4df8b4094a335fc0808cf0945f077c4d545b38ec646e22d8ca51145d106e20d85b30b612fbe1658a5297db0f6c7034be78c6a126435b902300052f4e9e289aa91df06744774bcf8da21f022dbc3fd239d0c2e3e085b706152f060158072977f00d431a8499204d247612e891c977b2ef46be82a71ac12ef615482a51ed11ee63dc8ded06623a023dcc31d0636373a243c19b090e3eaa339c6730f712ed63dd8bd285ab0b6481b82d4975b0b1c165939a95eb1d7c3ae82630bd9243e3dd83568f7b2bd436d91ca8b5300148d343238f020aea0f1c32303c63a5c18f8e7e83c70ccc18d8f32830b0eec793890f0f26078c2d487bd050237a40c24b3b85d20b9c4d54a9986520c64774490f83c6243c87f8b3b03c634045f38a99128606ba5c5cfbb0359243e0f18bd1035e2cec0a481e30336230c4878c949677078c0d94b1583f207f40724ae3a9c6173a536ca6d1a81236e3cc879511b61f523d5c90328d6009a282c5390a0a11f499c933b0f552a963c9828095471f1499947058e0a2534276897e94df2eb458a4a418c1a0a1a51cc90325fd23a60cb88e892d30e641cd8b1291af235c9ca896892f3098c3b049538f0229024a6caa512f22a8a465c9ab00322742142c1fd050a232a49fd3d30511247e1d383a5147124267dd899510fd23c6006820e86b70d6c1b1835915210d6e1ad8a9e905f2b8c59d47e38fc648f453383ab15e51f8e91e8b128c6f326469d8ef91dee365c31b8ef28f6f3bcc64c8ef718723ab2378c6f111560a941558bd68b8b0d944b045759d0a25ca29ec5390a7e522222acbef177a2f042488bbe865b54bc3cc4299865a14e414c86512b050fbe16081dc865b0a64ab7853923fa17144a642e385c62ee45e082a717690b8e1718c0b17f90b8e15282b118050b8612a9002817302e401342998b8e06c40fc85c50a7a14e42bf857500822fb423991570c8a253c3b088f10f310a3610d829917720a345da429985320a3c5fe4013816e1b0c0438baf165a0a2c1db819b0902231c0f080130f1e5062135cac50f1e349205bc2e3016e4d641f787b7001a2f7205bc0871a4a021c17186a708aa1b74463863f0c8e348c4e28baf076e06a40f0891f03fa1e3c1f580b7050e4a5409a82e104d624fc48491a885c30b84194832d1a2d1bc653788aa816f003400e80b71f56054222ac7cf00250ede96e887f0362171c56242e385161154043899525ba0edc3f189170de20b8c04387e308aa0a2c4ca92dd076e0a9441747e38de20a2c22a8087132a4b741db8d2d1da60c5c5e746f185161154043899525ba0edc37887e317160a3418b8cee8fc71bc41458455010e265496e83b7105e34ea1dbc0870fc60edc4a946f1810e0a2c22a899503664b7414c828f1dfe0fac84487e3176d11560438cd5010e2fac1458ab523fa18cc5c081b303ca272405f8329065e33ba220c4551bae1104378828f062e3bb25e7cdd9051e377a5d6d169051e0a9476c4b8b922e3532378c4550de20c5c6a74b15a2d20a3469748f79a6223dc6ac4a6f976a0a7c5d648ff91fe29bc1528723155b1c647ac4a6f94da1c5c77d82ab1ced29b677a82ab1ce123fe04388ff0e321c5c6a04a57853e34624c6cedb131a3bd212cc25b05b104f612c813c94ab06cca0789950f31284e5568b9b155613dc4bf497192de139c4b84a11887203e426749398bce24e24e9c0410365251e52085ce925306cc0d7803b0c3124561fe8bce9223192c020820e91ff3574690829f1a8d23de1468d428f6f1a9c3db48f387d606ca27eceff09fa352a464c1cb0515224e39d82809103136c8a943e187c23c02037c79500de1e6a43cc2c501c921d635792fb01c921c635386dc8fc3174c9b3459b8b361f8230ac60d0c291c0e2e187028ddb08fc3764863a2660a2a23cc71b08f1204e017894689b3136449447bd83c60082079c1fd1221033e07980ce8f6f29bc043428b85160ada3b8c619035d1bd60ff874f0bd917d630c85ce8b331b5c47f45718f6e1ef22b2c08716291276a9888f288a31dec47b444f87c63c5a175c88108a22204438887d10e6100c2ea849d0202466a15fc4031849056e4099598813b1bd4672406f8efa236a00cc15b0f9a440498a8a6b02b61f3498a8f2713ba056c15f806f0f9a440498a926f00da113c04e94b30032274c1728a571e1900663e6910124de01bc15f806d089e) (ReplayFast.packedGroup 6 0x15cc41287f10cae36a408180a904a5195e140844d0ae6084c41e8ef9007a01cc36f802f00a60b1c7a283e505ea1f1c13093968ae73be432d80731d064ddc7a282c71b511136140803d1df226f47af86570682096c75c84431b5211347b38be9113e084c74193ca889b0a0401e8a1488870a045fc882d110e2fa450a8f66868355a4140425385020304001803509164d4c7a740739df20a041298cb704aa01ca129c2531df10cfe1b5901a852707a471f40c9887e4cda062c9df12f900be1408ef9018a3ae4017823d047e32dc039ce751ebd00be55f8da9009e3be40398f6526ee209441587f10fd61fec064871b1eae216c65b8f57157e36a401780ff1ab6048c054802b222a509c06d843f096e2cd429440c9957e36a40398f6526ee20ac3fd804f0cb63be407f934d1ab602a406d84b91eae0324149885b196d0a4e77c8abf1b5201cc7b280ff0cb633c49a640c9957e36a40398f65009e4ddc41587fb01fe356c05480db09723d5c25b87eb005e26f465b8123222a02b4a13938c818b2afc6d48ef9005e03fc6ad80a912762c9c37680c9154e0a4c7af80c5196e2b9c0ef8e3e818b00ac2248f4f2072257c24580c4819324ec59381dd05823d1455f8da91df201cc7b2802f01fe3024606825d04b608747af8cb7024a2c1406484d706820cfc33b8f4f089a110c0228651128e15ccaa08b9a8ddb24ec59381dd05821f7c12e86ec8fbf2afc03994c11e8a07746d48ef91eca00bc55884b91eae1464291885b0d5e1f7c0f283e515392c9e6ad8abf1b523be40398f65005e1c6c3e38f5704ba0a4c21f846b196e2b046139114927701cc017893b123a1f1a49dc2311df200bc49d829314ef09547af493b83ba0b047a280731df22afc01794c11276216c65b8257123a3d7a49dc1dd00e63d9477c8abf1b5200bc7ab8127097207945a582df04f224ec59383a114ed2016582844b0ced1bb621f80730f8e3d7c77c802f01fe025c10e8cb7160a19de9dc867706be4032039c07319ca3ae2039ce3f157e36a477c804f180604840ee8cb7047a01cc3f28213042a0b2419e8f4480e720143768c03050219146ad8121196e00ac77c823d157e36a402780ff00e6302e0ba89651be920166018d5b024232dc77c823d157e36a40ee80ff18162012613c7e70fe20ec2601c6ed157e1aac09246ed83ba38fc7af8c03196e3be455f8da901fe04847ab86ed18170f941648f4498073be455f8da917f220ac3f588250fe208fc07f8d5b050200ac05491151a6e10fc7a79039166b122c0614abf966a2afa411c23d009a208a55fce3f023632dc6ad802b03ba3d5c77c80ff157e3d3c2238c02957f38fc08d8cb71ab600ac0ee8ef901fe2afc21f8c02957f077455f8e3f03ba0a0481c848b1ab6046c65b8f571df203fc66a871b005608f4ab787ec98070b0c1658eb91eca08f46314abf85963d9234cd3370365182632e87d51f621eb43cc402f8c121a6455f802e8c1318247a78699196e302c7b48f5f0e6e3be47b280c91b522cd608f8e3e8c131a640178609157f300c0ee46098c12149455f46998d32216e0908e3e8d331a643a186ab9cea0a0234ccce5005f182475c802f196e1aac7a78e531ebe3be411f86590d321c3c07f828112be4d3468646ab9d72216c7af802f196e3be459a8da90236047435581dc966b18bc3878b3490b70a0475c802f1cea32da3f6c0c505ee0014a888840805f00bc11e8ef8805f1a64304802f0fda10fc42d8f4f157f40e4140485b8e1e03fc40984471ebe302c7ab402f805e00b455f47ed809a1a6438780ff00ea1fb4443885b1ebe204c8678abf9e9e3134747485b81fe3be46318c268d330a0434c8abf1ebd1a6634c8cb703ba356c77c82310c1203fc342825d20723ae47a78c0b1eae049422382cb085a3d9442d87e498171cfc7b44abf8d3232dc0ee8ef90c1219bc13482c31b5204942928f692072302c55f46999ab6182404b826120723d7c7a78e3f023604846d486991ead34366d4811b1c7d34061688da899e33d7c409956f1e9d309e7b287331ed12df621f844908463d3a55fcf4f01923d92304c28103f233c455f8b7d008a194464581b12056182404b807d0f7e309a304c48b01fe33c46ad8ef900061fcc3f48abf008a1944645823103ba147c7ab8f69196e499430482c31ebe3ae4225842c99e355bca90460984621c3c399825d1eca3ae4304804d06b254fa677c23b067a34ca672c2c503b933561618eb890d30b1475c47878f0e1f143ca8aa30c8e21a247fc8ff1ecd334e1408cd18e7234924a6c94d1cc92aae63c82ab186529b64ca87931a492536536829f054a346a3dcc3bb0bd918163dc86048e0b1c144a6897b09f62aaa666c7670f313316143800d129d316627b84f5173530f621f90448ce71b443394c2b81521b925f8cc2b1f1a3e2c38a8f1c8dcb00cc5f841d18bca065c37281d09873256cab784b298573e3c79187110e3e3c925decef526863bea592c57b24452b661408b2503ce2b623c8c50f24de1abc2ef83b70f221bc49964ad9830a274c4b8d0d90365251e291851d084513f65de84fc92730a946bc491992b6251a3e9c7d3127123fe77e82a91abd23de3ae875f0bd923ce1528c3c916b0a9c1588c328fbf048c9be47d18e7e14c23e3cef91ebe1c647b2455d91ee3b74765435d810e5584043830d09f2)) (q (ReplayFast.packedGroup 6 0x26ac3e98f6880a301447b280a300562a8c7a2802b0bce027c01785db00ee38fc0ec88d7033a254459d8ef880ef0a4c015404f8f923da2015c1dd005e027c0158f6906ba0fac7a28ef9010e0f7c0288f650d5a0b2c1628da91d72013c11d833d26ea20a4415884d0ff6273403b80d90766029c1b5828680ef01447b2802b010e0b2c6d48f6906ba0fac7a281b9036e3be4017809f058a3ae411d833d26ea0a0441587fb104a07cc02781e112c2238c4cd834d05fa55bc7a78d5b0b3a1fc4054803501b61f6c0619473027614dc446402b9c7e027c01789ab013e00bc4e6802b1df20b9c16f8077162a3da404f80511eca00bc1b2896103da1cdc39986fd1eae074c4b1896f09c2136c4b5896d0b5647ec70d86250dd6189a03bc0511eca01dc7a280a38592077203bc02f036a07bc77c809f07ca28ba015cef900ee074c01582311ed205d406280511eca032c7af8925014632dc11e82491d72247474740a39ece00bc41c80a31ca63d5c21f8f4f0c7220546ad40cb805e092c12b823f019505d602881751ec9032e65b8eb901963a3a03bc02b1ed201447b2807702eb1ccc53b8ef880ef00bc0f7802b013e01dc4d5818905da3be203bc0c500a23d9401780771eae1c2c1fe407780a23d94062802f28f100ae0628f69013e01447b2802f005608447ab87370a5e01dc4bb897f12c625ec4c087e111165514385898480ef00bc0288f651ed203141088f5702ea36a439b802b03de14cc21f8173013e026465b80770fce1fc41d88d5a842300bc01581ef018a3da40288f6509ae084418a8a1307fa3ac4385953a842300bc01581ef018a3da404f80511eca1ccc77c8f5f04221c145429535217a3d3c4e489a5088a30544b589af1366128484c869d136108460288f651ed21ccc7af870f005e07bc0b9809f087e084412a825312fd095621f8173013e00bc9b1825381324ee465b421183de49ec4c1402b83a600aa0bac737259d00ae017802b032e0a040658eb9007a077477c8b151ab606d404f80511eca05d41308f5f04220b2c6d442118152013cac68bf882eb520c7338a5280570a0401788431ab632dc015809f00a23d940ba87f3076203046d480ab05963b7a0bac0c50fd2010465b8d5b005e027c4b08f6900a23d940ee81751ebe1ccc108825d1d7210b421f8533062a3d5a0bac7e9104e32dc04f80511eca00bc0ba897706be55b443441758cde32dc0288f6504122df488a8d0104d1031604f80511eca00bc24580c5087e094c6ad80030fe6207441387e904aa05d474782f703de0be465b85bb085a36a41688eb885f300bc0658eb90cb23be49b98e831b5207247a242f783f210fc04f817300ee32dc0be803d0106189a12ac25304aa3be2129c25300a23d947b48f5f018a122c04f802f1ab6000c3f9882705ee54ec3d98f4503ba0b141658eb906d236a217bc733130225fc492855713923e8c44888bb0e4a135c273914f12f9094e0288f651ed23d7c11889250e66402c3218a8c83d3313414040c5818a3be20bac03322ed03167b480511eca03147af87330c1103160628da900a20a6c7b240c58916027c0288f651ab6077400187f3104e2fe4434409f80a23d9414d8ef91b52040c6ad4073830a28aa028c09f00a207a477c4051818a01440ba8f5700e60a0436f802f0e861d144de825d196e257c6ad89ed16923d3a0f4c1751eae1c6c0628073050200bc4c0825b04ba087465b88051ebd03160ba8f5700e63ae477c871b013e031465b882103d20f947a241e983d23ae404f81751eae01cc6d48fcd0152356a062ceb9013e3be40ba8f570e360144140803d137a3d7c0628f4503d2110c6d441e9858e0772062c3e519dd027e77c81751eae04446ad405182ea3d5c6ad805102223be2028c09f00a23ae204fcd5b02ea3d5c0398ef90e360bdc420883f104e1fc49b88001000a0302028c2fb1ab605d47ab807305021b7c0178da9015212e40828c1f1d72031465b8ef90e360144767809e818b07e401e825b018905d677c8253196e07a477c807302ea00bc17c897707ca3d140ee83ef05823ae21f7cef900e605d401782f912ee3da41f789810e7e3d7c1298cb71ab600ac140804d1026208c7a7835f12be54fa1f7c253196e356c01581dd1df201cc0ba802f05f225dc1f28f4505ce0b041638eb91b5254dca75904885f305d401789ab1c7e05d41298cb71df2135c03982810dbe0f94a178f4507de1f1c173825d1d7254dc026882510561fc43f58d5b005e0ec45e08da902e60be21f7cef907ca3d1426b8e3f285e3da40ba8253196e01cc140802f07de1cfc12e8eb92a6e013441587eb1ab62f040b9835f14c607ba1f7cef907ca3d1412983ef04d105d671f8253196e3be40ba81e9821a356a0bac1e902ea0f7c1298cb71df201cc4108eb905f70b0c0ee41e983c2021c1298cb71df20a0436f802f0f8e0ba43228c0b12c105d677c81e91ed20fac0f0808707be094c65b807305021b7c0178da9020e25840ba8df5008226547b38d5b089a0bec3e38645041e097416e444d8152094c65b8ef9020e012c7b48073005e210441e88a30fd21fe45f4911501b63d7c21f84b70fa107860f0835c84a70774226857304a63ae22b9c2811ab600f477c80730dbe00bc12d944d0c5a10fc2308f5f0f8e3d3c3179379110e211482182c31b51094e2268d5b1df2) (ReplayFast.packedGroup 6 0x29ac58e83a112ae285c0a2831c834301a43bd8a6b136e034c22740eb81d6285c03481d5078629ac5ba85e30ef626dc49e84bd16e214e42d2814b22062bd40a69181275e18545fa81a0897b1dbc5ba85d124be113ea858b6e878707545ba89b70ef61c3c27f8d892a1614c20eac1df1b0a05160ef8577072a43fc58e40eb80d2051450b857716ea07547d1888b1ffe03ac28083c3163907563b785e316e214e42d2814b07e2440c0ea801f08a6077c34c41d582ca14e483a83bb22060fc432686292a1505165ba84ff028a21ec44b958f24f215842d784bd1cda2dba0a2c0ff00d2205c0ea81448787067445941d582ca15dc3b7877b03aa140458e819d079a0e3c161835483ab01a45354145802615dc0f789d70a0254aa034c61f019a2ba485b81970bc62dd438783c303aa2dbc298806912ba460c4458873089e301c0a29502889f187c0cb88b3216e113c4cf40698aee0bc438790b7078614c40ea83d900d23c02227c3950aed01a62bb82f10e1e42dc1e1853103aa187c3b78bad1d923bd41b7806881ef03dc2ab8b7481ef15dc07b837d82e63fb207bca17089e03dc1be8b1d270650145b8437d86fa29aa189c2e70625113e07b90fe86fb03dc87d429189e6106a0eacb75136a479c5b740f78aee17ac2dc857703aa2ddc17385db14d6248c07b8b1c83ab15dc5ba893d0b721e742278b1d07460e5c1488a6b0bca065c0ea81d3136e285c17290f90b3a489c42985d10ba643045b88b69230614142b942918aee1e742278b1d072e0e8c5ba8195124649142b585d3108e2da41be86cf052200ba2dcc79d0aee176c2f48a6b163a18245ba938317be49142dc8b7109ae174c7f685bb02962da45c681888c1315dc2f48b1d072a176c535801903ce2ddca0a89b68aaf06142ab45e98aee17a45ba85eb830a3fb22f4c5db0aee179c07b45db8aee074c7f64073803201ca2ddcb75142e2c740ef9303136d16e61b285768b6317e40d7457780262cf2075ca6b01d626da07bc0f714d62ddc009879d16ea1f5486a93d30c8e06746088b6909e6106c57b83c929b503de885844e81e316d407b93f701e21baa29bca3b10fd113e5ba8b79127a14dc53583a90aae15dc4db844f02ee077c6e58b710b2a3e8c84c926311161b7c57b83c5019a0f244f8839b1c7515de74a8b6f0aee222c1e295452126033436f8af729fe0d8c5544577833a24f47d187a916e220445b445378a6e155a2b9c4e916dd155e0098fee8a6f4afc1ac8af68a673d746b084931ea5113e6088b74822b113c7b94069832e0ce45b790b715d2187c29891a3019a540c36f88b305960b4458b8b19133e27fc83485b905e22d9408a80690e4e3abc76482b1106113c60cb85e5238e4fd430f44e18e721cec1f544db9dea32642238ef2898311246ac44b99962126461a44a1807a0a020d1c1a3158911360ce94a88887348c199833509820a9467342b985723bfa18dcf5d06363cda216c00f09e10fbe13d828a87d73d4c65e84471eb90f7e0cb85ea87a7186458843b3858a09a2077c0ef04f63f221b4c73103b90d7600989bf09ea21421adc7590bd10d4613c8b828657079c06f432180263e7a18ec1df1c750c4e1cd84108567004c1ad4271886e2352136c2a905620a0429290391dfe1cfc18682558242047c31b425384aa094c017422d82c622c2101c013035e2b5c36d81b3290a159490a92a30fa9046608c83a107522cda08cc3a9023203fc1894119873a2adc136878104e20ea41d28b0713a224c4116839b05ca2e2405f84f50f52223444b883b0ffe0acc08c82010406019caab8abc862743fc4e8836503be28b2116c3a921fe08b45ce430b832e06c2144c28905fb2a9469242898026193c4ca83bb05fa0a2456a85770af60c2c3c987d50eba4f6c61c430b876e13f2144c99505fa2854006830b10fe0a22185d56f05fa193c3c984b318721d84009874f0faa0f449b542fd87163b4217bc179036107961dd8015001a430c31341d78a52172c5e184d4810f2f1419a920e8027079400981d705ee021a009d25300250be60ce81b114da435217bc1c317a229b4140423b82fe56440bc866a805714bc0154211864e0c4c5db82a519d907960098087033a0794484420b854a0aa401741e5810e02de4e581b08027004c0438ed10026021c144800d15ca3492009c0b700260a0205bc35d03ca1f3c0438211016e082c4e586c30f26007c1438440842307741088c3907322c84599949b1341084601781dd042208ec56e894e85bf22d4651402b87fa00aa149c02f0d6608fc38f87b6805700ac12ac25517c2355a12ac2b1192d00ae01582539e220a946b742498f3226540d8423f9ab20aa429d423b8422285447f8a9906320aa46a64211801a003c02081dd050e18741878bb7055221820f9c16d140a0d443b585ec83db12045ad40cba162032a0f0c99d152e16c20afc15f004d06e69f487d4836f17144d541758f8a180209dc13b064237c209dc13b1b9a0c7473f413b866237aa09bc60b0c2e25e206dc43b0b22018433640d986560c9c74540cb8da24e6a062c6af2799030e3c18768814f08a44d040a38d920fec880926f0b424c748f48ad50f220a2a04fc5a52a6501de1eb8bb480a3009c30c830b026d013e1e985ea805f00ac028804f005601dc1ef8051013e00bc465407780a21c3c015809f005e))) (q (q (ReplayFast.packedGroup 6 0x37c48180090a5e16da02ac1af105e0a0436b828b0d4e263c03883bb00aa0cac02c809f0246039c3c585650c2a32141214123877601c414581af105e43fc4c782810d4e1b5c02a8059013e06cc156832b21f600244d681e10c2a08da04fc6d117590166091823280ab06bc41782810dae0a2c3538313131e171c2e08071077606cc01d861900a6015402c840b0da21fd40c08971208e027c0938a4f03ad102e0d783bb036600ec30c882f05021b5c4c780710b82171c87d90ff0aca185420586210fea250c2a9897088170eb43fc8dfa80e306bc4178839050201c436b840a8487090caa18676881706bc0d9803b050206640c289711b86168410286db154a26e48624071835e20bc0ce88390516066c0c29315036601c419582ad081604ac9f985270d1e431c120867688170a2c0048c41135a03f4165850f27fe06fcabe81e0855b0ab416382328657102c161823398820022038c8390502061400580710c8e19244184071877606bc417819900160cac41c85c7033a173498a819b030a002414585df18820b1c4d680f905960b0c14086a7077620ec22987c10b4e0784038823290774cbc31083ac907306cc4e9952f1916274c0c2865110634fa44b8482f833a066c0d98b2d13a624441078a4103b920ae692891109f908e632c823920bd207630a880d8ef61e623e1c7390c7e21c2031c57d0f76018a3d3c7a70e421c4c77d47a79dea1c547ac44e188923bca0a2c4e102891c4638a87111ded1d2665c8f5108923d8231ecc891d6a112475b460788e21d2403443b58a4a01a215ecf510926357211acec11aea36e47bd8ea9015218f411a86e484ef081415e4215876a212c4139033042a181c00282768f072ebc22945c5889201a229bc7810a6d15d6857920e89cf4354587861488232b0c1f4c28725c61e6217bc1630c320bdc0d743a9918a1b4426587c08437086c60c836f180d0c4e36d8280860750e403442e7810a01a2148c43100d1073e30a8030836f09f40e741ab87761f0a09bc5a700d10096901806880131e0c00481850b8900263c189cd004a273c004813712e620ac4b081ab13a206dc4d0924517be4e0c2e984d7139227040a58b8c836f2074004854c835700240128a79139d04de470882b03562582004c025139e23843c18137247e1f0c0db89a1033a1e04148899b079240fc181882b12c2059400488770d02290c40842918f060a441af8960852306dc4d088e1004a273c3e189d1139a3e9c4b9909311163e8c88889c8836f238401289cf0f061f0c4e881b713360d7c89a896111a606ac83d90c912e506de4708025139e1f0c4e889cd105625847428973248a4e0c2e989c9138213641f84137836e207409b8291134215d401289cf0f06248c8d789d0852300944e789cd0f06442c95f89d1082225ca09bc39b0f05029e0d681b0804b06dc3878025139a0a444458fff05ce04dc496897313361e0c86480a685cf27343878291112e2154012878305ce46543c1839d22c225cc1d2899b280e0d8c4c141378e1e00945748973139a0a4444b88550f0604dc1d080a6852324047d1882e826f1c3c0128ae912e604dc3c189cd07d20c4c148854d13410c4e3c18c11072a2682148c1950f060e844e689c10ba620345224137939e1e0c1769407130500964e88615139a273c47087831056258401289c701e225cc1d489c91596440c3af831302d2061c09b89c10522266a1d4c9cd13a220ac4b088e1139e00944e380f112e618542e893830b2a498c4d094fd1335009601289730b6a544c06690b51391009637084e70f060ea43d39099004a222c417c9c900d21f84a8b89c090570d943c1482985960a2a28dc5390b86171c14c920d035e17e408f851a904b169c236482385361d0a009c013105d06e600981b8836f004c0db4821802654ea40ec01317a520560098a8e8fc7004c3f142d580260b52408c01311b5201600989688907004c24147fb80262f8a094c01302510eb600983ac83c3004c0f047f98026262a3f4c01310851f7e0098a5880e3004c03847db80262c8a3eac013206d1f4e00991248fa3004c71047cf802624da3e3c01312651ede009893483df004c0f747918026297a3c3c01316851e0e00989aa8ed3004c5a6473380262d1a396c013169d1c160098aee8ddb004c58646c380262822356c01316a11a760098b548d33004c518467780262a7a336c013140d19ae0098a0c8caf004c505462d802627d2314c013141d18960098b128c2b004c3ea46098026299a2fdc01314c117ae0098a688bd3004c4ea43dd80260f722edc01316c116ee0098af28b73004c5ae45af80262d622bbc01316a515ce3e687968a1f1bf4654850f132e1ce439683fb0bf615e426685cb268a29b40d845618c82112453745578f7e189a282d56f051511e63208c351932324c23c8cb889b31b3c22744bda4ce4172227d56f05010f0e29c829920690f060cc819d2035025604a806886fb1364a6c871110c90c762e589e50b9612cc258903516c507562e487968133026403441a185860a2a0b0d21d00d10516578873d0e9103ae77887b31dfd01a6075806916ed03ae1dd87c301d501a62bb835900d22bda07bc3c10f0d01a603480eb81ee2de2034c57706fa01a48d881a101d501a6034857706ca058450b4069a36201a42bb8b750ef60f5ca858b6f09ce) (ReplayFast.packedGroup 6 0x72e2398068828b17e430a40ad848a02b401785a7028a072c034822f09fa0834a90826d0e7e13046aa420d839608bc1478245015a0514149852900d200bc2d3828103ba0aa40d9811f2aee08349108ffd1526242411fcfc7050d0836017823f04aa112410642a9851e02b427e8281132a2072149d1cb05121e62147c0ad15b20912117c1cb00d20514056802f0b4e094c26d8447041b0aa46aa41cb815a0a040a281cb0c0e19141178685041908be0568245039604940ee802f02560b2c3d3822e839702b4122852503960c34117c1df039f28ac1b285b883970514056828103ba00bc0e58ac106ae0b1414941cb815a00bc35982450a4a00c428c81dd0a1a1abc0a281cb07660d5a0e5c2e3050207743228965129e1f440068f2f1702150c9718516828b113c056c0ad0516051411793b3045e01a405681cf0aba0bd41f58449039508be05681450516192c146829d048a1464292863b0dba271401887930fba0a3c02c81a9045e2e1c2e6422f828a091428c80ad051614942918031051e192c36e86a315b618ec107800b05b208bca678614851f02b40a2828f0489073e0a280ad048a0a3c0a2873b048a073c2918031015a0a2c48e82d4839f05140568245039e0a3e08f9560839f02b40a2873b0516568c1f682d8828b02b4145956f028a02b414589cb264d05161c080ad0516192c1dd81cf028a0a3c351876700d219ec36e428f931a136c1f58447039730d41478c92828b0e045b580ad131a073c0e5806909b605141188479088e0fae6aa828f1db105160e58381015a0a2c32583eb0e7205121f5cadb0d15072e056828b03960fac0e78245015a0a2c325828d053a0eec95886dd138a1a942e780310f2617d40208ff908810fae12280e702490e0630381cf8a0a02b612286a7015a073c1c08607024a192405886dd158612a420583c311550e061c085370c961a9c662438180620e044558baf094e0f463c789928703073c0188381191a1e3c4558baf158a18541e8828310fe067493b86a913e50e0635385f9118d073e0568245039e0e0429284b9028b01a4692903902890e0609282cb0e8d073e05682450e7a181c09284d905860e12056c0ad17522eac64c8c35054231ec018878f0a6e2b12056c63f0d4e09140568069039e049405882cb15860a141c080310c2a09140f3812a870302b403482450d4e073c09280b1158603b41c08cd30d0a2db21c0c7c30d5e304c20541cf8c7e1cec28c86dc815b18fc3538245087e073c092873b0dba122c018878f07021a4434382310cba198c71c85e3158a2f1c5dc8c0f015a2f921c0c6a70e7618fc36e851d0c290a56254840a839f0e04122843f052a04ac0588ac30c7e0b2c14281e7039e136439c90391a490e0631f86a70702051436e4381848a0f1c14a80b1158618fc1658285028a18541f54295848a1a9c08f88c6848b002427082b900120ab414a82450972129c25584e109c60e0429382890b6e0a2c14e956117d61e3c7dc81c503de06a459c863305d20cbc6ef42e985ca0ba42bb45cd889a11022dbc6a70162102c143452789ae17e4a14810d19fd102e9e68537175d0916004829507020ab40ee80b108160c342fc82450512254c3cc424583ba00241c082450817002415c84e0848b0b0c205802f09c20ab439f82af048a08fa14ac00907020a540ee80b112a60a0415685270c1a187449f82490f3229540e285f903de2ce43b0452780120e0414a81dd01620a044848286852b002427084e307020ab414a828b175e1a9c05884c50a2f4f3414342958012138414a84e397fa04345dc42958012192c28b829d09c61b7429387930fba16dc0048d3b017e0a5455a81a923fa18cc5c045b780120b9417485b88a4f145c76844e389c2138c156451780120ab42708c8d09c71cf415c44e187020ab464c8ba9175630d42d3828f005e324c35380b1050e138426293cc89c3129c9e644b989561cec39e84b8897b145c03444b98a2e2bc403443578e223bec38f8f6085eb32642708ef6855f0d5c39e802f0e6e1c3c0ee828109c612e4004840b05ea0abc77b8efb074f1a4c315900911390abe0868d591aba18ac34982ae85eb00241c0870f193232d465c862b0cb21a4c25e80450a4e291c21f9379058e227c4438caf0426221442290330dce0e9c17a45278d2618ac387848b0a4e1ada25eccb90c56326425e8527915a228c7cd44b98e1e03fc28f8525207201a431e87490a4e326461a8cb1097200d43f64527809a149c77b88131de5149e4ba937089c70d5c39e8281005e1cdc11f84e300d2169c22485270a3e09b481c8d548b4f32641548c348a4f002439e802f047e1124293810d089e3552293c44f1de5138e017823f0c561c3c21f85250012113c20586590cea227c45082131112227425ecc99196230d45ab8cb888173224756810d1a4d0d5e303835702a6102c2828385824a208c3248bf30e5e02c456180ed12a61e4c3578385208a21fa1c2c125104602c456186a707762c9425e85ed0eae2664106838508a72ebc2e7440b86ae0494664872f0535054e26c81530da64bf40ee435780120ab615684e311050ab664c8cb3022230d2121d1fd2aaa0a02119cc9b1a7a04046cc410b824e042c00441d78f820d5c1d64181858e0a2a091d2f5001101560d9805513a606bc2e6952f192a1e62038c3bb00b2)) (q (ReplayFast.packedGroup 6 0x80431f86a700061b720f6c3bb040201dc14786f1175e0a2c17e8d25076e1f0c3c781ed053e236409a8bd0853f01dc14786f1175e080406f81e71a4a0a2c3e1878f076e06a47dc86a7077618fc092809f0c290a3e06f81df00ee080431f89bd000602b4ab78c8d0dba0a74768828d0d4a1f743c9840b03522ad41cb420b88e201a4105829f051e327a14fc44508963272105c471041601a211fc47100d202b411f84b50556111c650829f19010aae6798f06847f11c403480ad047e0aac2258ce9051d0aae67580ac847f11142249068840301dc06f820105163a34353823f00d2349415581210e7a02b41c282a108920fb455543858c9212ac36e42ab80ee08041458baf0de20fac692878f158a08fc0348e8d129a111415082ab024a0b0c0768295070a246a1f6c0ad053e0a9461742ab84023a3411f8069129a1114150807705162ebc3788d250f1e2b1414a8e0285430a841558a571a7d0a866aa8e8905423bca14cc03b0582015c81f813510ad08fe10086f100ee0a2c5d78d250f1e2b1411f85190506143443a93cc847f08fc100828b00ee2ebc3788d250f1e2b141418471024a03b414a8875081508fe100828b00ee2ebc3788d250f1e2b1414183bb01be048408d808b00fe1e942e7829903ce08fc36a844110e908fe1dd828b175e1bc45628283004e1e942e78d250d4e08fa14cc6cf280621d211fc6dd09524c9c09a950f0c29080603b864b040211e4100807705323b4411f85190a4a323214cc20105321494218429980ee1e4c05682010532192c06f823f0a32323436e829d0d4a1f74ab784b9081606a4319839907361bb211fc20108e2100411f43eb83ce037a1f4c0ad00d240e4646856084173c3c65084471e0d080603b8201184a01dc001855d191a1ac4056820b282e1cf449c420180ee000c034820107d2111422483eb07da31fc3208c8d0e7a329c1528c3e87db309403b43eb80ee309405643e980ee309411fc077000655bc0568a6f191a082c39e8d6b054a3c32105c0770d4e04940588537050d01de06f83e900d201dc14083ed2ade1304105407787d201a406f81e70502077448484fd00ee55bc4de83eb04a6047c39f8529103a2a4c9108ffd047d0fa606f81e70502077448484fd09720fa429286150ef609240cd841087d30a0425c84db137a24240ee81250162254c1f444db81be079c0ef84db03ba0a0448484fd0c2a1dec124819b14ca540c19044db850214944118125012e55a226cc28512b51306222844904a6048416f80ac8973168c56a44b59d420a7c78740df877613e402a81af13a606643e580de88f3025c5bd44738c96323436e8a930ab9113e2559554872705f401d839303dd1106076850d054d10c6ab78470880b4e6c30a4243a242135c05684710086090c983839b06b90ac627b84eb16fd0a9e3098adb138a10c47df84cf15422dac38585c90c92191c412881084170a9c158820b1de50fb629d820b124235621f5c0ad0562111c16fc2df116a23ca158c2a704160ac478442a79a7e35a41538d54878f359c61d8d6d08e217121cfc50900d10da633e868107f63332182c27d0515031e3b5803d003a0c1406342d986d20b620adc59f1012151a08bc0d3245e056c43d83e50ffe045a1bac66b003228b2196cd1d19ae2fe468742ab854a0aac73742f5857232f216accad1dde04346a840c38f0a030c37d85ed0da210dc85687b50b920b342b8873b07e90aa62d58068852736dc0818d72848f330c47882b4827b04f47398247190109b6330865d09a507de0ce839082a717448c6407780ee000c62694a523960cb2011c39f07561a62001c0230956192c1f5811f0552147c28c826d03f20f1c07f8153033606740d48cc30526568c17a83ed05aa01a424580ad186a324c6588c4918ae1b1c30a8003006a07dc05587ef0e9240bc33387b317624a3c2f68cbb0e9e0dd21f6c3ed015a1b6a1f6c3ed14de1b6a1f6c0692b4611242ae86da85eb568c03482f505aa1b6c53784490ab90b5632086da8527054c0ce819b19860fac011811f05520f1c28f82d482a701dc0a981b080ef008c28f83c700ee0a2413680ad07d6077c154956f0526129c0bd89cb261a06c42e385c1033a0f441cbc633114a1b0c1cb8a0080ef008c1f581df05520f1c28f81f9040e0fb40d8801f10fe189c0cc8615043e0c8403b901b0db6230a1f6c6db00460fac0ef82a90a3e141c28c826d078e27f430a81dd04f62b8429e8207041207e436881ad07da009c3df81310bc616b4a5c909d04d10fb6512832087d709b40fc81af13a6066406f438198a636cc2248dbc85530aa40c3435783f2274c3b842278016182c645822704d10aa61e380230a3e13f414489cb25bd054e32594aa8047008c0a98c90851f3c142248f0e82a7008c67a9326804709b414792150362008c15493372a5e1a140a942a9851e0756655879880470f1c1478cab242a06c4258847f03aa06bc13681df008a194409281dd0f324cdc2aa815105960b1c15487d30e9a2c94011931a85531f0430a41d5851e0754258428f8db601140bd426d83f200f413687cb192a07e413687cb1c3909b601e81f9035e06c4090826d17ba12d42588c4d0902025c03e87bf206909b60ee81b113961b6a12ac00903be120a122c4050c2a52b4065422f8212043c66e420d9966369c08481011aad) (q (ReplayFast.packedGroup 6 0x36206dc5a320ba1854292873701b603640f7894b064102fe81c804503f202fc7e8862681bf17040d840d983ba073402c40cb8bc61db42c840b5826602cc05a40c58ca20f0c0fc800307f61e642df823b0ecd02fe0a591fc816f31c40868d08816b1e543e88faa8027004c01f9535010602d40be81430776507401340b5802600fca9a8083015f0eec31340a381b2373c1928df2810b3a841998f8080571934abb40138056004c140402b9c06116c230803f21b6004c015832080df43343eb92ae805700ac04b848280570eec00186210b4614e41fd802b0fea411c0b687bb015e46b43c78fe90515004e01f800303f20f0c8fe903926a6116c00983fb056a01bc0048429010a00ac1908621208e05b43dd80af235a1e3c3c985f50146121405a82b1039d02d646780b506523c5205ac329052502be0f7878a8057177c2de85bf0b82178401589148147189c3c587bf038e02cc0f785f50f1e46b2037c00300260ad481c803f012e218a027c7090bd900ae2f285df03dd004e0ee903923fa00fc0fc8003189a02146118626800700ac0ee82810026000c037804f0f32254c48284b903c9013e037802b03ba0a04484895b009e295400989bd09422c54001878d132a193c3f48627041e15cc2fc85f71c36094c2588a111fe901be015828114aa004c2508b1502fa4b7431387990102193c107404f89fa00ae00981830056013c3538287016a256c009878f184a1bc4229402b80560a2a027c013184a1e0402786f1175e0a2c74686a700de253405780a3016e1b74324864705424fa422280691f7a031205bc0a300de253414586a7009e3a345d786f10f02004c00183b7118e102c17c82990bee12a4150844500d209945d940a3815e01bc4a6828b05061a9c5d787810776004c00180a31a4a201c1e780b70daa185406583f7060e0e4c1db40b780060c541fe80fb054d02be037828b05062ebc37887810d9e02bc05181a3079e3fc457140af8f9a143c1a4406f80de1cf4692406f85160a0c5d783bb0026000c057806f0a5e028c1e780fb07be00ec1db40a385161a9c5d7801300060edc463817d03dd01be3c0828b0d4e02bc36e8647016e1e52027c0130c7e26f43788baf05161a9c027873b0dba129c9e68013137a0a2c5d786f104d5013e00989bd19a2004c4de828b0d4e18fc36e8baf00060edc463817d009e2cb48ce84671209013e00989bd05161a9c4638baf076e06a401d817d0c7e1b7437883bb00061e0417c82830d9601bc16591230f8a013c0f7406f802626f4145828300060a1403791c50686014c07e9315104101be4ac832080573094009c02b0026000c14086f1175e0a2c353806f0dba18fc324823f014637bc2978d250af618543c792851589028e015828105161a9c009806f0dba18fc324823f175e1bc4051878f0bf243fc562406f80560a041458baf0de209ac015828100de02be25380ae816f17e427c406f80560a0436a828b0026000c00489e101620b2c596828500de185406f406f80560a0405b84a9047e0a2c001800913c202c4596806f0daa1a9c5d786f100260be446393150bee0cdc3c18697297102de015828b000600244f080b1165a02be378840a80df00ac14086d505162ebc37883bb08fa01bc2818271095e1d9c14a8ac480df11f4015828b175e1bc414083d101bd00ae015806f03ba242461c40ad98c2473c0878cfc80df02dc056819d100900ae051801300060024015864b191a1b74550829d051a1a943ee80bf0f8a01bc0a28029243a02bcab081c503de03f42d5956f260905160158013191a0a74146864b0dba1f7405180bf0f8a000c55086a526fa14bc263806f0f262fac4e280ad033a06640cb814503820c4418f8916828b07bcab040bf8056004c64680a3017e05ec2fc9560817f000c004802b0026323414e828d0c961b743ee956101461e4cab781a9156a18cc1748b81017e350427b8b968057004c05680030012077416f802b01620b2c4a9814503d6094c08781131a8a351c38989090492065c16387df1a7907ae05181eb0bf20c320f5c14502f7028c0098614828b077401580b112a61e6416582c7175a381c2bd89952ade156479e402b8146004c0018009005231042fc802b0c9e2072015c0030026028c0048029188217e4015817b0b964df4385814482f7000c00480290026028c62085f90056178417181dd028a1dec38584d90b9d051600180090052004c0518145188104a62e183c30959037e009800300120a2439487950162254a051ced10006002439480b1127e0be4561406f87d211ca009c013015a0a044848804802701bc36780ad07320e6c00991210f9a037c05191ac81bf53d415082f90251004e00186cf00de02b4692873d0e721e4c36480090886004c4a680430486108a037c6bd0d9e01bc0bd800b001a037c39e8ed105f20a1a06fd56f0006002401480130f9a143c96980fc802702b4004847104160b941528013078d01de161872880df1cec39c81f90d7a1b2405680030012268c4b2867d0bda01bc3a78bb7064e2d02001c077040218fc1dd80030d7a1ce406f867d0bda01bc3a78a6d03d6084405641eb937a070a06fc20100ee000c39c863f1a4a20ac768887f048d000e0f688c900ee000c3788baf04d601dc00182010c7e07b406f8d250d1238e430a40df81be07ac241400380ee) (ReplayFast.packedGroup 6 0x11ae6168c610012044463544698512217471340ad815a0022233c32b03b9119620880d888c708c402a44618ab610a63a180d8883f38641c48080878b104c5c64369800609ea043c1e7010d0cbe94480d885471f240124081810218920a9c1e70c0100960848024828b0a54009806881030d94040408d807e0a72043c137085102065018081030a2cba040ca0302a6021a010c08d0102051401041538776054c59581c3a206052c2d288cd0eba06c43138ff90102261c0e141538c4a054c1b18a950132483c1978bc4810f280c312835915d6189420f8461010e074c1518139116e0eec3ac8a5b06c62a5400185e7280e087408c826912820d6e1b480d885470a8c230815329e60aa4197920e854711840a98165178a0aa40c5415382a62c84171834906b65292043c461010e06cc0a9c13902a62c82043c46308c21744312841f010e1dec3b7925f2a162ca2043c5e71f46222c08c8b371cc625041e280cd0546021c59f44639d0a296a230c1652a3a2caa22fd41d12551176148826b09a5116e0cb810103621f648e644598e721aaa22bc2072aad114e1da80d888971694a7944478522134c220c6fd01b1107e0ef841f03be06cc0a483bb035e110430c44438c9a0a7a220c1df024510fe0e2859082a722dc0a9875908020e5a21ac1ab01b110ce1468291052910c614884d28853043c2fe442581da02d2211c0fb22b51086034940b0525107e0498dc088330a4426740ff81fe556210bc0ff042d0fce07f83f2882f03fc3fb42ab81fe0aaa04dc0ff0135105607f852e81fb03fc07e41ef81fe429a095c0ff03dd00260958008824f049c004427184e20022135c26b0011022e0458008876b0ed40044097812e002203fc07f0011025604a80088827147c00444118a260022207c5110011047e08f8008823b0474004412182420022044c089001103b6076800883bf077c00441e783ce002203ec07d0011039e073800881d303a4004407b80f60022071c0e30011038607080088237046c004440b8fae00220f9d48103e50bae2cb82ea87fb000c273431d8da60c72101c00304050fde0fe8bee834b000c0d243ed800616621bfc2e306fd054e2ca815287d71dfc24343e98ba622020c3c003030d0f4ea98855e87a3000c48643cd800615921e3c00310b10c4e0018312877f000c3de43b9800632421dbc003161d0e66001898e872f000c546439380062c2a1c8c00315bd0e3617184b0870b000c5664349800627ba1a3c00313850d160018950866f000c497431580062a1a188c003077d0c1e171879685fb000c9c542f980062e92174c00313750b9600186c485c7000c36d42df80060fea158c0030dad0aae21f8530854f10fc2d642a1887e107a14fc43f08490a7621f8420853310fc347406988ea01a214ac46d00d10a4e2378068851f105c034428d8a1601a2144c45f00d10a1e2308068850b103c0344277882601a2138c51900d109ae286806884a7118c034408b811601a2124c45b00d1091e22c80688487115c034423f8d0a01a204bc09700d102460488068847719fc03442338cf601a2112c41500d1088e20c806884231a0c034420f88d201a2100c46700d107b6235806883d7117403441e588ca01a203fc07f00d1020e0418068811f023c03441cf8b4601a20e2c43500d107062198068836f0ebc4a24169800605a20d1ca5d0ac62dca0bbc1770011066e21b88bc8313000c2a640d981b2073a0c1c00310b24cca0bdd48b03ee0f347c9414582fa189a099c2790721049600186b8821f01a4291800882131484034409381260022080c0030db6203206dc51500d103662dc818906c60d649c98aba817f02fc61b8105189502fe084810f19bd02de6d68d63020232fa052c233014a041c0868cde814b30dc0818c4a80df000c1dc4061800609e2028c0b71c5d00568fe805120720054626865103f2000c33f875d0bda17c40db4051802a1be4328903923fa07e4009800328923134342867f121a1d9c3e887990d8a00a402886d10c2a09dc03081a91f55018600186c50166122407c80b3114d01460228c4d20721a1432891fd03f2000c33f890d0fa21d9ca2485a307863f6c0528131004e02cc2fa40158ca247f40fc8003002a243400990d7189900560098015189a1e4c134805103ba0b0c014405180260054626826923fa3f4c0fc8651008a40e405f845700a207e406c806f0bc6411c030862681b317e40d9406f8c2a14943f4405184d219a447b85870b1e1e3424380510ee6088c1a383d280a3161c24386690b1e000c3d787b1043e0e34028401583f2194402280bf0026005403787990ece19a41348c8a80df07e40018621064100568fe80450ca251240fc9039017e0f0c009800301b20fec3c787d101b6115c8238131002a17e40378058802b004c02291fd2072194405f9449078603643c7800307f61f4400a80db8006168c0fc905d08ea166421a8135004e066c7d580b3005300a405ac1250011005600183fb23fa0114a2481f92072115c8238131002a01be02d80b5004d00568fe903908ae411c00182b507f601140fc80bf0026016406d801323fa40e42d19155289202fc0fc800303523eac62692fb04d200540378345044a166206dd3e303de504c46240d9a89207e43cc85bf0ef61d9c2199047026210cc82385a320ba036c2fc805900b6))))) (q (q (q (ReplayFast.packedGroup 6 0x31412e80cb0af615f42a982a704e20a6c09583db175a3aca065c31305c6529406284b308fe11f42de948524520b3406583070242047c32781510262051c956830882a354bc02083bb02a2009c47b843b02de0c82183c0cb0626031417194a5077e52142fc8041096611fc23e85bd24520b3432783bb025623141838309877623dc3dc91510e9a10f42c8430780820eec18392ac81970efc17194850bf20c4ca528041018a12cc23f85cb24520b34327825d077609c425e812b07ee231418481c101961852184c7b917da1852170c17f02fa1bac41b80b6820304ac4b840c5818a0c4c6268396818b0b8c3cd88c30b620b8c3cd88c323ba04041dd8003069206bc259804305c21854209873f050227ac062829f02560c1e0a388e906410b86171879b097a2072167c1b10366065c2fc812a856b070411d81ca84df1df43b0425d85c60772053c0a706220b8c15a40a7814e09bc171825d039e3fdc140425d85c60a04053826f05c6097425982851fed0976166826f0c9e029c25e874f04ba0eec252847f090217b40e086151fee032c98585590f764a42166c2e30b860f0c25940a7814e0f0413740a785c60b343c080a6859b09bc16680c903610b36137874f04ba0b8c00183bb059a52940d784b324521f6409a929108fa0aac090811f0502077432780412a5e14b44018026859b0b341c98f7e859b0c1c39b873f04de1d3c17183bb294a12cc18992290fb24a442de8ff70c9e54bc3df959311dd0ad618a80a684df0b8c137429b897a185212ec2e304ba09be5c5834884bb0b8c1dd825d0b4209bc0d6901b083a005c313426f862a17e487f425d8e9e0974326876084bb1d3c3b083bf242217e4a934219868a04cc1e49290804b1f340124215845202020d3c50f01b1059e39691350e0904961e78b90822709e404041058a7e170c2e38913004d02fe16480e481330aa404c818a816f058c21f40ad866e0202034cc35020a3122028c04312e1002605f80b6800f07040344001815a002400081670226014400381251c5a384c186870f16ce1cfc1d38e2a824b0c34387810d1a0e33e416795430e7e0972056c007042a0022003c11300a2059c0038001001202b45b38125041e069c0868cfb19f254dc32d8615105a1e74171884f0dde1052107c003056904960568b6701b2044c028800700aa0004004805903ba0c34371820f041233f471686930c2a11a4989865f04dd02b6000800916ce149c089805102ce001c00180ad0f260ad40d3810d0652342a056c00708c60154001820704122d9c06c80ad022601440b380010012135c02c83bb03ba1b8c10780b11796384c67e94310432013432d8693002a389c24c8635024a554445442198bbe4ff406d93130cc2197c301805f01f9083e08687151a0d069eab08463034d02b6004820f022602b410c81dd0af601645b3861504df0b1c9cd425d874e341210cc05500122d9c0b3873f04d102b600480ad042b1cf45b340ad801202b4107c5f316cd02b60048001000e059c0898051015a0b8c20b40ad81b2118c1078003015a0ad40d3ce171c260e0c67e411382ce001c02a800900b20eec26481a70e62000c10382b516ce0b4c4d6821904ba044c09b82e30829044e169873100061a84264811313520854891870d0cca072a12ec4ab0029044e20f808102262f341b78bc88227132412e826f003a044a137cf7f061e009c3aa8fe484bb005c02d92170611086602c82d3135a1cc43258003040e1a8426483bb042e0aac2ef85f306ae43fc87d851b1076017a10ac7ad0f5e0f4c545838e834f0a6c02c416780b20b445b3805900aa001c12e80010012014423382c30c961cf4ab080d9040e02b47118e1700b201741dd82cd044208744d6890b08e102b608687191a0901265f8874101b1001e0038e0505022d9c71183330f2638c2003c2810002043467f8cf716ce0ccc3c98d0a80030154000828118b602b45b3400198c2319461682a500b2081c00082b518be02ac0038c6d0092317416880510e324dec82082e0800f30b46308c65054a000415a8c5f015607d4103800908c6097462e83e702ce014432d869b26f620cc41382192066001c19c833b034e31a410a874b0e9e226c31c8c72842b31947c9832718a9069e255917282cf1cec02c84c905a61a8489189ad0f3a0dbc19e8214800331d463781dd18c2002402c800105961cfc028871501b1000663781dd18c2319461682a5040e0824004846318da1c7c06c87370656014462e81670a8231941528d1f0d6a1aec4548c69042603749b4848b000200143cf41678d2631941528d1f0d6a0a7c4548c690426206c5df404998da31846328c2d054a002423182b518be31d40558659054a01641dd873d01b21c6402884c905a626b41b78081112a09bc4198339104e069c9b48049004e044e0b380fc815b3194199879318e50026085846b015a044c0044487877600240938053125111e604b80088217042c23a4473956e0202238c36f0101042e001805508c611cc70f8e3d08f2340c085847101560b4c16882611c8a3854725836f067a4e4223cce4d1c52000c02a84731c3e38f46818471015609849bd8e4b205e0f9c41e8bd488e711d4085847100aa000c165847288eb38341928e3c88e70ad4130846088e3473c004446f847e0362236c1370bf907de0fb83710101) (ReplayFast.packedGroup 6 0x100420888930e7a37441378237054b099c14dcab9155e174c2f78273911a21bc1f48ab284df374c37a874f04561132064ce991aca36bc7ba8cc101521cd2061c26f04e6032406181a1050221fc3248c3c8193068415086cd0501030e061910301910a0e2e581990f550326134827307e609bc0d082810c921cf406e803f00861ca40d980fb0ff5030e134827307e609bc0d0864d0192153c06e81b111f626e4449828b0776065c360873d0e52030c16382c3191e090413381e084e706845b1426f84d206845b1841684d308fc32484ab01ba0a8497b85f901ba010c43f81a101ba0a842d08043085a433212ec1850905014602881b2847f0684140422d8c9a080e01080dc800f08ec003403180622ef4391871b1ec107fe26484148173186405c41f1802e051c31341ed8962173c3a886d883d303b401441798bca05e20e3c28d01b10686010801483174f340404187821203620bcc5df0255026e02b809a820705e40954101995e112479f40ef805e33746d2869317cd02c607d80b0803b00742c68583020603bc2c7857d03fa0a040208100820703bc0fe80b1003a05ac2c69161081603ec08181870e521cbc39e84d2830f00ec07f828d1311040e00e80b101de03ec0fe93150816083c18086151a4a1ca413d803b118903be058801d077607c44628041051502c60588021003a05ac2c6857d22c2065c205931505160104081841501de0a2c014809b01fe09840a24103831602c600e8197016203be0e381ae81630084357801d02da04c42c7858d0b0615f40cb840b0bca173c1c380ef03fa02c45af40ef83fa4c5401086af003a163c2c685830afa03bc01d810186d2180a077c40b13c20fcc20a873d0e7e0a040e580412ade03bc30140b18e5202c4080803b06da180c1418080820350dc6b240b19b463bbc0818d5080632ef45568f54803b00740c38100803b3acc018805322c200ec20580ff1f420d0c00e8faf032e08fc1088261047618541dd828b05020b8c3b380b10d4e30841d441879d6600c48b0803b1f420d0c12d81a0820304048b0818709460d3419041d5804247f20c3ceb30062458401d8fa104ca0d0a0a8c6af25f60772088c4a3051500c6088803082530eec15d827906a21e2441a91d8822304047d78111072a0e6c092c323010104462d7918b0d3901868528614806300747d78eb308160ab407d80310e7e09cc39e82fb055d00c60108414803b102c0cb8eb3003a0034007803b022200c403081110816065c759801d001a003c01d8ab7006317940948031018a04942e7830f0c3a4d7a094d54f05ea04960c380808223007402183be818b02047bf80c4803b007420591611d6604440408151024a07541c4412584f213f44e58d248223054408881e9059607547b580f505723bfc0948cbd024a03fc0f684bd03fe3d8a0f4c15103aa3cc2088c151022207a4772837103aa3cd20f4c2cb1eee03d46478ac71e0603fc0f684bd03fe3dd2088c15106da07a416581d51aa23cec07a82d51dde03fc088812503da12f479c81ff8e3203620f4c36d06de054476b81d5826a2cc20a8c1ff03fa54c40408f3102a20dbc1b68ed682a307fc0fe95310102331c798401d9d6603ec00e40c5980a0db460e401d9d66031400e81508357359474c8f7725ce3dd20c3cc8f06da0b520a8c3bb166100767d78eb3032e102c2f2801d0a7e04d40a8812507e6201c04081870356323c79a8f4903da0dc477283fb160506ae7d78eb3100e02042058151024a0fcc0c582cb03560b541b682f4835707b416f874083170b7c0ee418792323b42092c125158d05461ae812907360e540654129881a3582092cd751eba3c5c79b82a506da032e0928080818b3ebc2058415018a3d747b980cb025204d479b836d100e0202065c1ff03fa54c4065412996623aca080c197028e053c1dd88e681973b9c04040c581b2316427583fe814f0824140404593c202d2010c0a7008a008433e80c48043008417180a7008a185c3058acf03b9011601082e303aa008417183bb01960ee41c6847f11ee110c02282808197029c065823f0189032e053802105c60eec23086f311ee029c171802108c249bc0d5800307762e345fd820306260c7425881dd018a208c02181290b7a120416283f700520b840958096818b008417181e90771029e01082e30776061c25883b9242a11fc8ee81b10c9a0324053813703ca1854062838b013e02d2062c02106fe0b8c90a81b1096247741dc80c9014e0aa40c381370c2a4ab423f864d0dea549c0958da108b60c82053c2e3004248540d884b123ba0ee406485c306fe19343b0874d030e1f44a93804325361644956914f27e2091c0538c4d0625029e171825d07661182010c0c50626193c16680cb094a011401080a701b609c414281010bca065c13785ce814f008418980cb189a011406280a705c60eec06481b30362519c31385f9032e0b3c3fd8121043e20dca00832080430314189864f019601140c581510041062e15485a5053d0546001827b04b900861dd831301963134010804502a205be17b818a82a30eec18980cb189a031406486eb051237a410f959081970c4c16680c50c9e0b8c1dd84b3294a48a41df94850b7a11f4a9785f90196077c1f8817f02fa1bac0a8874d0ec1054611680b704d21cfc15540cb877e0b8ca4285f9294a)) (q (ReplayFast.packedGroup 6 0x4118809f014a0684182800f0046394c21380dd0a72002400881fb0bda00fc028858900c6093413d901101c9014629c8231174241ba01fc7530e9a2f42008c231048e094c0d08305174608dc5d38b1501ca17b43b3827b002216443a6879880232e8c2c787bb064202dc0af4009801e027c052802301ba394c00480010462068430d80108047000411881a1004628f414c402383420004118809f014a008c51e8688804708041dd81a100120004118809f014a00463318233046e0144122400f80120004118809f014a0684008803f00460a0402882370e720912004c00104620972000c009013e0004230800f00b6017c06c83530f26440c241405f85be118202dc00901360b5c04f800108c2029488d82dd04f60684182800f00aa02c402d92dd179e017c150842700160b7c06c83530c2a04dc0f38145052203f202fc09f0db6118202dc09f000211840d08108801f0684132400183420c1404f80a50012026c16b911b05ba28fc13d80b10002039c02d800f00861bac0e68135121e0c82007c1a1060a027c05280090136446c16e8a3f01620004073805b01da0a0435892dd03661f040f3862700be185c061867d0c2a003c004809b147e06841878dd28187079c20080c304ee08cc14d8aaf157213cc06c40c383ce0a641e2829b155e13b455c405f813e029404d911b00120b7400080e70c4e06cc08d81a1060a28fc058805b01da17b402f80c303420a0416f84570d11030e00781b303be079c83c92dd01be237c0b887570b22153c153825280bf10f4123405b8da2197c46e931b0ee60eb43a981e2800302c4004809b05ae09ec16e911b013e02940d083050186036c12381050a720004142828f03e2009c51c805b02a2017c2c3865f11ba041c2ff81a92199017e02d85391fbe017c2e080f4820b091c0d08281020a04261899450820b027c05281a10502531426680fd00161b6c21340db83420a04058800901360b5c13d82dd013e029408282a101b61b4c3309312820b027c052800901360b7416b827b0162030c0d08a3f22360c1408280df25ba43340d885cb020e03f4266858d0b16198437a81d70275041e29c805b00be4a7436888dd0ee50416021820280031e2c0298000818715e412980db0aa2030c0d940db85420a7c8bf800b01f9030e2d085a5025502c6004809b05ba02c4185409b80a2015e00981a1062501460d0828b013e0b1c02240098342027c011800905820a2a011c03f05160b0c0224009804607ec04f81a105160b0c004862700ae0112004c1a105160b0c140809f014a0fbc0fd809b0442087c3df80270c320414375829f28a2014409884a9018600240bc824903ca07b42c840c3812e02d204dc1a105160b0c140809f07de07ec02a809b016a015c3df8384813700240be809a80470e7401180bf832e00740d84023818608ac1108a91004602fc04040c3873a07ec04f80a503420c1406180db043a0eb413c828a81b70e740f086110575030e3688c16814b19243218460813f030c14480650212036406d809f0bf2029437140bf84520a92052c1a101b602fc43c8065013e17e413980c3021e0a2414381eb01ca099c98a82790596029487981e0813f036c04f80c300ca042406c8289050e06845f880e5058a099c24140db820e113c0068065262a030c087839f001603f406d9451036617e41438728820f030c04f8289050e068414782ab03fa09ec0f88027290e120a081c32b04dd027e0c2806480ef052c0b7406584e609c40618289050e0684155827d04f609e40328b6300ee0b0c2628267047e1924227945104d2002c06f92dd27860b1c0fe80fd051a027c0f08615191d01de15580c3050e0a240d0807704ce0b145b1806504e2090c081841509aa172415c86490c9a1e62081c1a1073101de15581a116c609c403280c304e609e403b844f050102967128c67020e361a03bc243050e088c02182810e520ae496e873d082a1354164870b03a20292032c0c3050a09c403b8415034207ac143828904e60aac13d8279051e040c0fe824303560a0c0f881b112063f4c03241ab81860a141388077082a0684143828904e60aac13d8279051e040c0fe824305860b0426a84770b9603d61a782ac80ef030c142828f044a0aac13982710512090c14381a10e1e09f413d8279020607f414081f10e7a009c03b83f50e52521c07a82c703c206aa0b5c8f70f31040e0fe82c505920b2c13383df02061cc41404103882a1c2c052c1e10149019686687bf00ca05ac0818e108573172c95381b0855b04ac0d742ab83420a2a152c91f102901de03b828a84e7030c1448287034204f2138c0c901860a1c0d0827106560a2a138c1a101860a1c14480c904df099c02a42698a724a9c83c40c983420a0406183b504e2032432486b104d60a2c17283bb05120a1c20082690c29067e0cf929884d303643688269058a0b0420242698482099c5578ab904e61f82064c1a10502192417283bb051603243bd8672819306840618287051209c4134840b01920eb4a74813d03c103260d080c3050e0a24135811f04e20a04358828b09ae100406482c104820a92134d4f910fd030e061826903422d8c140828b0776192435380dd054200fc02181b30362047c2e5826f2712066c47b90cd079a15e48ff426f83620684140828b0d4e19243588b6309ae) (q (ReplayFast.packedGroup 6 0x1d640248019086a0464731802117120d8c5c98b99157a03265e2852b055211bc200827e811b012400c84350232398c1198003077609c43cc92450efa0d641b1822917262c1c55e8209013a1d9a03cc073003e006403c8759011a10d41388b9d072a0c641bd407980e6007c03c835900322c0203cc07902960eec0e1844a80f3008400f808d0bba00645ca8233086a06245ce8119032a15ac3ba839506f619e40178b85062e01e4246854a81370e540c4408d80322a0200fc019003e16ba032c01907e2052c03280818342028a00fc01f0c1101761ce819c803f0064024809b01be03d400f80b1013609dc34e401f809202c427a80030552007c0468441038e0a440858293099a05f4a62401f809202c43d4888b0006026c3b4811301be0124261909f0dbe0e7416b82db00ba03f4040801e816300843c3409b80421e1c2e99245086a176a039c0210032012421a80730cae17a4314866d0ba613d4922841b031218b2039c01900e628a2046c441000101ce0108049003204ac231807309ae13d427d84e913c6286423780f3088d01ce0248435003204ac085808d038e01cc4ee801900920464731809b144502360108049003204ac085843508c601cc1f990a9111611044ee808d13d2026e5ef8188811b000c10e808d0b0228b2046c0db03d901ce02480190256000c0398049086a006409580b1218d01ce06f813d049208640b74019830a00643358073004b10d451640198042012404680e1013600643c38231237e009204dc0210136012404680e11712176c08b802481370384024808d01a603240c29315034e036409884e500da333c04d8db8811b008498a808d01ce1e42046d3150c1200940649315003210d4070804909be01b409d8021235a333c53f808d057d03860d38769003203a2064c185034e0324510836501c103a621a8b9281cf006421a8a72819303840648019262a10d454440c9830e10ac07080190092034c06494df022e21ec40b85012a7a061451681e113f5032601080e10032061c0c280491712039c064832f13ed039e01080e100322e241af832f15f503860108787034e1da498a8049030e0384917860881c3061c0c2887b102e039c335804927c20382073c0e7262a10d42f540e7830e4c54304887b0f3a061413c88170092476c070c2970272003a064c02108560e940ae94e5143903160108e568093091402483bb13a603140918770818b012402a89d3077601f43b840a788f20152050c0e90f7d017e01f941280930eec07380e104660a040248645021e126a024c435046e077405080e70816077c0f380e108ca000c0648453014e047c02f82c100920e540634049809218dc3a4863d04ca03bc9a7823d1969017e06383950c6e0f9402f40a78042000c1dd8109020a2bc424181dd014e1abc164876702f24f7c06285ce81c3028405a80e101e708cc13440e181c211bc12a40e18142000c05a80e103be039c1dd8233048a0774322827d0ece1a343cc816b040e2eec19040e783be08cc07388c30142091430582590695039e073822b0641039e05081010006000495682330776039c2309267023e09cc2ac8245044e308a073c0ff0905028611980a0818f182411785ae81430a6c1dd81210502077425080e702020b2416280c701e60d0408981a104f61eec81683550b160a540eb801703be0282079c1df0641031e0ee82c509420a041dd8645137a03cc346827b012a01fc01380c70641039e09084610506039a14dc121053608cc052846085370a6c04983208537091414d823303b90a6e10e808900fa0eec001827b0412009c0638202845f00843c393ab0bb50836090805480d308341178068808b0b2c02241c9839200720e5c1c503950a663878bda83ff1c3c0ff40618e1e0182146c70f082d0a263879388842f1c3c10b40c586d6031206cc2a301b104a638784148103020409480d8843308640404133826602020bdc17b01010a1e3879312850b1c3c14c428388b2036213fc43301b1009601280d884f30dd406c42778aea0202139c2d901b109c61fe808084d3208c06c42678e1e2072038c70f00e1099615780d883731c3c0dc425d86d61f8a00cc01901b1096661880d884a7338406c409d813a0362126c83501b1092604083b701b106960d28080848f2c24040424587320362121c931010108de040839301b108ce16f80d88463020417e80d8835b0dac0d6422986d6449a111c36b0fb5088624e8080843f02041c880d884072ffc06c42018e1e1f520fdc8e5010107c64248080831f0dac0c741ed947e02020f5cfbb010107967f3808083c723ac04041e181b2535c04041d786d6485a0e8c347010107363878fd8835741c40404189831202020cec2bb010103de07b808082f30ba406c4171a1fe02020b7d1750101057e88c808082a34354040413d8f02020209dc7cd01b104c63e480d8821f1cfc06c41098e6e0362082c73101b1040637b80d881ff19f406c40e78e8a036206fc19d01010376387861481b70f2404040c3879e020205bc3cb010102c61b583dc814b0984140409b80a603fc00680fc80c7311c6cd84491b3d011e103804680bf04047a1405b80fa24a2028c04104b2325201fc27f0101008e21c80e9099d00460be810a801f21fc04040098342517c6ff40018342027c000800908c21b6c009813c8013) (ReplayFast.packedGroup 6 0x61c001820f0cde018c054809f134e0384162805903ce092425b811f0892310c617812d18ed047e72c8d19025a363a070c11f05a209ba054c04b030e083c06d80a880c7012c0c3820f01b6018c054c0451d49018e0258003041e19bc04f80e100c60b1464380a9188631f46178c7702db00d45fb9048815319bc57680a919ae362c69b8d8e815341443f287e704261fc4824832c80c7061c74f8c831b26348401a82570a91012e001820f01b619bc0258e71013e39bc0318c79089209ac0ee80a901c3047c10782c304dd02a6001809f1cde31e473d87931cf2344c5eb8bd91b1a01641d887f3203a415c6e3932d0f1e39ea031c04b041e036c73881211c09012e03180db1a82012c619812119f9012e001806301b6350404f8d3f089209448d3804b19b6047c67e4063800619bc0708063041601140004063800605b400180e1013e02a40de80631b36047c71341bd841e19bc12882410586311a031c0a9000a19bc00180e1013e06f42248063023e31820dec003041e469c6238103823e040a070c0030066036c0de8005015208e40f6811d01c107b66ce82c31d5d06f6001816d8c62093c37240e18242360a06ec3331e29036e070816d01ba083c06d80571e1a39bc77983330f263c2a06dc0dd0006083c07080db09ae00540228d471cee329439a800513b50376070816d01ba08fc784416d800605b406e80e10c5e11140de8d4482db000c070820f0c5e11140de8d131a7605b43c983331a9106f600a8493006a1a7a0b6cd4b1cf600cc00a86e882330de43724079826e0e7c03c4105839e23dc86240ff87c23bd203cc291028901ce99981830d621b7c04e403786b20d9401b80ff020a046403c90e300e501e60b691b100f105b60b783bd031104160c2811681ff03fc0c28104806f00dc08041318252042a01bc365021200dc0c440218ef605b40cb95030c3e0f640f682cb0042086a01bc5e7006e0234087813103fe4582098c5e7011a043c11083a3040204c2046c3bb2206098c3af806507a100de0b780150ef600dc8818799037a1ac444888bb2aba027201bc3bb0eb211445748015021e08740de85350b2a22dc295888d112222ecaae8037000605bc00a809d041218d412984090132501c04642538bae217c45786b90ef21a54400819500ed07860ca83a103c107fe1ce822080270a640094021804207fc009406180c2004a126c021051a004a124c01300420a2210bc0130042085a018c031002504a6009802102510916010829c847b008415041458042051211bc287002508ce142801284630084210422f84ce004a038c02100e2004a115c0210ca908a61be8012844f008427841b98372004a111c7e1002508864a08012837b00840de421f8976004a10ec0211b95082617f8012840f2344009420392ce004a100c021044507ce3d0801283db008426541eba456004a0f2d3030025078e100801283c3230400941938326004a0eec0210d5d075e35f8012839b00840f241c7839a004a0e1c021257506b68948012834f0084953419da4f2004a0c7c0211fa5061e38c801282f30bbc009416f85e2004a0b5c2ed002505763708012827700842444131804229ca08cc0211435045e0108b84821f00845c0410980422872082c02113ed04060108afa81ff008457c40f38e42004a077c71b002503a626e801281cf13bc00940e18e46004a06ec71d0025036e38b801281b313cc00940c989ee004a05bc725002502763938012813319c4009408d80422aba03cc021143d01ce01089d880cb037400940498e56004a012c3951de90066a6281611052106200ac013002a13dc0c280b100420d9450e40158026008427b84ff1709004e0098021004a1e1a009c0650032174c0098025086a182406d85da8027006400a80130eb2421400980490ebe1d7400183bb002a05cc190848307aa02b410e824d04fa063c0f94049804a1a7200cc025003216ba009c013002a05cc2414013804208cc3cc877f0efa000c00c8049162a0d6c03280130f72080c04e842904a60fcc0e040138042000c1048653002653a2032c01502e60c82012c365002b0084032804900f2009415484fb002a16d40e98019021603ec1f94025804201e42c9802500ca01243358a1d09ea4c4444590a100e644d44fd8363011a279a03cc015125a19ac01080790a7208cc0018015032e1794241832102da02340f581e3031602dc0af875f01661c0c110408d804200540b68065009228743d4888b214200943ba83a30b661e8a03cc021004a019400a80190092372c8ae866b143a13d40568359074627ec972848302da16ca012c015125a0092032c01900ca28a2039c0ad002901964968014803f00845c4401580e6007c03c8065072a0054064406580420234024801f000608cc21a802f00ca372c03b84f50f52222c44790a110ce0d8c47c88fd151229f451b80c9243229341d1877502ca1e8ca8c87630ada1d94ac48899035a166c04c40c9886a00640644077804229c2032c003077601241f885a500ca070c27d828f00ed03260708270811b0eec001808d07e2440c0a585a529861d741018000802b00841f88015043d023601080490032007c21a81191cc6372c046875901b20322070c21f1fee0742064c02106b20acc57d8afd01922bfa06cc0211b96036406dd245031103660108dcb011a)))) (q (q (ReplayFast.packedGroup 6 0xc042ed401b80364c5400d80070bb601bc8b590f302ea06fc09b82d3042e0eec02d406f8036079c3b487b7000e176c55182e5056203dc3bd87c503061b4436f86090093007c23d80c9032a2c6c2b7922c8037001c2ed80490006102c2d7801b042a182401b85ba80db06cc1dd86eb0126048a024c5af000e176c02483db017d012600f87690036001c2ed82230006222c304909f04ba085200dc7690b5e01b403780490312007c0748071003e0eec001840b0446224445d888f1016223433c888b10e63ffc2e9847b01d219ac30487c70f9e05540ca93a52a0606ec36f87010e0e035c06a801b23ea159c21785690ef20ddc03b81a1020a1a745a2813f21de1d6c097959f230d01de00f80e905020adc3588005016d01c6010812a80df001c2ed406d800e176c00f876f0ed216bc06c813107ae4e6c36f801b0e02178c3bd81c300aa025c02c807113a620a2024c04900da474c304406d83a61822035c0e70215012600f85af01b201ac042804880d7007c2d785d3000e077c2ed87690ede1dec92f4049803e16bc06c813102ca0aa404a818c806f007c1d589070445001e003806d030a074c024879d018d001e003866b280a012401b807903ca182400f8049006e03240378079246a222c850806b00ed01e60c285ae80ef1e7402481970b6a474407d816680df061402486ad03ca01ac2fd94fb0e6500dea0e81af036606640368149077600dc013406d800e19aa035c01f0ba611ec0d64049800e01240c2866a80931e74024405d84e20864007404b8006004a024c003001e04f406f807a8027003c089811103a1001e0018049000e037c09e800f04320542003c79d0026001c20580c680931e740038064805708f402186490055004e003817300ee04ac056801f0eea001c0b980770256065c06485af0ba616749888b1f111616ec10184230ed1001e03b81d90c12007c009807703b2001c34e85d50a6a079c064817300ba012433b817900d60d8483485bb03de062414883af036e51143fe404980ee079c0ec80070d3a01740098049026e01e4148804b03420984149404b803e01dc0ec80070d3a04fc3db81e70006004c024817300ba01e411d82110ece0324025806701220b9c0d1861901464a5c099404b803e0a4409b81e7019241a414981a7298a294441484cc80932b4400f401380ee0764304801f00ee0764003869d0baa079c0aa805d073e100c09f815a800f000c03b81e70b420eec025806700d601b400385f9013e2b2c4a48169056a19da003c01f00ee079c025806d00d6019c1dd85a10192177c0588677000e02040d480a9080208940c787670f3201bc7d586b105ca004c181866f018a21b445c849f021a0122062c581212607c42dd40138f3a004c3b44081803e168403b81e7019202042ac40b180ee07643044013802604ec0ae80b3132102a60a3814f052604140e283eb004d012e00f807703b216840f380c9009641a402b80a92189012e03b81d90006079c04f804b01534f7430480770352000c0d1813d04310216124810a80ef007c03b808521f606bc0b881b30d3a06443ba81390a6a175410f86090ed202a4493858110f9017600f80030c121da40f98193027a0172054c39f08d902162d7801f0f3a03640b9807722ba4c4444686790ba643ec0d7817103660f3492281390eb24a7c2fd407b843209c203bc07b00ee0eeca0e8003035e503ca9381b30b820be43df80850b42081498e809f009602a410b81cb00b21684001810704fa0e2a054c3bb0366053c0d78199120601ec02c4085803e1e7406480651c9e0f4409480f9033501ee03b83bb283a43ec0b881b30f7e01ec2d781e50c1101ee54d876314ba182203bc3bb283a06cc3df807700fa015203bd41d077606cc09187be80eb50740d986eb006f01ec091401f816200dc00f4063855208c200fc40b003e0d9408b81850211016e0168058803f0d9401b80630a8201d402d80770456007a03ac075020200dc084876f0776077ca0e81af0366250c09186ea80eb016c01b807703b6018e0878109077605da02dc0df006e06bc0ef8108805b079c016404d810a3d52021c0430489012e86293e9049a073a022c1e7036500e631f80338cba08da016c05b00a9001600180630c62012c12580051856061c06d802d1aba355c04f8d55007220641098bf9058a349a016c32500c500160028045041a022403e812103fa1dc2002c003008a027c02580630496061c05480c5000a00b422491ab1032084c162889d1b2900b60228005000602a404f866f07021e4c0318c4906663142002c0030096061c031824b008a027c05480c50c620b140168c29188a00cc3728005047100b631891ab005a207c3f5811900ea013466c40c58cde313c6d88dbb19c616a439a40a9841e19bc08140458096018c1258631030e000c06d80a901c2306c019881f0fd6031408c804519950316025818701b603140228f78818b012c031818701b619bc0628043008a00c41988dfc81c3036c0228d708153018c10780db01c2369c6dc8793066636da031c06300ae012c0c38003041e036c0548ea51a363a6c1628e5b023a05b46c8411d81b6083c054806301c3046c23a40a980c6012c0c3820f0242383c031812100ae083c70582c500c604840258003041e02a4700816d19ed02a61078063024204746c040638096) (ReplayFast.packedGroup 6 0x3dc011402d80462a8c3e2818511da0f1c36f82e505621b443bd81b5010e01e400a8a210072034c8e0804902ae06ac4fd4023830a01bc01883bb03ce021c022941d004604e4207802d1442048c03887bf144d01e61cf800080df01bc0c28007145901be0c4806e80db01b402a402d877600b2003c3bd000d01de0f08006803f0bac00f40718452007a035c207000d019e0f5800680c3176400f40578ad6001a028d4d9003d013e0eb8006809b2f7c00340438a02001a020d1f5003d00f6928801e8077100c00f403988f6007a01ac5d5003d00ce2e9801e806305bc003402f82d6001a015c3a1000d00a606c801e80330d8c003401386ca001a008c359000d00261d180068003001c00f8001019200240b78f168013004400480130862058418581c92a4d004e00893150012004c20c94c503c60072009c30b039243ea008c0070022004c9ea4011803e0024148800101920aa400c82930022002414882a900320a4c0478083015d0066014800905520a440a281d50012190c0d38018805300240a581a1003100960e9810a8013007c0038013000200941dd80f10012009c015802f019200a4001803108aa01c40728395007e05c4375817f08724ebc5cf4031803e009c01780c90d620ac417280310eb24ab43c983670dea0c6a018c01f004e00bc06484be805f001c00f80c900521dec0b7803b041e024477a8f051fee0e54201817b03e200ba015c01f000e0004064816f000e3bd41ca800e8053068411e8043036218143078ff8804f007c0c280c90296440c1f8875d034208b407a8605029a1132004c01f0776000401280f1030a0324009802702960fc40328008804f007c00380c90056009c1ce80290136001c017822106b2292a017c00706b22922014c01f000e03240b78f4b080629ec2e99328804f000c0928007003e0e547a08f4b0746100c53f4025803e001c0098001000a000c064816f004a01da002d3d5000d0006003802907760014043840b0026029c0008425012e01fc045811b0c4e117420c8139090a1efc013813500d600bc9a2816b0eb228d445b8a3280530eec00280a7084a001404b803d00fe046c31384192a5e32548ee4005803e039c0028281034200ea002c01f0052004c20580e7056200d40198039047a10940188793000900c600f805101ce000c10780311e2635047828ec9080e100c0558a330182096c3f782f31d5d00c600383e7006100d602b8006806703b41588793000a083c05a9413007a00cc03e8862800b007c01480e7051600140264033803e1a84073802900460eec3c9803300c2013a019c12703be02d41dd8035051600f42ab8032806b001c00282c91eaa3c3c1f18f70806700f42518626805300a4019803500730eec01c8147029e4bfc07180a0806b00d401cd4c501da134201ac01f01ce00a411e8003006a0eec07680b500fa0294130825f01120a2c03c82350f1e010201ac02901da00d2014c63f0c8a0a02011c1e7090d004e011828100520a2c002801300f200e400f80e70466013201cc01f000e008c140802905160014009807900721e3c07380030d620eec07680b500ce022403e862700821b7c05b88b9117e3ffc43590f12102044a020c5e100823fa4269858b004e04d421b83ec8073007c00380e705023d747c18115268a00e40c084d080f3007c00380e705021e4c02bcf5d07ce3c5a009c01f000e008c00183bb0052021c05381df0002015c22e80b5083201fc0458485298a009c3df813500d614cc1ca801280d70a041dd87930562018437f806480af00a4076402f95a6007a000c28b0006015c00080b480470684014802f298a008c96e9079077617842fa803d03d1014600f800701ce05ac04c8f0e806b09b4346402f803e00a4017806b014d00be003803500a201e407980ef07ce001c00f802903ce00bc15e820f03c611cc1d08f3f0926354a03cc01f006a01e400f803500a2020469f84951e121e4c1948f0a8103007c01a80510922124c6a2879306523522028c007003e14cc1f38ac8806b007c00380351e2e0f9c2994035805200ec107803501da014405a40418afe37da01ac0070052077c0f3803b006a083c0f1847300820e847a0404187ce001a01ac01f000e083c0018f051dea30046a08ec9006a125c24780ab0f2603043f7902f00823c4c07f8f151dea1ecc0dc808480831a6c832804104e900ee01d800707ce01c2014c007003e05bc06480810052068401dc03b1a8100a6003801f010203240b785dd041e068477a8c011e0a350476483f9017602f424b848f03ea00a46f094c5001e0e840ca83730082200471980cd01a2203c20c9081080605640a04041800e17740ca850106e6532a014c01f000e05bc06480810c9607e401480410b921d9c09e843707424a3478040418082083c0fc8091026a240a048c007003e03240b78ec91dea07dc7754029800e007c064816f03423bd408581b5005205f40958f170f263c549f48085863e128c775400185960002040c281003e001c064816f1ce23bd478b879301b901c6038802e80f70e5400340799de6124c69d4077848e03ec2e4815f0186067c0654071803e355c24c8f4a80b7088c00f403b803e5094788401b80fa00ec2fa40078036001c2ed8e6d00b601be0c2832080b7016c2d780030b76001c2ed80370429016e00d80070c12)) (q (ReplayFast.packedGroup 4 0x71c0ae8990805f000c0c28009077600a409c814b14f600ac375941d02fe052430c801f006202cc0178035819e04a2017c001046229d42bf85850316173c03d877b00d62a0a015c24d00e2000453a402983a6117a00fc3bb003e074c2da93f7283a014c3754019803228d200fc18500122a0200dc0350b2e00ec038803d003e0cd42a24009805606241dd801b006606744968891117600c401481850012178c3bd950b299e0f5c03986df0e0202740e186b1045e0cfc8004009806601ec544800900cd00b603d8066805724b40088a4c804706140e6808c8037077ca0e806c800f008c003802b0006006c09e80df042a017200dc05b11163ffc02180cd005a077c00d402b800600bc003805b111621cc01980291442013c516877b042a00ac0ca80370eee27ec8988040805f000c003802f0ef6542c10a803713f500be5168003000e00a4026841b027a090c4fd401b835e17042e39527281e06cc1dd805500360162016c07b00ed001e0118a290022000c003877b042a2c040159407299e2ae403d802f01d5001e0018b9d1602062404681950eea015c5ca8061171e033c00381df00d9001e01880068047061401187c5154623b415882e5078e1b4436f802d007201240f3804502a64c7409c840f144e014451040498dbe1dec02486228073) (q (ReplayFast.packedGroup 3 0x40e2800d055208c414991030296068419f8604800300540c2824d004a0002007c00302c6005c00583bb001e07ec000c185049a0004001800b001229d40138a7b048a006a007c003002e002c00f80150552071400780630526440c0a580230342418c302400f877600240c2800d825203c454040038056003c01583bb0052007c03d8003001a000407e80688007000c0c2801f00120eec014802b013e02bc0238018801b0034313402b8006061400483bb0052007c09c81430292052c3758a7b283a05fc015802f006e01ec01a8068806f000c30c8015007e017c05c812920d2170c2de8231038206940948a751506) (ReplayFast.packedGroup 2 0x13000e000400293150006065c00081b1003a0e7400480ad081600cc0164009802227e2001d0e323ce000c032840b0252102c00a80311e2d000e205801500021dec4aa8021044e012a000c007030a0024000840b03be23d403a40018012061400a83bb003e000c0058017001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32299 : (runProg 6 (evenMask 217) (s32299,get4 s32299 0) p32299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h60 h64 h70 h78 h87 h88 h90 h94 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s32299 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3401,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5006,Z883,Z883⟩,⟨Z1731,(R Z6469 u88 88),Z1731,Z1731⟩,⟨(R Z2485 u110 110),(R Z7293 u16 16),(R Z2485 u110 110),(R Z2485 u110 110)⟩⟩,⟨⟨Z175,Z3712,Z175,Z175⟩,⟨Z1077,(R (R Z5304 u60 60) u124 124),Z1077,Z1077⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2667,Z7438,Z2667,Z2667⟩⟩,⟨⟨Z354,(R (R Z4304 u60 60) u124 124),Z354,Z354⟩,⟨Z1292,(R (R Z5699 u60 60) u124 124),Z1292,Z1292⟩,⟨Z2076,(R (R Z6924 u16 16) u70 70),Z2076,Z2076⟩,⟨(R u87 Z2828 87),(R Z7661 u88 88),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z606,Z4795,Z606,Z606⟩,⟨Z1506,(R (R Z5825 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u107 Z2233 107),(R Z7053 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7835,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),(R (R Z5039 u60 60) u124 124),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1779,Z6638,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z7328 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3794,Z191,Z191⟩,⟨Z1107,Z5381,Z1107,Z1107⟩,⟨Z1967,(R Z6824 u88 88),Z1967,Z1967⟩,⟨(R u113 Z2708 113),Z7474,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z397,Z4532,Z397,Z397⟩,⟨(R u26 Z1315 26),(R (R Z5729 u60 60) u124 124),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2092,(R Z6943 u70 70),Z2092,Z2092⟩,⟨Z2856,(R Z7683 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4856 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1575,Z5972,Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R (R Z7117 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3547,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z997 28),Z5217,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1840,(R Z6732 u16 16),Z1840,Z1840⟩,⟨(R u113 Z2550 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3854,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u87 Z1185 87),(R (R Z5451 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2021,(R Z6862 u64 64),Z2021,Z2021⟩,⟨Z2764,(R Z7556 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4640 u60 60) u124 124),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u28 Z1367 28),Z5763,(R u28 Z1367 28),(R u28 Z1367 28)⟩,⟨Z2155,(R (R Z6976 u70 70) u88 88),Z2155,Z2155⟩,⟨(R Z2888 u88 88),(R Z7770 u94 94),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4880 u60 60) u124 124),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,(R Z6086 u70 70),Z1605,Z1605⟩,⟨(R u109 Z2321 109),(R Z7177 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3641,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1031,Z5271,Z1031,Z1031⟩,⟨Z1876,(R (R Z6767 u16 16) u88 88),Z1876,Z1876⟩,⟨(R u113 Z2604 113),(R Z7411 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u87 Z329 87),(R (R Z4038 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1213,(R (R Z5503 u60 60) u124 124),Z1213,Z1213⟩,⟨Z2054,(R Z6895 u70 70),Z2054,Z2054⟩,⟨Z2795,(R Z7603 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4748 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 Z1421 28),(R (R Z5787 u60 60) u124 124),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2212 43),(R (R (R Z7008 u64 64) u70 70) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7788 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u78 Z815 78),Z4941,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u28 Z1626 28),Z6350,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7232 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,Z5015,Z922,Z922⟩,⟨Z1754,(R Z6585 u94 94),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z3756,Z179,Z179⟩,⟨Z1095,(R (R Z5311 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1939,(R Z6797 u94 94),Z1939,Z1939⟩,⟨(R Z2676 u124 124),(R Z7454 u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z360,Z4348,Z360,Z360⟩,⟨(R Z1301 u90 90),Z5708,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2080,(R (R Z6929 u16 16) u70 70),Z2080,Z2080⟩,⟨(R u87 Z2832 87),(R Z7669 u88 88),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z614 u92 92),Z4804,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1513 u94 94),(R (R Z5836 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2237 107),(R Z7062 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3150 109),Z7843,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u87 Z979 87),(R (R Z5048 u60 60) u124 124),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1784,(R Z6713 u70 70),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1111,(R (R Z5387 u60 60) u124 124),Z1111,Z1111⟩,⟨Z1975,(R Z6830 u94 94),Z1975,Z1975⟩,⟨(R u113 Z2718 113),(R Z7478 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4543 u60 60) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 (R u26 Z1320 26) 28),(R (R Z5735 u60 60) u124 124),(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨Z2096,(R (R Z6959 u70 70) u88 88),Z2096,Z2096⟩,⟨(R Z2865 u64 64),(R Z7697 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z698 78),Z4863,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1582,(R Z5994 u94 94),Z1582,Z1582⟩,⟨(R u107 Z2275 107),(R Z7141 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3237⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨Z1001,Z5252,Z1001,Z1001⟩,⟨Z1853,(R Z6739 u94 94),Z1853,Z1853⟩,⟨(R u113 Z2554 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3875,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u87 Z1189 87),Z5474,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2032,Z6870,Z2032,Z2032⟩,⟨(R u126 Z2771 126),(R Z7572 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4684 u60 60) u124 124),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1403,Z5769,Z1403,Z1403⟩,⟨Z2178,(R (R Z6980 u70 70) u88 88),Z2178,Z2178⟩,⟨(R Z2892 u88 88),(R (R Z7775 u64 64) u94 94),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z758,(R (R Z4891 u60 60) u124 124),Z758,Z758⟩,⟨(R u87 Z1609 87),(R Z6244 u16 16),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2325 109),Z7191,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3298⟩⟩,⟨⟨⟨Z146,Z3656,Z146,Z146⟩,⟨(R (R Z1040 u88 88) u92 92),Z5276,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1880,(R Z6772 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2616 113),(R Z7422 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z333,Z4064,Z333,Z333⟩,⟨Z1217,Z5658,Z1217,Z1217⟩,⟨Z2058,(R Z6904 u70 70),Z2058,Z2058⟩,⟨(R Z2810 u23 23),(R (R Z7634 u88 88) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z554 107),Z4774,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1430 28),(R (R Z5793 u60 60) u124 124),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u43 Z2219 43),(R Z7018 u70 70),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u107 Z3037 107),(R (R Z7793 u64 64) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z819 78),Z4951,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z6402 u88 88),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R Z2456 u64 64),(R Z7239 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u90 90),Z5021,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1769,(R (R Z6597 u64 64) u94 94),Z1769,Z1769⟩,⟨(R u113 Z2509 113),(R Z7305 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3761,Z183,Z183⟩,⟨Z1099,(R (R Z5360 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1955,(R Z6806 u88 88),Z1955,Z1955⟩,⟨(R Z2680 u124 124),(R Z7459 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z369,(R (R Z4360 u60 60) u124 124),Z369,Z369⟩,⟨Z1306,Z5713,Z1306,Z1306⟩,⟨Z2084,(R Z6933 u70 70),Z2084,Z2084⟩,⟨Z2841,(R Z7674 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z618,Z4808,Z618,Z618⟩,⟨(R Z1517 u94 94),(R (R Z5847 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),Z7076,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3189 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3519,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z6718 u70 70),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3817,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1115,Z5399,Z1115,Z1115⟩,⟨(R (R Z1993 u70 70) u110 110),(R Z6849 u94 94),(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2734,(R Z7507 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1324 26),Z5746,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2100,(R Z6966 u70 70),Z2100,Z2100⟩,⟨Z2869,(R (R Z7704 u64 64) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),Z4869,(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u70 70) 78) u94 94) u110 110)⟩,⟨Z1591,(R Z6050 u70 70),Z1591,Z1591⟩,⟨(R u45 Z2300 45),Z7155,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1005,Z5258,Z1005,Z1005⟩,⟨Z1859,Z6746,Z1859,Z1859⟩,⟨(R u113 Z2558 113),(R Z7388 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z305,Z3884,Z305,Z305⟩,⟨(R u87 Z1193 87),Z5483,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2046,(R Z6877 u64 64),Z2046,Z2046⟩,⟨(R u126 Z2775 126),(R (R Z7577 u64 64) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R Z509 u90 90),Z4718,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1409 u92 92),Z5774,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2196,(R (R Z6991 u64 64) u70 70),Z2196,Z2196⟩,⟨(R u113 Z2930 113),(R Z7779 u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z776,(R (R Z4902 u60 60) u124 124),Z776,Z776⟩,⟨(R u87 Z1613 87),(R Z6272 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2330 45),Z7200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨Z161,Z3675,Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R Z5289 u60 60) u124 124),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1886,(R Z6776 u16 16),Z1886,Z1886⟩,⟨Z2647,(R Z7428 u88 88),Z2647,Z2647⟩⟩,⟨⟨Z341,Z4194,Z341,Z341⟩,⟨Z1221,Z5667,Z1221,Z1221⟩,⟨Z2062,(R Z6911 u70 70),Z2062,Z2062⟩,⟨Z2816,(R (R Z7652 u88 88) u94 94),Z2816,Z2816⟩⟩,⟨⟨Z559,Z4779,Z559,Z559⟩,⟨Z1471,(R (R Z5804 u60 60) u124 124),Z1471,Z1471⟩,⟨(R u43 Z2224 43),(R Z7024 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),Z7803,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4963 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1674 u92 92) u94 94),(R Z6416 u94 94),(R (R Z1674 u92 92) u94 94),(R (R Z1674 u92 92) u94 94)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7257 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u23 23),Z5029,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1773,Z6606,Z1773,Z1773⟩,⟨(R u113 Z2513 113),(R Z7321 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z187,Z3765,Z187,Z187⟩,⟨Z1103,Z5373,Z1103,Z1103⟩,⟨Z1962,(R (R Z6820 u88 88) u94 94),Z1962,Z1962⟩,⟨(R u49 Z2692 49),(R Z7467 u64 64),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R Z379 u16 16),Z4476,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z5720,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2088,(R Z6939 u70 70),Z2088,Z2088⟩,⟨Z2847,(R Z7678 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4844,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u26 Z1524 26),(R (R Z5861 u60 60) u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2246 43),(R Z7110 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z993,Z5207,Z993,Z993⟩,⟨(R u107 Z1828 107),(R Z6724 u70 70),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z7351 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z244 u70 70),Z3826,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5409 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2006,(R Z6853 u94 94),Z2006,Z2006⟩,⟨(R Z2759 u62 62),(R Z7535 u94 94),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z459,(R (R Z4580 u60 60) u124 124),Z459,Z459⟩,⟨Z1360,Z5753,Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6971 u70 70) u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R Z7726 u64 64),Z2877,Z2877⟩⟩,⟨⟨Z741,Z4875,Z741,Z741⟩,⟨(R u87 Z1600 87),(R (R Z6066 u70 70) u94 94),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2311 45),(R Z7162 u64 64),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1009 28),Z5264,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1866,Z6758,Z1866,Z1866⟩,⟨(R u49 Z2579 49),Z7404,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z321 u23 23),Z4012,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5491 u60 60) u124 124),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2050,(R Z6887 u70 70),Z2050,Z2050⟩,⟨Z2779,(R Z7598 u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4727 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 (R u26 Z1414 26) 28),(R (R Z5780 u60 60) u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R Z2203 u110 110),(R (R Z7004 u70 70) u94 94),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2946,(R Z7784 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z807 78),Z4929,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1617,(R Z6304 u88 88),Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7218 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3318⟩⟩,⟨⟨⟨Z167,Z3684,Z167,Z167⟩,⟨(R u87 Z1070 87),(R (R Z5295 u60 60) u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1890,(R Z6781 u88 88),Z1890,Z1890⟩,⟨(R Z2654 u60 60),(R Z7432 u88 88),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4241 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1225 u23 23),Z5682,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2066,(R (R Z6918 u16 16) u70 70),Z2066,Z2066⟩,⟨Z2821,(R (R Z7656 u88 88) u94 94),Z2821,Z2821⟩⟩,⟨⟨Z592,Z4790,Z592,Z592⟩,⟨Z1480,(R (R Z5815 u60 60) u124 124),Z1480,Z1480⟩,⟨(R u107 Z2228 107),(R (R Z7030 u64 64) u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3125 45),Z7820,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4997,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6438,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,(R (R Z7264 u64 64) u94 94),Z2481,Z2481⟩,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3403,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u26 Z894 26),(R (R Z5009 u60 60) u124 124),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1742,(R Z6478 u88 88),Z1742,Z1742⟩,⟨(R u49 Z2490 49),(R Z7294 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨(R u87 Z1082 87),Z5306,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1930 109),Z6790,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2670,Z7442,Z2670,Z2670⟩⟩,⟨⟨Z356,Z4322,Z356,Z356⟩,⟨Z1293,Z5701,Z1293,Z1293⟩,⟨Z2077,(R (R Z6926 u16 16) u70 70),Z2077,Z2077⟩,⟨(R u87 Z2829 87),(R (R Z7666 u64 64) u88 88),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z609,(R (R Z4796 u60 60) u124 124),Z609,Z609⟩,⟨Z1507,Z5828,Z1507,Z1507⟩,⟨(R u107 Z2234 107),(R (R Z7056 u16 16) u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u109 Z3143 109),(R Z7836 u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,Z5041,Z970,Z970⟩,⟨Z1780,(R Z6650 u64 64),Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R (R (R Z7334 u16 16) u88 88) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3795,Z192,Z192⟩,⟨Z1108,Z5382,Z1108,Z1108⟩,⟨Z1969,(R Z6825 u88 88),Z1969,Z1969⟩,⟨(R u113 Z2712 113),Z7475,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4536,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1316 26),Z5731,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2093,(R Z6944 u70 70),Z2093,Z2093⟩,⟨Z2859,(R (R Z7684 u64 64) u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u109 Z660 109),Z4858,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1576,Z5976,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R Z7127 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3550,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z998 28),(R (R Z5219 u60 60) u124 124),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1847,Z6733,Z1847,Z1847⟩,⟨(R u113 Z2551 113),(R (R (R Z7369 u16 16) u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3861,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u87 Z1186 87),(R (R Z5461 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2022,Z6863,Z2022,Z2022⟩,⟨(R u126 Z2768 126),(R Z7567 u88 88),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4664 u60 60) u124 124),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1397,(R (R Z5765 u60 60) u124 124),Z1397,Z1397⟩,⟨Z2175,(R (R Z6977 u70 70) u88 88),Z2175,Z2175⟩,⟨(R Z2889 u88 88),(R Z7771 u94 94),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z750,Z4884,Z750,Z750⟩,⟨(R u87 Z1606 87),(R (R Z6100 u64 64) u70 70),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),(R (R Z7179 u16 16) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5272,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1877,(R Z6768 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2605 113),Z7412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z330,(R (R Z4039 u60 60) u124 124),Z330,Z330⟩,⟨Z1214,Z5505,Z1214,Z1214⟩,⟨Z2055,(R Z6898 u70 70),Z2055,Z2055⟩,⟨Z2801,(R (R Z7604 u64 64) u94 94),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z547 107),Z4768,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5789,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2213 43),(R Z7010 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R (R Z7790 u64 64) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z816 78),Z4944,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1627,(R Z6356 u88 88),Z1627,Z1627⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7234 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u90 90),Z5016,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1755,(R Z6586 u94 94),Z1755,Z1755⟩,⟨(R u113 Z2506 113),(R Z7300 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3758,Z180,Z180⟩,⟨Z1096,Z5319,Z1096,Z1096⟩,⟨Z1943,Z6800,Z1943,Z1943⟩,⟨Z2677,(R Z7455 u94 94),Z2677,Z2677⟩⟩,⟨⟨Z363,Z4350,Z363,Z363⟩,⟨(R Z1302 u90 90),Z5709,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R (R Z6930 u16 16) u70 70),Z2081,Z2081⟩,⟨(R u87 Z2833 87),(R Z7671 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z615 u92 92),Z4805,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1514 u94 94),(R (R Z5840 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2238 107),Z7068,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3151 109),(R Z7845 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z980 87),(R (R Z5051 u60 60) u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u43 Z1789 43),(R Z6714 u70 70),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3811,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1112,Z5392,Z1112,Z1112⟩,⟨Z1981,Z6833,Z1981,Z1981⟩,⟨(R u113 Z2719 113),(R Z7488 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),(R (R Z4544 u60 60) u124 124),(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R (R Z5740 u60 60) u124 124),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨Z2097,(R Z6960 u70 70),Z2097,Z2097⟩,⟨(R Z2866 u64 64),(R Z7699 u94 94),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R Z4865 u60 60) u124 124),(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1584,(R Z5996 u94 94),Z1584,Z1584⟩,⟨(R u107 Z2277 107),(R (R Z7144 u64 64) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3609,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,Z5253,Z1002,Z1002⟩,⟨Z1856,Z6740,Z1856,Z1856⟩,⟨(R u113 Z2555 113),(R Z7383 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3880,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R u87 Z1190 87),Z5476,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2038,Z6871,Z2038,Z2038⟩,⟨Z2772,(R Z7573 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4698 u60 60) u124 124),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1404,Z5770,Z1404,Z1404⟩,⟨Z2179,(R (R (R Z6981 u64 64) u70 70) u88 88),Z2179,Z2179⟩,⟨Z2893,(R Z7776 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z772,Z4894,Z772,Z772⟩,⟨Z1610,(R (R Z6246 u16 16) u88 88),Z1610,Z1610⟩,⟨(R u109 Z2326 109),(R Z7193 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3299⟩⟩,⟨⟨⟨Z158,Z3658,Z158,Z158⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5282 u60 60) u124 124),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1882,(R Z6773 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R Z7425 u88 88) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4088,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R (R Z5660 u60 60) u124 124),Z1218,Z1218⟩,⟨Z2059,(R (R Z6905 u70 70) u88 88),Z2059,Z2059⟩,⟨(R Z2811 u23 23),(R Z7637 u88 88),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),Z4775,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1466,Z5797,Z1466,Z1466⟩,⟨(R u43 Z2221 43),(R (R Z7021 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3041 107),(R (R Z7795 u64 64) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z821,Z4954,Z821,Z821⟩,⟨Z1661,(R Z6404 u88 88),Z1661,Z1661⟩,⟨(R Z2457 u16 16),Z7240,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3464,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z5022,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1770,(R (R Z6598 u64 64) u94 94),Z1770,Z1770⟩,⟨(R u113 Z2510 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z184,Z3762,Z184,Z184⟩,⟨Z1100,Z5363,Z1100,Z1100⟩,⟨Z1956,(R Z6809 u94 94),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z7460 u64 64) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z372,Z4366,Z372,Z372⟩,⟨(R u28 (R u26 Z1308 26) 28),(R (R Z5714 u60 60) u124 124),(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2085,(R (R Z6934 u70 70) u88 88),Z2085,Z2085⟩,⟨Z2843,(R Z7675 u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u45 Z631 45),Z4809,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1518,(R (R Z5851 u60 60) u124 124),Z1518,Z1518⟩,⟨Z2242,Z7079,Z2242,Z2242⟩,(R u126 Z3195 126)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3521,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5202,Z990,Z990⟩,⟨(R u107 Z1818 107),(R (R Z6719 u70 70) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3818,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1116,(R (R Z5400 u60 60) u124 124),Z1116,Z1116⟩,⟨(R (R Z1994 u70 70) u110 110),(R Z6850 u94 94),(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2750,(R (R Z7511 u64 64) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4577 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1325 26),(R (R Z5747 u60 60) u124 124),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2101,(R Z6967 u70 70),Z2101,Z2101⟩,⟨Z2871,Z7710,Z2871,Z2871⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),Z4871,(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z723 u70 70) 78) u94 94) u110 110)⟩,⟨(R Z1593 u23 23),(R Z6052 u70 70),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2301 45),(R Z7157 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3618,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1006 28),Z5259,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1862,(R Z6747 u64 64),Z1862,Z1862⟩,⟨Z2574,(R Z7389 u16 16),Z2574,Z2574⟩⟩,⟨⟨Z309,Z3885,Z309,Z309⟩,⟨(R u87 Z1194 87),Z5484,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2047,(R Z6880 u64 64),Z2047,Z2047⟩,⟨Z2776,(R Z7579 u94 94),Z2776,Z2776⟩⟩,⟨⟨Z512,Z4720,Z512,Z512⟩,⟨(R Z1410 u92 92),Z5775,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2197,(R (R Z7001 u70 70) u94 94),Z2197,Z2197⟩,⟨(R u113 Z2934 113),(R (R Z7781 u64 64) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z804 78),Z4922,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1614,Z6296,Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R Z7201 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3310⟩⟩,⟨⟨⟨Z162,Z3680,Z162,Z162⟩,⟨(R Z1065 u23 23),Z5291,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1887,(R Z6777 u16 16),Z1887,Z1887⟩,⟨(R Z2650 u60 60),(R Z7429 u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u87 Z342 87),Z4196,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1222 u23 23),(R (R Z5669 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2063,(R Z6913 u70 70),Z2063,Z2063⟩,⟨(R u87 Z2817 87),(R (R Z7653 u88 88) u94 94),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z565,(R (R Z4781 u60 60) u124 124),Z565,Z565⟩,⟨Z1475,Z5807,Z1475,Z1475⟩,⟨(R u43 Z2225 43),(R Z7025 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3047 u124 124),(R Z7807 u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4965,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1675 u88 88) u94 94),Z6422,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2478,(R Z7259 u94 94),Z2478,Z2478⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z960,Z5031,Z960,Z960⟩,⟨Z1774,Z6608,Z1774,Z1774⟩,⟨(R u113 Z2514 113),(R (R Z7323 u16 16) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z188,Z3769,Z188,Z188⟩,⟨Z1104,Z5377,Z1104,Z1104⟩,⟨Z1964,(R Z6821 u88 88),Z1964,Z1964⟩,⟨(R u49 Z2694 49),Z7468,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z384,(R (R Z4502 u60 60) u124 124),Z384,Z384⟩,⟨(R u26 Z1312 26),Z5721,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2089,(R Z6940 u70 70),Z2089,Z2089⟩,⟨Z2850,(R Z7679 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4846 u60 60) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1530 26),(R (R Z5863 u60 60) u124 124),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2247 43),(R Z7111 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3528,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z994 28),Z5210,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u107 Z1830 107),(R Z6725 u70 70),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R (R Z7362 u16 16) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z251,Z3829,Z251,Z251⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R Z5412 u60 60) u124 124),(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨Z2017,(R Z6854 u94 94),Z2017,Z2017⟩,⟨(R Z2760 u62 62),(R Z7537 u94 94),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u26 Z462 26),Z4600,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R u28 Z1362 28),Z5756,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,(R Z7731 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R Z746 u16 16),Z4876,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1602,(R (R Z6068 u70 70) u94 94),Z1602,Z1602⟩,⟨(R u45 Z2312 45),Z7164,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R (R Z5265 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1867,(R Z6764 u16 16),Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z7405,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z323 u23 23),Z4020,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5494,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2051,(R (R Z6889 u70 70) u88 88),Z2051,Z2051⟩,⟨(R u126 Z2780 126),(R Z7599 u94 94),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4728 u60 60) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5782,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R Z2204 u110 110),(R (R Z7005 u70 70) u94 94),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u26 Z2966 26),(R Z7785 u94 94),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨Z810,Z4932,Z810,Z810⟩,⟨(R u87 Z1618 87),(R Z6314 u94 94),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7225,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3319⟩⟩,⟨⟨⟨Z172,Z3688,Z172,Z172⟩,⟨(R u87 Z1071 87),Z5298,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1892 45),(R Z6784 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2660,(R (R Z7433 u64 64) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4242 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1226 u23 23),(R (R Z5684 u60 60) u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2067,(R (R Z6919 u16 16) u70 70),Z2067,Z2067⟩,⟨(R u87 Z2822 87),(R (R Z7657 u88 88) u94 94),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z596,Z4791,Z596,Z596⟩,⟨Z1489,Z5818,Z1489,Z1489⟩,⟨(R u107 Z2229 107),(R Z7032 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7822 u64 64),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4999 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6448 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2482 u110 110),(R Z7271 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3412,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z906,Z5011,Z906,Z906⟩,⟨Z1743,(R Z6530 u64 64),Z1743,Z1743⟩,⟨(R u49 Z2491 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z177,Z3733,Z177,Z177⟩,⟨(R u87 Z1083 87),(R (R Z5307 u60 60) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1931 109),(R Z6792 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2673,(R Z7443 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨Z1296,(R (R Z5702 u60 60) u124 124),Z1296,Z1296⟩,⟨Z2078,(R (R Z6927 u16 16) u70 70),Z2078,Z2078⟩,⟨Z2830,(R Z7667 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z612 u92 92),Z4798,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1509,(R (R Z5829 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u107 Z2235 107),(R (R Z7059 u16 16) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3145 109),Z7837,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z971,Z5043,Z971,Z971⟩,⟨Z1781,Z6658,Z1781,Z1781⟩,⟨(R u113 Z2519 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3799,Z193,Z193⟩,⟨Z1109,Z5385,Z1109,Z1109⟩,⟨Z1970,(R Z6826 u88 88),Z1970,Z1970⟩,⟨(R u113 Z2713 113),Z7476,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z4541 u60 60) u124 124),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z5733,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨Z2094,(R (R Z6945 u64 64) u70 70),Z2094,Z2094⟩,⟨(R Z2861 u64 64),(R (R Z7686 u64 64) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),Z4859,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1578,Z5978,Z1578,Z1578⟩,⟨(R u107 Z2272 107),(R Z7138 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3551,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z999,Z5247,Z999,Z999⟩,⟨Z1849,Z6734,Z1849,Z1849⟩,⟨(R u113 Z2552 113),(R Z7371 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u87 Z1187 87),(R (R Z5470 u60 60) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2026,(R Z6868 u64 64),Z2026,Z2026⟩,⟨(R u126 Z2769 126),(R (R Z7569 u88 88) u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z489,Z4680,Z489,Z489⟩,⟨Z1400,Z5767,Z1400,Z1400⟩,⟨Z2176,(R (R Z6978 u70 70) u88 88),Z2176,Z2176⟩,⟨(R Z2890 u88 88),(R Z7772 u94 94),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z752,Z4885,Z752,Z752⟩,⟨(R u87 Z1607 87),(R Z6108 u16 16),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2323 109),(R Z7186 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨(R (R Z1037 u88 88) u92 92),Z5273,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1878,(R (R Z6770 u16 16) u94 94),Z1878,Z1878⟩,⟨(R u113 Z2613 113),(R Z7414 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z331,(R (R Z4040 u60 60) u124 124),Z331,Z331⟩,⟨Z1215,(R (R Z5507 u60 60) u124 124),Z1215,Z1215⟩,⟨Z2056,(R (R Z6900 u64 64) u70 70),Z2056,Z2056⟩,⟨Z2804,(R Z7611 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u107 Z548 107),Z4769,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5791,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u43 Z2214 43),(R (R Z7015 u64 64) u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3011 43),(R Z7791 u94 94),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z817 78),Z4946,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u28 Z1630 28),(R Z6366 u94 94),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7236 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3460,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),(R (R Z5018 u60 60) u124 124),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1756,(R Z6587 u94 94),Z1756,Z1756⟩,⟨(R u113 Z2507 113),(R Z7301 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z181,Z3759,Z181,Z181⟩,⟨Z1097,(R (R Z5324 u60 60) u124 124),Z1097,Z1097⟩,⟨Z1949,Z6801,Z1949,Z1949⟩,⟨(R Z2678 u124 124),(R Z7456 u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z365,Z4352,Z365,Z365⟩,⟨(R Z1304 u90 90),Z5711,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R (R (R Z6931 u16 16) u64 64) u70 70),Z2082,Z2082⟩,⟨Z2834,(R (R Z7672 u64 64) u88 88),Z2834,Z2834⟩⟩,⟨⟨(R Z616 u92 92),Z4806,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1515 u94 94),Z5843,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2239 107),(R Z7070 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3185 126),(R Z7847 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3506,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z982,(R (R Z5055 u60 60) u124 124),Z982,Z982⟩,⟨(R u43 Z1792 43),(R (R Z6715 u16 16) u70 70),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2524 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3813,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1113,Z5393,Z1113,Z1113⟩,⟨(R Z1990 u110 110),(R Z6838 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R u113 Z2720 113),(R (R Z7503 u88 88) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4568,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5743,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨Z2098,(R (R Z6962 u70 70) u94 94),Z2098,Z2098⟩,⟨Z2867,(R Z7701 u94 94),Z2867,Z2867⟩⟩,⟨⟨(R (R (R u78 Z720 78) u94 94) u110 110),Z4867,(R (R (R u78 Z720 78) u94 94) u110 110),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨Z1585,(R Z6042 u70 70),Z1585,Z1585⟩,⟨(R Z2294 u124 124),Z7146,(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3610,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1003 28),(R (R Z5255 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1857,Z6742,Z1857,Z1857⟩,⟨(R u113 Z2556 113),(R Z7385 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z300,Z3881,Z300,Z300⟩,⟨(R u87 Z1191 87),(R (R Z5478 u60 60) u124 124),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2043,Z6872,Z2043,Z2043⟩,⟨Z2773,(R Z7574 u88 88),Z2773,Z2773⟩⟩,⟨⟨Z500,(R (R Z4700 u60 60) u124 124),Z500,Z500⟩,⟨(R Z1407 u92 92),(R (R Z5771 u60 60) u124 124),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,(R (R Z6983 u70 70) u94 94),Z2180,Z2180⟩,⟨(R u113 Z2921 113),(R Z7777 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z773,(R (R Z4895 u60 60) u124 124),Z773,Z773⟩,⟨Z1611,(R (R Z6260 u16 16) u94 94),Z1611,Z1611⟩,⟨(R u109 Z2327 109),Z7194,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨Z159,Z3671,Z159,Z159⟩,⟨Z1042,Z5285,Z1042,Z1042⟩,⟨Z1884,(R Z6774 u16 16),Z1884,Z1884⟩,⟨Z2626,(R Z7426 u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4110 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1219,Z5662,Z1219,Z1219⟩,⟨Z2060,(R Z6906 u70 70),Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R Z7641 u88 88),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),Z4776,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1467,Z5798,Z1467,Z1467⟩,⟨(R u43 Z2222 43),(R Z7022 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R (R Z7796 u64 64) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z822,Z4960,Z822,Z822⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z6406,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7242,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z957 u23 23),Z5024,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1771,(R (R Z6599 u64 64) u94 94),Z1771,Z1771⟩,⟨(R u113 Z2511 113),(R Z7314 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z185,Z3763,Z185,Z185⟩,⟨Z1101,(R (R Z5370 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1959,Z6812,Z1959,Z1959⟩,⟨(R u49 Z2687 49),Z7464,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z377 u16 16),Z4368,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 (R u26 Z1309 26) 28),Z5716,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2086,(R Z6935 u70 70),Z2086,Z2086⟩,⟨Z2844,(R Z7676 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4810 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u26 Z1520 26),(R (R Z5854 u60 60) u124 124),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2243 43),Z7088,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3522,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z991 28),Z5203,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u107 Z1819 107),(R (R Z6722 u70 70) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R (R Z7344 u16 16) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1128,(R (R Z5405 u60 60) u124 124),Z1128,Z1128⟩,⟨(R (R Z1995 u70 70) u110 110),(R Z6851 u94 94),(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨(R Z2756 u62 62),(R Z7532 u94 94),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4578 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1326 26),Z5749,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6969 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7711 u64 64),Z2872,Z2872⟩⟩,⟨⟨Z724,Z4872,Z724,Z724⟩,⟨(R Z1594 u23 23),(R (R Z6054 u70 70) u88 88),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2309 45),Z7160,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3619,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1007 28),Z5260,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1863,(R Z6748 u16 16),Z1863,Z1863⟩,⟨Z2575,(R Z7392 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5485 u60 60) u124 124),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2048,(R (R Z6885 u16 16) u70 70),Z2048,Z2048⟩,⟨(R u126 Z2777 126),Z7586,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4725 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1411 u92 92),(R (R Z5776 u60 60) u124 124),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2201,(R (R Z7002 u70 70) u94 94),Z2201,Z2201⟩,⟨(R u113 Z2937 113),(R Z7782 u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z805 78),Z4927,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨(R u87 Z1615 87),Z6298,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2334 45),(R Z7215 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨Z164,Z3682,Z164,Z164⟩,⟨Z1067,Z5293,Z1067,Z1067⟩,⟨Z1888,(R (R Z6778 u16 16) u64 64),Z1888,Z1888⟩,⟨Z2651,(R Z7430 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u87 Z343 87),Z4234,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1223 u23 23),Z5671,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2064,(R Z6915 u70 70),Z2064,Z2064⟩,⟨Z2819,(R (R Z7654 u88 88) u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u28 Z579 28),Z4783,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1477,(R (R Z5808 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2226 107),(R (R Z7026 u64 64) u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u45 Z3121 45),(R Z7811 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4992,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u94 94),Z6430,(R (R (R Z1677 u88 88) u92 92) u94 94),(R (R (R Z1677 u88 88) u92 92) u94 94)⟩,⟨Z2479,(R Z7261 u94 94),Z2479,Z2479⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z967 87),(R (R Z5033 u60 60) u124 124),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1775,(R Z6626 u64 64),Z1775,Z1775⟩,⟨(R u113 Z2515 113),(R Z7324 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3773,Z189,Z189⟩,⟨Z1105,Z5378,Z1105,Z1105⟩,⟨Z1965,(R Z6822 u88 88),Z1965,Z1965⟩,⟨(R u49 Z2699 49),Z7469,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z386,(R (R Z4504 u60 60) u124 124),Z386,Z386⟩,⟨(R u26 Z1313 26),(R (R Z5722 u60 60) u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2090,(R Z6941 u70 70),Z2090,Z2090⟩,⟨Z2852,(R (R Z7681 u64 64) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4849,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1572,(R (R Z5867 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u43 Z2249 43),(R Z7112 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z5211,Z995,Z995⟩,⟨Z1833,(R Z6727 u70 70),Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z260,Z3830,Z260,Z260⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R Z5416 u60 60) u124 124),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z2018,(R (R Z6855 u64 64) u94 94),Z2018,Z2018⟩,⟨(R u126 Z2762 126),(R (R Z7538 u64 64) u94 94),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u26 Z473 26),(R (R Z4610 u60 60) u124 124),(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u28 Z1365 28),(R (R Z5758 u60 60) u124 124),(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6974 u70 70) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2880,(R Z7732 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R Z747 u16 16),Z4878,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u87 Z1603 87),(R Z6074 u70 70),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2319 109),(R Z7166 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,Z5267,Z1019,Z1019⟩,⟨Z1874,(R Z6765 u16 16),Z1874,Z1874⟩,⟨(R u113 Z2602 113),Z7406,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z324 u23 23),Z4032,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5496 u60 60) u124 124),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2052,(R (R Z6892 u70 70) u94 94),Z2052,Z2052⟩,⟨Z2783,(R Z7600 u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z531 43),Z4742,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 (R u26 Z1416 26) 28),(R (R Z5783 u60 60) u124 124),(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R Z2206 u110 110),(R (R Z7006 u70 70) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 Z2978 126),(R (R Z7786 u64 64) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z813,(R (R Z4934 u60 60) u124 124),Z813,Z813⟩,⟨Z1621,(R Z6316 u94 94),Z1621,Z1621⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7227 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3320⟩⟩,⟨⟨⟨Z173,Z3707,Z173,Z173⟩,⟨(R u87 Z1072 87),(R (R Z5300 u60 60) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u109 Z1918 109),Z6786,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2661,(R Z7435 u94 94),Z2661,Z2661⟩⟩,⟨⟨Z348,(R (R Z4243 u60 60) u124 124),Z348,Z348⟩,⟨Z1254,(R (R Z5690 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2068,(R (R (R Z6920 u16 16) u70 70) u88 88),Z2068,Z2068⟩,⟨(R u87 Z2823 87),(R (R Z7658 u88 88) u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z602,Z4792,Z602,Z602⟩,⟨Z1490,Z5819,Z1490,Z1490⟩,⟨(R u107 Z2230 107),(R (R Z7033 u64 64) u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7833,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5002,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6458 u88 88) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2483 u110 110),Z7280,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3432,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,Z5013,Z921,Z921⟩,⟨Z1744,(R Z6578 u94 94),Z1744,Z1744⟩,⟨(R u49 Z2495 49),(R Z7296 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z178,Z3735,Z178,Z178⟩,⟨Z1093,Z5309,Z1093,Z1093⟩,⟨(R u109 Z1936 109),(R Z6794 u88 88),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R Z2675 u124 124),(R Z7453 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z359,Z4346,Z359,Z359⟩,⟨Z1299,(R (R Z5706 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2079,(R (R Z6928 u16 16) u70 70),Z2079,Z2079⟩,⟨(R u87 Z2831 87),(R Z7668 u88 88),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z613,Z4801,Z613,Z613⟩,⟨Z1510,(R (R Z5832 u60 60) u124 124),Z1510,Z1510⟩,⟨(R u107 Z2236 107),(R Z7060 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3147 109),(R Z7841 u64 64),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,(R (R Z5044 u60 60) u124 124),Z972,Z972⟩,⟨Z1782,(R Z6672 u64 64),Z1782,Z1782⟩,⟨(R u113 Z2520 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨Z1110,Z5386,Z1110,Z1110⟩,⟨Z1972,(R (R Z6828 u64 64) u88 88),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z7477,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4542 u60 60) u124 124),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5734,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨Z2095,(R (R Z6950 u70 70) u94 94),Z2095,Z2095⟩,⟨(R Z2864 u64 64),(R (R Z7687 u64 64) u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u109 Z664 109),Z4860,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1579,(R Z5984 u88 88),Z1579,Z1579⟩,⟨(R u107 Z2273 107),(R Z7139 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3591,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u28 Z1000 28),Z5248,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1850,(R Z6736 u88 88),Z1850,Z1850⟩,⟨(R u113 Z2553 113),(R (R Z7376 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3868,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u87 Z1188 87),Z5473,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2029,Z6869,Z2029,Z2029⟩,⟨Z2770,(R Z7571 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4682 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1401,Z5768,Z1401,Z1401⟩,⟨Z2177,(R (R Z6979 u70 70) u88 88),Z2177,Z2177⟩,⟨(R Z2891 u88 88),(R Z7774 u94 94),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z755,(R (R Z4886 u60 60) u124 124),Z755,Z755⟩,⟨Z1608,(R Z6134 u94 94),Z1608,Z1608⟩,⟨(R u109 Z2324 109),(R Z7190 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 Z3294 126)⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨(R Z1038 u88 88),(R (R Z5274 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1879,(R Z6771 u16 16),Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7419,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z332 87),Z4062,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1216,Z5653,Z1216,Z1216⟩,⟨Z2057,(R Z6902 u70 70),Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R Z7622 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),Z4773,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5792,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u43 Z2216 43),(R Z7016 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u43 Z3018 43),(R Z7792 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z818 78),(R (R Z4949 u60 60) u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u28 Z1636 28),(R Z6400 u64 64),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨Z2435,(R (R Z7237 u64 64) u88 88),Z2435,Z2435⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z5020,Z932,Z932⟩,⟨Z1768,(R Z6590 u94 94),Z1768,Z1768⟩,⟨(R u113 Z2508 113),(R Z7304 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z182,Z3760,Z182,Z182⟩,⟨Z1098,Z5353,Z1098,Z1098⟩,⟨Z1950,(R Z6805 u64 64),Z1950,Z1950⟩,⟨(R Z2679 u124 124),(R Z7457 u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z366,(R (R Z4358 u60 60) u124 124),Z366,Z366⟩,⟨(R Z1305 u90 90),Z5712,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,(R Z6932 u70 70),Z2083,Z2083⟩,⟨Z2840,(R Z7673 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R Z617 u92 92),Z4807,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1516 u94 94),(R (R Z5844 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2240 107),Z7075,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3186 126),(R Z7850 u64 64),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3517,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z986,Z5197,Z986,Z986⟩,⟨(R u43 Z1801 43),(R Z6716 u70 70),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2525 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3816,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1114,(R (R Z5394 u60 60) u124 124),Z1114,Z1114⟩,⟨(R (R Z1991 u70 70) u110 110),(R Z6848 u94 94),(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨(R u113 Z2726 113),(R Z7506 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z429,Z4572,Z429,Z429⟩,⟨(R u28 (R u26 Z1323 26) 28),(R (R Z5744 u60 60) u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨Z2099,(R Z6964 u70 70),Z2099,Z2099⟩,⟨Z2868,(R Z7703 u94 94),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),Z4868,(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110),(R (R (R u78 (R Z721 u70 70) 78) u94 94) u110 110)⟩,⟨Z1588,(R Z6044 u70 70),Z1588,Z1588⟩,⟨(R u45 Z2299 45),(R Z7151 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1004 28),Z5257,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1858,Z6745,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z302,Z3882,Z302,Z302⟩,⟨(R u87 Z1192 87),Z5481,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2044,(R Z6873 u64 64),Z2044,Z2044⟩,⟨(R u126 Z2774 126),(R Z7576 u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4712 u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R Z1408 u92 92),Z5773,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2195,(R Z6990 u70 70),Z2195,Z2195⟩,⟨(R u113 Z2928 113),(R Z7778 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z774,(R (R Z4898 u60 60) u124 124),Z774,Z774⟩,⟨(R u87 Z1612 87),(R Z6270 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7196,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨Z160,Z3672,Z160,Z160⟩,⟨(R Z1063 u23 23),Z5287,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1885,(R Z6775 u16 16),Z1885,Z1885⟩,⟨Z2628,(R Z7427 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4112 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1220,Z5665,Z1220,Z1220⟩,⟨Z2061,(R (R Z6908 u70 70) u94 94),Z2061,Z2061⟩,⟨(R Z2813 u23 23),(R (R Z7642 u64 64) u88 88),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z4777,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1468,(R (R Z5799 u60 60) u124 124),Z1468,Z1468⟩,⟨(R u43 Z2223 43),(R Z7023 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R Z7802 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z828,Z4961,Z828,Z828⟩,⟨(R (R (R Z1673 u88 88) u92 92) u94 94),(R Z6414 u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94),(R (R (R Z1673 u88 88) u92 92) u94 94)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7247 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z958 u23 23),(R (R Z5026 u60 60) u124 124),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1772,(R (R Z6600 u64 64) u94 94),Z1772,Z1772⟩,⟨(R u113 Z2512 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3764,Z186,Z186⟩,⟨Z1102,Z5372,Z1102,Z1102⟩,⟨Z1961,(R Z6817 u64 64),Z1961,Z1961⟩,⟨(R u49 Z2688 49),Z7466,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z378 u16 16),Z4472,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5718,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2087,(R (R Z6937 u70 70) u94 94),Z2087,Z2087⟩,⟨Z2846,(R (R Z7677 u64 64) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4812,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1521,(R (R Z5857 u60 60) u124 124),Z1521,Z1521⟩,⟨(R u43 Z2244 43),(R (R Z7109 u88 88) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z992,(R (R Z5205 u60 60) u124 124),Z992,Z992⟩,⟨(R u107 Z1827 107),(R Z6723 u70 70),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R Z7345 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3825,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),Z5408,(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨Z1996,(R Z6852 u94 94),Z1996,Z1996⟩,⟨Z2757,(R Z7534 u94 94),Z2757,Z2757⟩⟩,⟨⟨Z455,(R (R Z4579 u60 60) u124 124),Z455,Z455⟩,⟨(R u26 Z1327 26),(R (R Z5751 u60 60) u124 124),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6970 u64 64) u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2874,(R Z7722 u64 64),Z2874,Z2874⟩⟩,⟨⟨Z738,(R (R Z4873 u60 60) u124 124),Z738,Z738⟩,⟨Z1599,(R (R Z6056 u70 70) u88 88),Z1599,Z1599⟩,⟨(R u45 Z2310 45),Z7161,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,Z5262,Z1008,Z1008⟩,⟨Z1864,(R Z6755 u94 94),Z1864,Z1864⟩,⟨(R u49 Z2576 49),(R Z7399 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z318,(R (R Z3962 u60 60) u124 124),Z318,Z318⟩,⟨(R (R u87 Z1196 87) u88 88),Z5489,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2049,(R Z6886 u70 70),Z2049,Z2049⟩,⟨(R u126 Z2778 126),(R Z7587 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4726 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1412,Z5779,Z1412,Z1412⟩,⟨(R Z2202 u110 110),(R (R Z7003 u70 70) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2942,(R Z7783 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u78 Z806 78),Z4928,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u87 Z1616 87),(R Z6302 u88 88),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7216,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3317⟩⟩,⟨⟨⟨Z166,Z3683,Z166,Z166⟩,⟨(R Z1068 u23 23),Z5294,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,⟨(R Z2653 u60 60),(R Z7431 u88 88),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z344,Z4240,Z344,Z344⟩,⟨(R Z1224 u23 23),(R (R Z5677 u60 60) u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2065,(R (R Z6917 u16 16) u70 70),Z2065,Z2065⟩,⟨(R u87 Z2820 87),(R (R Z7655 u88 88) u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z587 u16 16),Z4789,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1479,(R (R Z5811 u60 60) u124 124),Z1479,Z1479⟩,⟨(R u107 Z2227 107),(R Z7027 u70 70),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3124 45),(R Z7816 u64 64),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4994,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1678,Z6434,Z1678,Z1678⟩,⟨Z2480,(R Z7263 u94 94),Z2480,Z2480⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z5035,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1778,Z6630,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z7326 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3793,Z190,Z190⟩,⟨Z1106,(R (R Z5379 u60 60) u124 124),Z1106,Z1106⟩,⟨Z1966,(R Z6823 u88 88),Z1966,Z1966⟩,⟨(R u49 Z2700 49),Z7471,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z388,Z4516,Z388,Z388⟩,⟨(R u26 Z1314 26),Z5724,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2091,(R Z6942 u70 70),Z2091,Z2091⟩,⟨Z2853,(R Z7682 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u109 Z657 109),Z4850,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1573,(R (R Z5870 u60 60) u124 124),Z1573,Z1573⟩,⟨(R u43 Z2251 43),(R Z7113 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3222⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,Z5214,Z996,Z996⟩,⟨Z1837,(R (R Z6730 u64 64) u70 70),Z1837,Z1837⟩,⟨(R u113 Z2549 113),(R (R Z7366 u16 16) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z263,Z3831,Z263,Z263⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),Z5450,(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨Z2020,Z6857,Z2020,Z2020⟩,⟨Z2763,(R Z7551 u64 64),Z2763,Z2763⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4612 u60 60) u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u28 Z1366 28),Z5761,(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6975 u70 70) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,(R Z7769 u94 94),Z2883,Z2883⟩⟩,⟨⟨(R Z748 u16 16),Z4879,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,(R Z6078 u70 70),Z1604,Z1604⟩,⟨(R u109 Z2320 109),(R Z7173 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1025,Z5269,Z1025,Z1025⟩,⟨Z1875,(R Z6766 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2603 113),(R Z7410 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z328,Z4036,Z328,Z328⟩,⟨Z1212,(R (R Z5500 u60 60) u124 124),Z1212,Z1212⟩,⟨Z2053,(R Z6893 u70 70),Z2053,Z2053⟩,⟨Z2787,(R Z7601 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z542 107),Z4746,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1419 28),Z5785,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2210 43),(R (R Z7007 u70 70) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z2989 126),(R Z7787 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u78 Z814 78),Z4936,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1625,(R Z6348 u64 64),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7229 u88 88) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3322⟩⟩,⟨⟨⟨Z174,Z3708,Z174,Z174⟩,⟨Z1076,Z5302,Z1076,Z1076⟩,⟨(R u109 Z1924 109),Z6787,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2664,Z7436,Z2664,Z2664⟩⟩,⟨⟨Z353,(R (R Z4244 u60 60) u124 124),Z353,Z353⟩,⟨(R u26 Z1255 26),(R (R Z5695 u60 60) u124 124),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2069,(R (R (R Z6923 u16 16) u70 70) u94 94),Z2069,Z2069⟩,⟨Z2827,(R (R (R Z7659 u64 64) u88 88) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z604,Z4794,Z604,Z604⟩,⟨Z1503,(R (R Z5820 u60 60) u124 124),Z1503,Z1503⟩,⟨(R u107 Z2232 107),Z7047,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7834,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6460 u88 88) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2484 u110 110),(R Z7282 u64 64),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3399⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32299 ok32299)
