import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s37159 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 8781713131959281877052) (lf 90117)) (node (lf 103915460059301) (lf 1143993478645809168) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302231115) (lf 900818887963639860) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 1098953083654111240) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3342701) (lf 13624270987) (lf 13624270987)) (node (lf 100617462112403) (lf 113262583201820) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750363153) (lf 139650862661728) (lf 53331750363153) (lf 53331750363153)) (node (lf 9372026984762366017710) (lf 1098959680723877908) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403094675) (lf 13087211548) (lf 10403094675) (lf 10403094675)) (node (lf 12685041835) (lf 9297942726354516951070) (lf 12685041835) (lf 12685041835)) (node (lf 8120901717) (lf 122605479002132) (lf 8120901717) (lf 8120901717)) (node (lf 1135041811574325428) (lf 8707745998485074772004) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 319523) (lf 139651064529022) (lf 319523) (lf 319523)) (node (lf 1663171) (lf 6715425585324827770924) (lf 1663171) (lf 1663171)) (node (lf 1990887) (lf 1004406082942500914) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902398014) (lf 9003074050948594499626) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335443) (lf 3195197) (lf 9003056057440805912656) (lf 1335443)) (node (lf 26941189316623) (lf 783720896249823260) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124504285802504260) (lf 9298239976024551850036) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 110016824881924623630434348) (lf 8781587002582412951560) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 25840603766799) (lf 3424633) (lf 25840603766799) (lf 25840603766799)) (node (lf 64325524299797) (lf 1080976068271767580) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360086160) (lf 927853679867445324) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 13577312605488510992464) (lf 1153051256911921172) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925125) (lf 918841536971112478) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 7600878300367170224158) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 936838888017231908) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164312) (lf 855775192826642470) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412526040113556504708) (lf 783705503086903312) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1135012670757371948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 140751649865788) (lf 7852564549) (lf 7852564549)) (node (lf 9408965512754617893054) (lf 1044939574134423600) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 91277957943850287122137102) (lf 900815587817930780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465358) (lf 9371900852629469298742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1153014972625010702) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 113811198713999) (lf 3441023) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702859460773) (lf 8053850140) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470204565) (lf 1080980466855444564) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011731804368) (lf 8560054952304818077732) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1237129) (lf 107214061436974) (lf 1237129) (lf 1237129)) (node (lf 1135012671898681516) (lf 7822320294045380313118) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8389402717) (lf 1098994318696153126) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 1153035864956862502) (lf 2072701) (lf 2072701))) (node (node (lf 7046750217) (lf 864777999537651728) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874311) (lf 7822230230848925761582) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 140753864646772) (lf 16040927463) (lf 16040927463)) (node (lf 3293443) (lf 1071986461069115440) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205138888510980100) (lf 3359067) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719405) (lf 1080962874132037660) (lf 3288719405) (lf 3288719405)) (node (lf 44535523156041) (lf 112163071721548) (lf 44535523156041) (lf 44535523156041)) (node (lf 110621361574202983892762670) (lf 6567779561946705330196) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 26939175854089) (lf 107214061027356) (lf 26939175854089) (lf 26939175854089)) (node (lf 12282290327) (lf 7822194193255813709854) (lf 12282290327) (lf 12282290327)) (node (lf 1777863) (lf 950373879711924232) (lf 1777863) (lf 1777863)) (node (lf 66528306044981) (lf 7674647265562168016932) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080563215) (lf 112163273834572) (lf 2080563215) (lf 2080563215)) (node (lf 17114325175) (lf 954849988864278558) (lf 17114325175) (lf 17114325175)) (node (lf 1827023) (lf 140752455024682) (lf 1827023) (lf 1827023)) (node (lf 141304224719037) (lf 7231970447087142141994) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 129204227498123) (lf 819734303461523472) (lf 129204227498123) (lf 129204227498123)) (node (lf 119311039013061) (lf 954858784957300782) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404873) (lf 7674593206973476683784) (lf 132506789404873) (lf 132506789404873)) (node (lf 3293473) (lf 8560145037491505184828) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 1153055657642852412) (lf 1106053)) (node (lf 15906218155) (lf 810734797835190300) (lf 15906218155) (lf 15906218155)) (node (lf 13893214411) (lf 7822338320538517733428) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023324234301610) (lf 7231970428395444469768) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758734475) (lf 3342703) (lf 13758734475) (lf 13758734475)) (node (lf 16308953267) (lf 12885884956) (lf 16308953267) (lf 16308953267)) (node (lf 132505178595533) (lf 139650862661752) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372022478413690945710) (lf 8707664924895688933396) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7748434236364146507923) (lf 878296495940796446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16845873323) (lf 7379508364282998194206) (lf 16845873323) (lf 16845873323)) (node (lf 14564368585) (lf 140751649538068) (lf 14564368585) (lf 14564368585)) (node (lf 8523800691) (lf 9002947946860493013028) (lf 8523800691) (lf 8523800691))) (node (node (lf 1368227) (lf 116561319755860) (lf 1368227) (lf 1368227)) (node (lf 97926681079912863791333380) (lf 810742498980167724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 140752455090226) (lf 1925315) (lf 1925315)) (node (lf 141304358985967) (lf 1153055656434892842) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1153052360450097232) (lf 1409359877)) (node (lf 61026184060943) (lf 900814488306286620) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306155323589) (lf 927847088569040950) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 1153049057083326472) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170917) (lf 954876376337989660) (lf 12148170917) (lf 12148170917)) (node (lf 1728707) (lf 112158239883340) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 6936723459416915230756) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087049461892) (lf 107212987695134) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 68723570745373) (lf 819742001653530654) (lf 68723570745373) (lf 68723570745373)) (node (lf 1827019) (lf 1062972118612672548) (lf 1827019) (lf 1827019)) (node (lf 8523849851) (lf 140748628820006) (lf 8523849851) (lf 8523849851))) (node (node (lf 127005338427527) (lf 918813493921284112) (lf 127005338427527) (lf 127005338427527)) (node (lf 5302198343) (lf 900814489917128748) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 140752455188542) (lf 16443580645) (lf 16443580645)) (node (lf 141304224686273) (lf 936856480001851440) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 95663954444316) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967751) (lf 1144014369366736950) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298240007368016167084) (lf 140747018207246) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 96217938911367) (lf 79169333723152) (lf 96217938911367) (lf 96217938911367)) (node (lf 1499191) (lf 1135039055815114780) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1144046255204073568) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896691) (lf 1153014974101405732) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757323341960) (lf 98966986031156) (lf 118757323341960) (lf 118757323341960)) (node (lf 69823216672799) (lf 9298059819944828796958) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820701) (lf 122606955397162) (lf 6241820701) (lf 6241820701)) (node (lf 14020088513050675347516) (lf 1153055656166457382) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7046832137) (lf 711647914015047696) (lf 7046832137) (lf 7046832137)) (node (lf 57729259970569) (lf 819750796135940142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1152999579059339272) (lf 16577847527) (lf 16577847527)) (node (lf 3293455) (lf 140753461166128) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (node (lf 7583703087) (lf 105565330522140) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 1080977173152399438) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735783) (lf 9002749779680795328532) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3288473609) (lf 12885188636) (lf 3288473609) (lf 3288473609)) (node (lf 135802505322675) (lf 9297933719155262193694) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023635) (lf 140752454746120) (lf 2023635) (lf 2023635)) (node (lf 112434676557187076642734132) (lf 7010609514903689986084) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 999886538786652302) (lf 116561320345684) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105015642808479) (lf 9371900839435329765406) (lf 105015642808479) (lf 105015642808479)) (node (lf 12986944728738600517712) (lf 116011630624816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527069) (lf 8781496949281563050026) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1417261) (lf 927847086018904080) (lf 1417261) (lf 1417261)) (node (lf 128106595131529) (lf 1135002771931267118) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461640) (lf 765686706665242632) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3309861) (lf 7674728343549600366652) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 1153051259730493502) (lf 1597573)) (node (lf 15906349229) (lf 918821190502694940) (lf 15906349229) (lf 15906349229)) (node (lf 13893197963) (lf 954862083492184116) (lf 13893197963) (lf 13893197963)) (node (lf 62129722662989) (lf 9002857859474782650376) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13758734469) (lf 3457393) (lf 13758734469) (lf 13758734469)) (node (lf 33538661834789) (lf 109957605818396) (lf 33538661834789) (lf 33538661834789)) (node (lf 132505178595473) (lf 8855355999663247949896) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 8707709960891962720276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 46732801187861) (lf 878300893987373086) (lf 46732801187861) (lf 46732801187861)) (node (lf 12013887643) (lf 810734800788160542) (lf 12013887643) (lf 12013887643)) (node (lf 761931) (lf 1004396186398179364) (lf 761931) (lf 761931)) (node (lf 16577880247) (lf 9003074047650059616292) (lf 16577880247) (lf 16577880247))) (node (node (lf 3557138469) (lf 13087211616) (lf 3557138469) (lf 3557138469)) (node (lf 125907840344261) (lf 819749698234925100) (lf 125907840344261) (lf 125907840344261)) (node (lf 1597603) (lf 1004417078730031164) (lf 1597603) (lf 1597603)) (node (lf 141304358887615) (lf 855787287454646320) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 4630814725) (lf 3293509) (lf 1153052362060709992) (lf 4630814725)) (node (lf 34637770743823) (lf 94564442800156) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738501) (lf 105565331062838) (lf 14832738501) (lf 14832738501)) (node (lf 130307900154029) (lf 1153002877996924942) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 134702322573461) (lf 1135020364117164060) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 1080977167783559246) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 9002758795676143108132) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1237127) (lf 1144021518340046878) (lf 1237127) (lf 1237127)) (node (lf 11658900734476825231388) (lf 918839887703670814) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 2056403) (lf 140751649669156) (lf 2056403) (lf 2056403)) (node (lf 16980599027) (lf 8781496947082539794470) (lf 16980599027) (lf 16980599027))) (node (node (lf 1035923583015338118) (lf 1080943082922541072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794375) (lf 918828890037256236) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 1062977070374420584) (lf 15906676933) (lf 15906676933)) (node (lf 1157564759124345024) (lf 1044949469739221040) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 10134610055) (lf 3424597) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 1144009971319816220) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 954873085050912840) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007367613317292) (lf 8707709957593427836942) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6420178585566483398790) (lf 878297594512916496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11437512784544503578646) (lf 1144052852273938460) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 974937) (lf 1135039055815180400) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 882795691481890852) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 107215270101046) (lf 10671579283) (lf 10671579283)) (node (lf 12953575583) (lf 8855355976573503766558) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 950367284923760682) (lf 14832804045) (lf 14832804045)) (node (lf 141304224768245) (lf 882798990016774186) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 10994736874783114616866) (lf 774698307187736592) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 99135754527527676485877768) (lf 954868685796442158) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 738665108900970504) (lf 15503777959) (lf 15503777959)) (node (lf 3375389) (lf 1153024870645727282) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900799099506311300) (lf 3514795) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62125695672337) (lf 954863182198259740) (lf 62125695672337) (lf 62125695672337)) (node (lf 53331750412305) (lf 116561118232660) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735727) (lf 6936741465019331723284) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731956873) (lf 109964249595932) (lf 9731956873) (lf 9731956873)) (node (lf 1499317) (lf 864786796570329118) (lf 1499317) (lf 1499317)) (node (lf 1826967) (lf 1004406080526581774) (lf 1826967) (lf 1826967)) (node (lf 139104664461525) (lf 8707709969688055742500) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 13087801440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 9371810785588483047582) (lf 1144001175227203614) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 942147) (lf 127558314950704) (lf 942147) (lf 942147)) (node (lf 9445872513900345131228) (lf 9002866885365735079978) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33538124898341) (lf 105562780925968) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906121) (lf 9371765743541136310324) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 8707628889501600137224) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 8560226102284798001212) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1153049061109858372) (lf 1597575)) (node (lf 34637904994347) (lf 1080950779503951900) (lf 34637904994347) (lf 34637904994347)) (node (lf 12249052440094493458500) (lf 98964100350004) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68726792429645) (lf 7674728314962298044424) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112161729937546) (lf 3228021) (lf 112161729937546) (lf 112161729937546)) (node (lf 64324987412517) (lf 1144024264971190300) (lf 64324987412517) (lf 64324987412517)) (node (lf 132505178546321) (lf 1080973869248675912) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129722695761) (lf 9002947938064399990804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10182981059645553156100) (lf 105564056305694) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1126004373065187482) (lf 9371756724247253647390) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 1007691) (lf 1004400584444756004) (lf 1007691) (lf 1007691)) (node (lf 1144050111280365750) (lf 765703199339659302) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 810742502000967812) (lf 139651063988320) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 125908377247941) (lf 954868685662224428) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 1071979319478042684) (lf 7047258181) (lf 7047258181)) (node (lf 9445881521099734106334) (lf 1062952873400696880) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13221568645) (lf 3457353) (lf 1153055660998295662) (lf 13221568645)) (node (lf 61027123585063) (lf 1144008871808172060) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 918834385984782390) (lf 1695823) (lf 1695823)) (node (lf 139104396091597) (lf 6936723447322287325198) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 96216999387271) (lf 3506557) (lf 96216999387271) (lf 96216999387271)) (node (lf 12148056213) (lf 116556286296092) (lf 12148056213) (lf 12148056213)) (node (lf 119311307415701) (lf 1080980466318442580) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419314385) (lf 6936741473815424745508) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671546503) (lf 107213927219244) (lf 10671546503) (lf 10671546503)) (node (lf 12685058221) (lf 1080969474289303582) (lf 12685058221) (lf 12685058221)) (node (lf 2056347) (lf 950362886608748582) (lf 2056347) (lf 2056347)) (node (lf 17114816747) (lf 8781505954281794551846) (lf 17114816747) (lf 17114816747))) (node (node (lf 2617548809) (lf 6346391609265000529936) (lf 2617548809) (lf 2617548809)) (node (lf 15503777927) (lf 94566053838892) (lf 15503777927) (lf 15503777927)) (node (lf 15369543845) (lf 1071986468652433516) (lf 15369543845) (lf 15369543845)) (node (lf 3187075) (lf 1062977062656868400) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 918833285130780700) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8781650092566125297806) (lf 1135017070146060360) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856700463) (lf 1153035863346249742) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7600842271574581174406) (lf 107212048171024) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12282388647) (lf 864785697058684958) (lf 12282388647) (lf 12282388647)) (node (lf 974871) (lf 950352988990685192) (lf 974871) (lf 974871)) (node (lf 68727329415221) (lf 1071946878650023972) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1269899) (lf 1135007172595253302) (lf 1269899) (lf 1269899)) (node (lf 106115691307167) (lf 927828391100006430) (lf 106115691307167) (lf 106115691307167)) (node (lf 794719) (lf 1062972119015325738) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 1071950177184907306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 96218878664843) (lf 864790094165737488) (lf 96218878664843) (lf 96218878664843)) (node (lf 110514274869385) (lf 1135012670891589678) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 8707601867903835865096) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522845) (lf 9003074055346641010738) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1269899) (lf 3309923) (lf 1269899) (lf 1269899)) (node (lf 11289650596080848748562) (lf 1135007169977434140) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 62128917192781) (lf 1144030866470584404) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 801722100888240148) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114358941237384) (lf 116561319460892) (lf 114358941237384) (lf 114358941237384)) (node (lf 12819341491) (lf 7822203200455068467230) (lf 12819341491) (lf 12819341491)) (node (lf 9076798002143725928598) (lf 1004392886789505044) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1135041812513980628) (lf 8560145024297365651492) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6509797393) (lf 13087801464) (lf 6509797393) (lf 6509797393)) (node (lf 140750441922748) (lf 1144001175227400222) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990885) (lf 130856849883184) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 8560226092389193351210) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 59926672416805) (lf 954842292282884112) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 105565196648500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 882780298319101960) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 8707908141265799938108) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 9003074060844199149628) (lf 155653)) (node (lf 11611234469) (lf 1143993478646005776) (lf 11611234469) (lf 11611234469)) (node (lf 7181279307) (lf 8855337974269622157364) (lf 7181279307) (lf 7181279307)) (node (lf 16040943787) (lf 140746615554056) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3211631) (lf 13624500363) (lf 13624500363)) (node (lf 12148170899) (lf 116561118134300) (lf 12148170899) (lf 12148170899)) (node (lf 62127843385361) (lf 131954281218160) (lf 62127843385361) (lf 62127843385361)) (node (lf 8855513644349823500462) (lf 140747420860436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013707411) (lf 138551552344092) (lf 12013707411) (lf 12013707411)) (node (lf 12685041819) (lf 9371729702649489375262) (lf 12685041819) (lf 12685041819)) (node (lf 6510288969) (lf 1004406080929234964) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 1153029267752779812) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 109964249792584) (lf 352291) (lf 352291)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 1062972119552196658) (lf 1892547) (lf 1892547)) (node (lf 14093884496544365527102) (lf 1153051258388316202) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597587) (lf 3244349) (lf 1153049061915164752) (lf 1597587)) (node (lf 61026184060967) (lf 810742494416699420) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432139) (lf 1135006070466347060) (lf 14027432139) (lf 14027432139)) (node (lf 110016824868412175078228012) (lf 9002947931467330224136) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 64324987297813) (lf 112158239719452) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823225868432) (lf 8855365009061525962828) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 13577312605488510795824) (lf 1153055654958497812) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408773) (lf 927848736225869854) (lf 14295408773) (lf 14295408773)) (node (lf 33538661785629) (lf 7822239229252087496734) (lf 33538661785629) (lf 33538661785629)) (node (lf 1810635) (lf 1004417077119418404) (lf 1810635) (lf 1810635)) (node (lf 1693419988264484952) (lf 936839987327270950) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1368103) (lf 810727101253779472) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1144019870012129324) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 140752455172156) (lf 7852564517) (lf 7852564517)) (node (lf 141304359002353) (lf 1062953972912341040) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 91277957943849737030778894) (lf 918829986595848220) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929432590) (lf 1080963973644025910) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307497500845) (lf 846754799298150414) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911371) (lf 3473791) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702859460757) (lf 138546787385372) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406084) (lf 9298239993616737894484) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1153054011597586640) (lf 8707628904894762926116) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1220745) (lf 105565197197364) (lf 1220745) (lf 1220745)) (node (lf 1564735) (lf 900806793335734302) (lf 1564735) (lf 1564735)) (node (lf 6510321693) (lf 1099000915765919782) (lf 6510321693) (lf 6510321693)) (node (lf 68727329366109) (lf 9003056034351061729318) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3288637449) (lf 7822131135164449013776) (lf 3288637449) (lf 3288637449)) (node (lf 57729796874309) (lf 810743596881182766) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 140753864745076) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1099008059235991600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9731907719) (lf 3391835) (lf 9731907719) (lf 9731907719)) (node (lf 26941189365777) (lf 98964099989532) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412365) (lf 1080976073640771660) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203907735787) (lf 6936714443421567451156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3288473615) (lf 98966985670684) (lf 3288473615) (lf 3288473615)) (node (lf 16577388711) (lf 774706003769131038) (lf 16577388711) (lf 16577388711)) (node (lf 2023641) (lf 1004417075240370184) (lf 2023641) (lf 2023641)) (node (lf 66528305913909) (lf 8707664933691781955620) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4228112407) (lf 113262583898190) (lf 4228112407) (lf 4228112407)) (node (lf 12819226783) (lf 8855392005370522796062) (lf 12819226783) (lf 12819226783)) (node (lf 2089183) (lf 116011093688368) (lf 2089183) (lf 2089183)) (node (lf 141304224653533) (lf 7674692304856976687146) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745452171) (lf 9371765723749927010320) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035269) (lf 9298113871936450363438) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789388489) (lf 8560036922513145774088) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178789) (lf 8707718990081450033212) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 8560172060188781084734) (lf 1138821)) (node (lf 12684992677) (lf 819741997224149020) (lf 12684992677) (lf 12684992677)) (node (lf 15772262603) (lf 918833286473154612) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 7674692286165279014920) (lf 1941613) (lf 1941613))) (node (node (lf 11611021445) (lf 3375473) (lf 11611021445) (lf 11611021445)) (node (lf 16308920467) (lf 138551351017500) (lf 16308920467) (lf 16308920467)) (node (lf 114912858316945) (lf 1144052856703139964) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 9002812830075578630164) (lf 1974385) (lf 1974385))) (node (node (lf 1220629) (lf 783715955963707422) (lf 1220629) (lf 1220629)) (node (lf 12819259563) (lf 7527082316872943042590) (lf 12819259563) (lf 12819259563)) (node (lf 1777877) (lf 140752454844436) (lf 1777877) (lf 1777877)) (node (lf 8523800679) (lf 1153035864822644772) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400995) (lf 1135023667417153620) (lf 1400995) (lf 1400995)) (node (lf 97926681115941660810297348) (lf 9297969755648862617644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 1004407183125233724) (lf 1925283) (lf 1925283)) (node (lf 141304358985919) (lf 1062947375842476080) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 1153055658985029712) (lf 4630585349)) (node (lf 34637770743847) (lf 918828887084204060) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432133) (lf 954868686333313078) (lf 14027432133) (lf 14027432133)) (node (lf 132507057873069) (lf 1153051256106614792) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 81605370723237347941498886) (lf 3187075) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12148170901) (lf 113256140750876) (lf 12148170901) (lf 12148170901)) (node (lf 1990867) (lf 1135019264605683788) (lf 1990867) (lf 1990867)) (node (lf 141303419363565) (lf 7674593222366639472676) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 3691241495) (lf 1080971123556745246) (lf 3691241495) (lf 3691241495)) (node (lf 1423171020843745308) (lf 9297978755151535980574) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 2056415) (lf 1071979317867429924) (lf 2056415) (lf 2056415)) (node (lf 8523833459) (lf 7010609516003201613862) (lf 8523833459) (lf 8523833459))) (node (node (lf 127005875298439) (lf 927820693310242832) (lf 127005875298439) (lf 127005875298439)) (node (lf 6912811079) (lf 900814491527741484) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 1044951125180874820) (lf 15638241477) (lf 15638241477)) (node (lf 141304291885296) (lf 1044942872669356080) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 9597689991) (lf 3490127) (lf 9597689991) (lf 9597689991)) (node (lf 105015105904783) (lf 1080959575597105180) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 9372080996614564446262) (lf 131405666967695) (lf 131405666967695)) (node (lf 8855504637150434525356) (lf 1153019370671587342) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 113810124955783) (lf 107212047613968) (lf 113810124955783) (lf 113810124955783)) (node (lf 34638307680295) (lf 1144046255204073500) (lf 34638307680295) (lf 34638307680295)) (node (lf 9003002017000365523092) (lf 138546787582048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 801730896981262372) (lf 16846332147) (lf 16846332147))) (node (node (lf 2080612379) (lf 107214464090164) (lf 2080612379) (lf 2080612379)) (node (lf 69823216607263) (lf 9371846796239801221150) (lf 69823216607263) (lf 69823216607263)) (node (lf 8389369933) (lf 950357389318963242) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675216444) (lf 801734195516145706) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1333122667527847944) (lf 9297870661063897497616) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 57729796874249) (lf 900825490267897902) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911047) (lf 7674512142180183867400) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 140753863868464) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110510650499205) (lf 3440993) (lf 110510650499205) (lf 110510650499205)) (node (lf 62125695688721) (lf 900819985864507420) (lf 62125695688721) (lf 62125695688721)) (node (lf 62127843434569) (lf 113262583545934) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507192058063) (lf 1153011674492731412) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5435957257) (lf 12886237212) (lf 5435957257) (lf 5435957257)) (node (lf 135802505322663) (lf 9371720695450234617886) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728663) (lf 1004392886386851854) (lf 1728663) (lf 1728663)) (node (lf 139104664576213) (lf 7231970443788607258660) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552459926) (lf 12885688355) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200551833775) (lf 1080950779504492574) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 116012436029488) (lf 876645) (lf 876645)) (node (lf 139104664527037) (lf 9002857878166480322602) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 26941055131685) (lf 954868683783176208) (lf 26941055131685) (lf 26941055131685)) (node (lf 128107668971721) (lf 1144009971320225838) (lf 128107668971721) (lf 128107668971721)) (node (lf 128108541542600) (lf 6936741458422261956616) (lf 128108541542600) (lf 128108541542600)) (node (lf 3326245) (lf 8560172059089269456956) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3522869) (lf 9003083069142965534782) (lf 1138823)) (node (lf 1062952877763674276) (lf 927828389891653660) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8634004080183119200394) (lf 8855392017465150701620) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930637) (lf 1153024867827154952) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 94567664795780) (lf 3482023) (lf 94567664795780) (lf 94567664795780)) (node (lf 33538661834773) (lf 1080973869248479260) (lf 33538661834773) (lf 33538661834773)) (node (lf 132505178579145) (lf 927851480844189768) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913489) (lf 9002857866071852417044) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836931262867980292) (lf 819744752982736926) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16845791403) (lf 8855247890182446678046) (lf 16845791403) (lf 16845791403)) (node (lf 1007709) (lf 116009482977316) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1153051257985663012) (lf 17114783975) (lf 17114783975))) (node (node (lf 6778429477) (lf 138549404860512) (lf 6778429477) (lf 6778429477)) (node (lf 112713432342661) (lf 900825490133680172) (lf 112713432342661) (lf 112713432342661)) (node (lf 8929278100447367282850) (lf 1044951124644003900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 140204578889967) (lf 882808885621522480) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 1122437) (lf 3342661) (lf 1153055660595642472) (lf 1122437)) (node (lf 61027123585067) (lf 1080958476085461020) (lf 61027123585067) (lf 61027123585067)) (node (lf 15906480325) (lf 1135012671428460598) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 738668407435853838) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 96216999387275) (lf 3416479) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685058213) (lf 1144027563506122780) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400632900) (lf 113257751511118) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347177) (lf 1153012775078117412) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1499287) (lf 105564660326444) (lf 1499287) (lf 1499287)) (node (lf 12953559221) (lf 927847086958428190) (lf 12953559221) (lf 12953559221)) (node (lf 1728667) (lf 140752454975524) (lf 1728667) (lf 1728667)) (node (lf 16980599019) (lf 9002857875967457067046) (lf 16980599019) (lf 16980599019))) (node (node (lf 1035927981061849222) (lf 79172890492944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 927836087681400876) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 1099005866588143720) (lf 15906676901) (lf 15906676901)) (node (lf 141304291786944) (lf 1062963868517138480) (lf 141304291786944) (lf 141304291786944)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 819754091852234780) (lf 131403384938639) (lf 131403384938639)) (node (lf 131405532684431) (lf 109964048465992) (lf 131405532684431) (lf 131405532684431)) (node (lf 1957999) (lf 8781496933888400261134) (lf 1957999) (lf 1957999))) (node (node (lf 7600770206283894702214) (lf 105564056190992) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11437512780695877238806) (lf 6420241643651337650206) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 729111) (lf 1144052852273938552) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 936838887815643172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 100066497658934) (lf 10671579275) (lf 10671579275)) (node (lf 17114341567) (lf 918821193455861790) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 950373881993625642) (lf 16980353237) (lf 16980353237)) (node (lf 141304224768237) (lf 936842186350526506) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 90068884478223274941366282) (lf 864786795630805008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99135754527527676485861384) (lf 105564793995310) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9076870068535266164902) (lf 6936714436824497684488) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391773) (lf 1153025970157371442) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 7583703057) (lf 100062001020956) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434513) (lf 1080980471687282772) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507191861423) (lf 8560054943508725055508) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14026940559) (lf 112163272884252) (lf 14026940559) (lf 14026940559)) (node (lf 1581239) (lf 7379481342685233922078) (lf 1581239) (lf 1581239)) (node (lf 2023623) (lf 1062972117136277518) (lf 2023623) (lf 2023623)) (node (lf 139104664461493) (lf 8781496945983028166692) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 2080612369) (lf 131954281570416) (lf 2080612369) (lf 2080612369)) (node (lf 12953575613) (lf 1080950780041494558) (lf 12953575613) (lf 12953575613)) (node (lf 106994141370981130044981282) (lf 129756532932656) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 9445872513900345131196) (lf 1153025969620500522) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59926403964965) (lf 1135012668878323728) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 900825490670551092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 1153014972222357512) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 8707800054874742849596) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204363) (lf 3506487) (lf 1153051260133146692) (lf 1204363)) (node (lf 26941189349391) (lf 86869471903772) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386436) (lf 1135006070466150452) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792233005) (lf 8707745983091911983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112161729888388) (lf 3252619) (lf 112161729888388) (lf 112161729888388)) (node (lf 64324987412501) (lf 927853678659469340) (lf 64324987412501) (lf 64324987412501)) (node (lf 1080978823360118984) (lf 109959216627784) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695729) (lf 1153035863748902932) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12147925139) (lf 105563720015902) (lf 12147925139) (lf 12147925139)) (node (lf 1126004373065121946) (lf 864791194616905758) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1007643) (lf 950362886474530852) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466164312) (lf 6936741474914936373286) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1026919682631049378) (lf 138551552344184) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289221) (lf 105564659777580) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1098994320172548156) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099733975230) (lf 1071960072789655600) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1220741) (lf 3375437) (lf 1220741) (lf 1220741)) (node (lf 61026049777679) (lf 810743593928343580) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 9298077847537477845046) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091565) (lf 1153012773601722382) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113809185431687) (lf 3359103) (lf 113809185431687) (lf 113809185431687)) (node (lf 16443154597) (lf 1135023662652096540) (lf 16443154597) (lf 16443154597)) (node (lf 134704738771093) (lf 116556286394452) (lf 134704738771093) (lf 134704738771093)) (node (lf 1153054011731837160) (lf 7010528450110397169700) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12282224791) (lf 105564794544174) (lf 12282224791) (lf 12282224791)) (node (lf 16980091061) (lf 105563720450078) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956932425629850) (lf 1004406082137194534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 1153025969352065062) (lf 2089211) (lf 2089211))) (node (node (lf 7046750245) (lf 6420178585559972954128) (lf 7046750245) (lf 7046750245)) (node (lf 8486430125394151096454) (lf 1135001672419639340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041038983332) (lf 1099008065611399276) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227907) (lf 1071984262045827120) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 927840484519739420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8781650092566125265038) (lf 1144024269400817736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 1153049057485979662) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600842271574514024582) (lf 107212987154460) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12282388631) (lf 7379472335485979164702) (lf 12282388631) (lf 12282388631)) (node (lf 103367511432038938879508502) (lf 116007603929096) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 68727597867093) (lf 1098968476816900132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 4093878293) (lf 109964049014856) (lf 4093878293) (lf 4093878293)) (node (lf 140200686117039) (lf 8855364983772758523934) (lf 140200686117039) (lf 140200686117039)) (node (lf 778319) (lf 1071979318270083114) (lf 778319) (lf 778319)) (node (lf 139105067180221) (lf 1098971775351783466) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 129204361732267) (lf 810727104206766096) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035271) (lf 1144019870146347054) (lf 128107132035271) (lf 128107132035271)) (node (lf 8121098345) (lf 1153011673687425032) (lf 8121098345) (lf 8121098345)) (node (lf 3359007) (lf 1153051258925187122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1400971) (lf 3178861) (lf 1400971) (lf 1400971)) (node (lf 11289920813158069854242) (lf 1144014369366392860) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 53331750395921) (lf 131954281152608) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 846758097833033748) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 10939531292) (lf 1204243) (lf 1204243)) (node (lf 12819341483) (lf 783713203023888414) (lf 12819341483) (lf 12819341483)) (node (lf 1777753) (lf 1004393986301149204) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980596) (lf 8707718976887310499876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 158331687895056) (lf 138551351337084) (lf 158331687895056) (lf 158331687895056)) (node (lf 565315) (lf 9372080983420424912926) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 134154579509296) (lf 1876163) (lf 1876163)) (node (lf 9445872510601273245884) (lf 8707800044979138199594) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 59927477755949) (lf 1080943082923098128) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443769480) (lf 105565196845108) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 936823494652854280) (lf 15906726091) (lf 15906726091)) (node (lf 3457325) (lf 8781695117560772362300) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90119) (lf 3244337) (lf 1153051259596275772) (lf 90119)) (node (lf 130303739125925) (lf 774706000279355420) (lf 130303739125925) (lf 130303739125925)) (node (lf 5167996939) (lf 900818889574252596) (lf 5167996939) (lf 5167996939)) (node (lf 16846250155) (lf 7674647250169005228040) (lf 16846250155) (lf 16846250155))) (node (node (lf 11611021451) (lf 3285391) (lf 11611021451) (lf 11611021451)) (node (lf 16308936883) (lf 12885688348) (lf 16308936883) (lf 16308936883)) (node (lf 62128917192721) (lf 1144046259633373296) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372026984762365821102) (lf 6936777493816350752788) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 12013723795) (lf 139651063988252) (lf 12013723795) (lf 12013723795)) (node (lf 16845873331) (lf 6715425577628246376478) (lf 16845873331) (lf 16845873331)) (node (lf 8120967257) (lf 1044951121959649300) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 8560226089090658467876) (lf 8523817079) (lf 8523817079))) (node (node (lf 417827) (lf 113262784675918) (lf 417827) (lf 417827)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1099000916571226162) (lf 1892515) (lf 1892515)) (node (lf 14093884494345342271550) (lf 9003083058147849257002) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 7158066364012550996100) (lf 3277117) (lf 8781713142954398154832) (lf 7158066364012550996100)) (node (lf 34637904994319) (lf 819749693805658140) (lf 34637904994319) (lf 34637904994319)) (node (lf 13758980293) (lf 900825490804768822) (lf 13758980293) (lf 13758980293)) (node (lf 110016824881924623227781164) (lf 1153035862943596552) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 43433863553039) (lf 3473785) (lf 43433863553039) (lf 43433863553039)) (node (lf 11363716799950764670996) (lf 1135019264605519900) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 696403) (lf 954875277631717452) (lf 696403) (lf 696403)) (node (lf 13577312605488242360368) (lf 6272640672762163413028) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14295670933) (lf 954870333990141982) (lf 14295670933) (lf 14295670933)) (node (lf 68723570810925) (lf 819742000042917918) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056413) (lf 1044957720103157796) (lf 2056413) (lf 2056413)) (node (lf 1693419988130267224) (lf 1044926379994775590) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 3691372583) (lf 819734300642738192) (lf 3691372583) (lf 3691372583)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1071979319612260414) (lf 6778560549) (lf 6778560549)) (node (lf 141304359002305) (lf 1098982770468175920) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3408207) (lf 13221798021) (lf 13221798021)) (node (lf 105015105904807) (lf 927837185984806940) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644899552838074382) (lf 100063611977782) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127393965) (lf 1044913185855242254) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113810124955787) (lf 3506559) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322458773) (lf 139646433230876) (lf 134702322458773) (lf 134702322458773)) (node (lf 8117540287063797563540) (lf 131949449314400) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1990771) (lf 8781415881189735350308) (lf 1990771) (lf 1990771))) (node (node (lf 1777813) (lf 107215270084660) (lf 1777813) (lf 1777813)) (node (lf 34638307647519) (lf 8855337962174994251806) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 140752454991910) (lf 6241820749) (lf 6241820749)) (node (lf 68727329366077) (lf 1153049059096592422) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7046832165) (lf 711647912404434960) (lf 7046832165) (lf 7046832165)) (node (lf 44535120437257) (lf 9297969756748374245422) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 6936615357632695353352) (lf 15638257863) (lf 15638257863)) (node (lf 3514795) (lf 140753326932016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 110510650499207) (lf 110510650499207)) (node (lf 62125695688749) (lf 1135006070465789980) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 954876383585796174) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192090831) (lf 7674584206371291693076) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5435957263) (lf 107214463729692) (lf 5435957263) (lf 5435957263)) (node (lf 105015642841255) (lf 8855211861385427648542) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777815) (lf 1044957718224109576) (lf 1777815) (lf 1777815)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4228112399) (lf 113262785462350) (lf 4228112399) (lf 4228112399)) (node (lf 17114325167) (lf 954849990474891294) (lf 17114325167) (lf 17114325167)) (node (lf 1826975) (lf 122608163455024) (lf 1826975) (lf 1826975)) (node (lf 141304224653501) (lf 8560136020396645777450) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15772016811) (lf 900825488254631952) (lf 15772016811) (lf 15772016811)) (node (lf 114912455598217) (lf 1080959575597514798) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110461640) (lf 9002758780282980319240) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227941) (lf 9002866895261339729980) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 9003056047545201262654) (lf 1204357)) (node (lf 130304812884133) (lf 105563719712796) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758980235) (lf 9298077846437966217268) (lf 13758980235) (lf 13758980235)) (node (lf 62129722712141) (lf 8560136001704948105224) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758505093) (lf 3408241) (lf 13758505093) (lf 13758505093)) (node (lf 8929043885775664726162) (lf 139650862661660) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 132505178595529) (lf 7600977402648716738632) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856946281) (lf 1153019371074240532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 46731190509587) (lf 878297595452440606) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819194011) (lf 7600869293167915466782) (lf 12819194011) (lf 12819194011)) (node (lf 1777865) (lf 1004393987374891044) (lf 1777865) (lf 1777865)) (node (lf 8523800631) (lf 8707908128071660404772) (lf 8523800631) (lf 8523800631))) (node (node (lf 1466531) (lf 131954482479200) (lf 1466531) (lf 1466531)) (node (lf 97926681115943859833552900) (lf 864791195556429868) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990851) (lf 1004410481660166204) (lf 1990851) (lf 1990851)) (node (lf 141304358953199) (lf 1098976173398310960) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 8781713156148537688168) (lf 2483200005)) (node (lf 25841409253391) (lf 927836086473162780) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832771277) (lf 105565330866230) (lf 14832771277) (lf 14832771277)) (node (lf 139104127639757) (lf 1153055654153191432) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81605370723245044590043146) (lf 3219847) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16443154611) (lf 1080977167783411740) (lf 16443154611) (lf 16443154611)) (node (lf 1728659) (lf 1144026463994642508) (lf 1728659) (lf 1728659)) (node (lf 141303419363561) (lf 8560036937906308562980) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1237139) (lf 107212987891742) (lf 1237139) (lf 1237139)) (node (lf 1423205656064065580) (lf 9371765731446508404766) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 1826971) (lf 1098994318561935396) (lf 1826971) (lf 1826971)) (node (lf 8523833451) (lf 8560136018197622521894) (lf 8523833451) (lf 8523833451))) (node (node (lf 819750800901554310) (lf 954842291477118992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 4899528711) (lf 7600977387255553949740) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 140751650029648) (lf 15638241445) (lf 15638241445)) (node (lf 1157564759124345024) (lf 1062957271447273520) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971407) (lf 95665565057052) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532717255) (lf 918844288031883336) (lf 131405532717255) (lf 131405532717255)) (node (lf 9298240007368015970476) (lf 7674692289463813898254) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 113811198697607) (lf 711647910458277904) (lf 113811198697607) (lf 113811198697607)) (node (lf 11437260579116744491030) (lf 138546787581980) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 729171) (lf 139646433427552) (lf 729171) (lf 729171)) (node (lf 16443662515) (lf 846766893926055972) (lf 16443662515) (lf 16443662515))) (node (node (lf 1946378259) (lf 107214464286772) (lf 1946378259) (lf 1946378259)) (node (lf 12953575607) (lf 7822338308443889827870) (lf 12953575607) (lf 12953575607)) (node (lf 6241755165) (lf 950362886877184042) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050138345532) (lf 846770192460939306) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1400875) (lf 9371657637358869921808) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 918839888777412654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911015) (lf 6125057697579801018376) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 8707709977384637136946) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13490004101) (lf 3473761) (lf 13490004101) (lf 13490004101)) (node (lf 3288702993) (lf 918834384642424860) (lf 3288702993) (lf 3288702993)) (node (lf 44535523123217) (lf 1135020368680943694) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058031) (lf 1153012774004375572) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 44533509398537) (lf 12885450780) (lf 44533509398537) (lf 44533509398537)) (node (lf 9076653868811560468630) (lf 6641611579735509680158) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827015) (lf 950352989393338382) (lf 1827015) (lf 1827015)) (node (lf 139104664576181) (lf 7674692301558441803812) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581552459918) (lf 12886237280) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200551833759) (lf 86869472444446) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 122609505796144) (lf 942181) (lf 942181)) (node (lf 139104664395965) (lf 1153024870108856362) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 33538393350187) (lf 105562780729360) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311039013001) (lf 819754094670823476) (lf 119311039013001) (lf 119311039013001)) (node (lf 131957033582792) (lf 7231889363602151653384) (lf 131957033582792) (lf 131957033582792)) (node (lf 3457321) (lf 8707746011679214305340) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1153055657777070142) (lf 1204359)) (node (lf 1433647) (lf 954849988058529820) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 9298113875234985246772) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 7674701293364533772296) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112159850840196) (lf 3506545) (lf 112159850840196) (lf 112159850840196)) (node (lf 64325524299827) (lf 109959216431132) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912724066449) (lf 8855365006862502707272) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913457) (lf 1153024868632461332) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10182981046450943836164) (lf 878301993499017246) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 855787295240175770) (lf 810734802398773278) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 761883) (lf 122606552743972) (lf 761883) (lf 761883)) (node (lf 17114783927) (lf 1153052357497307172) (lf 17114783927) (lf 17114783927))) (node (node (lf 88255274414894044026257412) (lf 138551552344160) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377215173) (lf 918839888643194924) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 1062965523153518652) (lf 1876069) (lf 1876069)) (node (lf 140204578889919) (lf 936852081955274800) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 10000343173) (lf 3408201) (lf 1153052362329145452) (lf 10000343173)) (node (lf 61026049810447) (lf 94566053412892) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906611405) (lf 1144019870683217974) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823949) (lf 6936714440123032567822) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 113809185431691) (lf 3441021) (lf 113809185431691) (lf 113809185431691)) (node (lf 12685058197) (lf 116554675683356) (lf 12685058197) (lf 12685058197)) (node (lf 102762089264516544363790356) (lf 1135020364117311566) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057856721) (lf 765702099828031524) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671546515) (lf 107215270019116) (lf 10671546515) (lf 10671546515)) (node (lf 12953559213) (lf 954868684722700318) (lf 12953559213) (lf 12953559213)) (node (lf 2056395) (lf 950352991003951142) (lf 2056395) (lf 2056395)) (node (lf 2072827) (lf 1153024869840420902) (lf 2072827) (lf 2072827))) (node (node (lf 8486322024707295297670) (lf 1134986279256293392) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15503843527) (lf 954857685445673004) (lf 15503843527) (lf 15503843527)) (node (lf 16443547845) (lf 140753059340392) (lf 16443547845) (lf 16443547845)) (node (lf 141304157569216) (lf 1071971067906097200) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 131404458745999) (lf 105565196288028) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 1080973874617516104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 69826572574799) (lf 1153024868229808142) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842263877932630150) (lf 107215269789712) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11437512784544503480342) (lf 6641602572536254922782) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 974919) (lf 1004392885984198664) (lf 974919) (lf 974919)) (node (lf 2007157) (lf 1044925280483147812) (lf 2007157) (lf 2007157))) (node (node (lf 1302683) (lf 107214598307894) (lf 1302683) (lf 1302683)) (node (lf 106115691372719) (lf 9298077834343338311710) (lf 106115691372719) (lf 106115691372719)) (node (lf 16980353229) (lf 1044951123436044330) (lf 16980353229) (lf 16980353229)) (node (lf 141304224768189) (lf 1044928579018031146) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10994736874783047434250) (lf 783705506442493968) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912455614661) (lf 1080969475363045422) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 7674584199774221926408) (lf 1908841) (lf 1908841)) (node (lf 3440925) (lf 9002947954557074407474) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2885804043) (lf 3228003) (lf 2885804043) (lf 2885804043)) (node (lf 11216124826914795126800) (lf 1080963973643681820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395977) (lf 116561118429268) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773485263) (lf 8707628896098669903892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697059465) (lf 113262784528412) (lf 114908697059465) (lf 114908697059465)) (node (lf 1581237) (lf 7527055295275178770462) (lf 1581237) (lf 1581237)) (node (lf 1630359) (lf 1098994317085540366) (lf 1630359) (lf 1630359)) (node (lf 139104664330421) (lf 9002857874867945439268) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6509813789) (lf 131954483134576) (lf 6509813789) (lf 6509813789)) (node (lf 17248559295) (lf 9298239963929923944478) (lf 17248559295) (lf 17248559295)) (node (lf 1892581) (lf 129757338239024) (lf 1892581) (lf 1892581)) (node (lf 9445872513900345000124) (lf 8707746001783609655338) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59927477723179) (lf 1144019868133081104) (lf 59927477723179) (lf 59927477723179)) (node (lf 7969930299079227113608) (lf 927847088434823220) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 846751500763267080) (lf 7449960491) (lf 7449960491)) (node (lf 3260715) (lf 8781587031169715273788) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335435) (lf 3522871) (lf 8707908152260916215888) (lf 1335435)) (node (lf 61026184060971) (lf 1134993975837704220) (lf 61026184060971) (lf 61026184060971)) (node (lf 12249124504285802504266) (lf 1144013269855109172) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 110016824881924623630630956) (lf 8560226073697495678984) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112161729937540) (lf 3375481) (lf 112161729937540) (lf 112161729937540)) (node (lf 33538661720085) (lf 954875276826345500) (lf 33538661720085) (lf 33538661720085)) (node (lf 941365585509941392) (lf 1135017065582428232) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129722499121) (lf 1153049057888632852) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 14295408787) (lf 107215269904414) (lf 14295408787) (lf 14295408787)) (node (lf 1126003272882405530) (lf 7379517371482252951582) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 104576584825608356753915930) (lf 1004406082002976804) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583272) (lf 9002776811174164250662) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1026915284114751620) (lf 711647907975233552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172896167502018) (lf 1080969475228827692) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1099000917242314812) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099197104318) (lf 1098981670956531760) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1351813) (lf 3391821) (lf 1351813) (lf 1351813)) (node (lf 61027123585039) (lf 819750793317302300) (lf 61027123585039) (lf 61027123585039)) (node (lf 100949364644900102929465414) (lf 927841585239539766) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057627309) (lf 765690005200125966) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938927759) (lf 3383707) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443154581) (lf 1144030862041055260) (lf 16443154581) (lf 16443154581)) (node (lf 121510330671253) (lf 1135023662652194900) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587536) (lf 7231889378995314442276) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159239) (lf 107215270035502) (lf 12282159239) (lf 12282159239)) (node (lf 16980091053) (lf 1135012669817847838) (lf 16980091053) (lf 16980091053)) (node (lf 6510321749) (lf 1044957720237375526) (lf 6510321749) (lf 6510321749)) (node (lf 2056435) (lf 8560226090190170095654) (lf 2056435) (lf 2056435))) (node (node (lf 3288653833) (lf 6641539514444890226704) (lf 3288653833) (lf 3288653833)) (node (lf 1646665) (lf 1144008871808598060) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1099008066416705644) (lf 7449944167) (lf 7449944167)) (node (lf 3252619) (lf 1099005860212703280) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 1071961176664260750) (lf 954862082686615580) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8781650092016033906830) (lf 927853686309896268) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438094895) (lf 6272631656766815633428) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1187857) (lf 94568939094044) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 7527046288075924013086) (lf 12819292327) (lf 12819292327)) (node (lf 1777875) (lf 122604673695752) (lf 1777875) (lf 1777875)) (node (lf 68727597867061) (lf 140748494602276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020038606868) (lf 109964250579016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292335) (lf 927828392710619166) (lf 12819292335) (lf 12819292335)) (node (lf 1040479) (lf 1098994318964588586) (lf 1040479) (lf 1040479)) (node (lf 141304224719085) (lf 140748897255466) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11611234443) (lf 9371756716550672252944) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614601) (lf 918829987938271278) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161865) (lf 747672308155727880) (lf 7584161865) (lf 7584161865)) (node (lf 3473695) (lf 1153055656971763762) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1663115) (lf 3244397) (lf 1663115) (lf 1663115)) (node (lf 11289920812058490978322) (lf 109964048269340) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 62127843418129) (lf 12885885024) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203773255855) (lf 1044916484390125588) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 3422724115) (lf 13087014940) (lf 3422724115) (lf 3422724115)) (node (lf 12819341467) (lf 8855220868584682405918) (lf 12819341467) (lf 12819341467)) (node (lf 6510288981) (lf 950352989795991572) (lf 6510288981) (lf 6510288981)) (node (lf 1135041812513849524) (lf 1153025969217847332) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 158336117080080) (lf 138551552901244) (lf 158336117080080) (lf 158336117080080)) (node (lf 1614019) (lf 864786797509853228) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 17181597744) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 1153035865225297962) (lf 2089087) (lf 2089087))) (node (node (lf 59927477723173) (lf 79172891050000) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443753096) (lf 1135012671294242868) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1044909887320358920) (lf 15906726059) (lf 15906726059)) (node (lf 3359023) (lf 9003056046445689634876) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 1153052359107919932) (lf 77978150488493595035746308)) (node (lf 12684992683) (lf 783713199668314140) (lf 12684992683) (lf 12684992683)) (node (lf 7181295691) (lf 9298059832039456702516) (lf 7181295691) (lf 7181295691)) (node (lf 15772246187) (lf 7010609499510527197192) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758505099) (lf 3309935) (lf 13758505099) (lf 13758505099)) (node (lf 12282388627) (lf 131954281152540) (lf 12282388627) (lf 12282388627)) (node (lf 114912858317001) (lf 138551351017592) (lf 114912858317001) (lf 114912858317001)) (node (lf 9372026984762097385646) (lf 7674647256766074994708) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12013756563) (lf 774708756708950046) (lf 12013756563) (lf 12013756563)) (node (lf 12684976283) (lf 864790095105261598) (lf 12684976283) (lf 12684976283)) (node (lf 8120901705) (lf 1044957719029415956) (lf 8120901705) (lf 8120901705)) (node (lf 8121147447) (lf 8707800041680603316260) (lf 8121147447) (lf 8121147447))) (node (node (lf 1351843) (lf 116561319559252) (lf 1351843) (lf 1351843)) (node (lf 42336097181701) (lf 810742497369554988) (lf 42336097181701) (lf 42336097181701)) (node (lf 1990891) (lf 140751649783858) (lf 1990891) (lf 1990891)) (node (lf 141304358985975) (lf 1153052357899960362) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1089541) (lf 3309885) (lf 1153051260938453072) (lf 1089541)) (node (lf 61027123601455) (lf 105564659351580) (lf 61027123601455) (lf 61027123601455)) (node (lf 15906480331) (lf 918839889314283574) (lf 15906480331) (lf 15906480331)) (node (lf 139104396091627) (lf 8707908112678497615880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058227) (lf 1144026463994478620) (lf 12685058227) (lf 12685058227)) (node (lf 1745107) (lf 1080976068271931468) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 747687701318516772) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117110136283269) (lf 89620801650718) (lf 117110136283269) (lf 117110136283269)) (node (lf 68723570810909) (lf 8855256897381701435422) (lf 68723570810909) (lf 68723570810909)) (node (lf 1810587) (lf 1062965521542905892) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 1098969576328527910) (lf 2056315) (lf 2056315))) (node (node (lf 127005875364007) (lf 105562780172304) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 7600959372857044434988) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 140751649882174) (lf 15906709733) (lf 15906709733)) (node (lf 141304358904001) (lf 140750239547440) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1006706695) (lf 3440975) (lf 1006706695) (lf 1006706695)) (node (lf 96218744414351) (lf 954858784151683100) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858300559) (lf 1135007169977778230) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298240007368016167116) (lf 1062927584633159694) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 113811198697611) (lf 3539327) (lf 113811198697611) (lf 113811198697611)) (node (lf 9002857884217955877012) (lf 131949449314332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 1135039055815114848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7852679219) (lf 9002776810074652622884) (lf 7852679219) (lf 7852679219))) (node (node (lf 1777801) (lf 954870335466537012) (lf 1777801) (lf 1777801)) (node (lf 69823216672815) (lf 900806794946347038) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369941) (lf 116009885630506) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 9003083055948826001446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 7046733833) (lf 8855148803294062952464) (lf 7046733833) (lf 7046733833)) (node (lf 48933166948361) (lf 864791195690647598) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 7674485120582419595272) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 1099009158747635760) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13490004103) (lf 3375457) (lf 13490004103) (lf 13490004103)) (node (lf 3288719377) (lf 1144013269854748700) (lf 3288719377) (lf 3288719377)) (node (lf 44535523155985) (lf 113262583349326) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090799) (lf 8707601874500905631764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 44533509398543) (lf 107214597963804) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015642841239) (lf 774706005379743774) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728711) (lf 140751649439752) (lf 1728711) (lf 1728711)) (node (lf 112434676543674628493180980) (lf 1153019372147982372) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 86441664369572064459407374) (lf 116561118781524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 17114325151) (lf 9298113863140357341214) (lf 17114325151) (lf 17114325151)) (node (lf 6510288977) (lf 122608297689136) (lf 6510288977) (lf 6510288977)) (node (lf 141304224522429) (lf 8707709972986590625834) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8633859947400709554314) (lf 918839886764146704) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 95665565466670) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582820) (lf 1153012773199069192) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260709) (lf 1153025970828460092) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3391797) (lf 1153049060707205182) (lf 1335429)) (node (lf 15906218149) (lf 900806791724777500) (lf 15906218149) (lf 15906218149)) (node (lf 15772278987) (lf 927840485727911988) (lf 15772278987) (lf 15772278987)) (node (lf 68726792478797) (lf 8707709954294892953608) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13758734481) (lf 3441009) (lf 13758734481) (lf 13758734481)) (node (lf 1482805) (lf 954873077803057180) (lf 1482805) (lf 1482805)) (node (lf 114912858284177) (lf 918844281589432392) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856946257) (lf 7010609506107596963860) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 46731190509573) (lf 810737553727979550) (lf 46731190509573) (lf 46731190509573)) (node (lf 16845889707) (lf 7822230222052832739358) (lf 16845889707) (lf 16845889707)) (node (lf 761939) (lf 950352990869733412) (lf 761939) (lf 761939)) (node (lf 17114783987) (lf 1153049058962374692) (lf 17114783987) (lf 17114783987))) (node (node (lf 1351717) (lf 10939727968) (lf 1351717) (lf 1351717)) (node (lf 117111747322053) (lf 819749696624312364) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990819) (lf 950373883201585212) (lf 1990819) (lf 1990819)) (node (lf 141304358953151) (lf 140749434142768) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 4630683653) (lf 3260741) (lf 1153051262549065832) (lf 4630683653)) (node (lf 61026049810471) (lf 954857684640038940) (lf 61026049810471) (lf 61026049810471)) (node (lf 15906513101) (lf 1080969475899916342) (lf 15906513101) (lf 15906513101)) (node (lf 139104127639725) (lf 666610813397794830) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370723245044590043142) (lf 3375485) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 134702322573477) (lf 113257751363612) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 954876377143345230) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8707610890496253411364) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302679) (lf 1135014319085289502) (lf 1302679) (lf 1302679)) (node (lf 1423205656064000028) (lf 900825489194156062) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1728715) (lf 1099000915631702052) (lf 1728715) (lf 1728715)) (node (lf 17114833147) (lf 8707709970787567370278) (lf 17114833147) (lf 17114833147))) (node (node (lf 1035927981531652258) (lf 79171279880208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13893181639) (lf 918828888426643500) (lf 13893181639) (lf 13893181639)) (node (lf 16443613413) (lf 1062977069569114216) (lf 16443613413) (lf 16443613413)) (node (lf 141304291885248) (lf 140750642249776) (lf 141304291885248) (lf 141304291885248)))) (node (node (node (lf 13355786375) (lf 3391829) (lf 13355786375) (lf 13355786375)) (node (lf 105015105872015) (lf 1135002771930857500) (lf 105015105872015) (lf 105015105872015)) (node (lf 113813078204559) (lf 927851487286640712) (lf 113813078204559) (lf 113813078204559)) (node (lf 9298226494919463764140) (lf 8560136005003482988558) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 113811198828687) (lf 878288798419763216) (lf 113811198828687) (lf 113811198828687)) (node (lf 11437512784544503578662) (lf 139646433427484) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 729159) (lf 1144052852273938528) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 855774093315014692) (lf 16577880243) (lf 16577880243))) (node (node (lf 1946378251) (lf 1135014320561684532) (lf 1946378251) (lf 1946378251)) (node (lf 12953575599) (lf 918821191845249054) (lf 12953575599) (lf 12953575599)) (node (lf 8389369885) (lf 1004406082405629994) (lf 8389369885) (lf 8389369885)) (node (lf 14020088509751603462204) (lf 855777391849898026) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10994466657705893576714) (lf 864785696119160848) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 99135754527523827993837576) (lf 927847088032170030) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 6272631650169745866760) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 9002857882564526833714) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13490069641) (lf 3490145) (lf 13490069641) (lf 13490069641)) (node (lf 7583703085) (lf 927841584031383580) (lf 7583703085) (lf 7583703085)) (node (lf 62128917192783) (lf 1144027567935701070) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735759) (lf 765693303735009300) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5436219409) (lf 13087801372) (lf 5436219409) (lf 5436219409)) (node (lf 12953510069) (lf 6715398556030482104350) (lf 12953510069) (lf 12953510069)) (node (lf 2023647) (lf 1004396184921784334) (lf 2023647) (lf 2023647)) (node (lf 134706483601589) (lf 8560136017098110894116) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 999903581552427150) (lf 12885688387) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551768223) (lf 1134993975838244894) (lf 140200551768223) (lf 140200551768223)) (node (lf 942187) (lf 127557509644336) (lf 942187) (lf 942187)) (node (lf 139104127525053) (lf 8707718980185845383210) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 59926672416811) (lf 1080969473349779472) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035209) (lf 819754096281436212) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957033566408) (lf 7674611221371986198536) (lf 131957033566408) (lf 131957033566408)) (node (lf 3162411) (lf 1153029269363392572) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 8707800059272789360708) (lf 1335431)) (node (lf 26941189349415) (lf 86867861291036) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162629) (lf 1080962874132398132) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 1153025967338799112) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918828891648376964) (lf 3178869) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 29140480991253) (lf 1135017065582231580) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 954873078608461896) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856716849) (lf 1153025968144105492) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10182981059645083369476) (lf 105563719753758) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1126004373065187498) (lf 9297969747952281223198) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1007699) (lf 950357388916310052) (lf 1007699) (lf 1007699)) (node (lf 16577781943) (lf 1153055656032239652) (lf 16577781943) (lf 16577781943))) (node (node (lf 125906229502117) (lf 139648916504672) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 927847087897952300) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 1062972120223285308) (lf 7315726437) (lf 7315726437)) (node (lf 140204310388927) (lf 1044938474622779440) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3424585) (lf 1153055660864077932) (lf 11074084997)) (node (lf 34637770711055) (lf 1135001672419213340) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 900819987475267638) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057823917) (lf 1153011674090078222) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 87420906365063) (lf 3473789) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443220149) (lf 1080980466318344220) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400632852) (lf 1144027563506270286) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347153) (lf 6567806592340562624548) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12282159251) (lf 94568939520044) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 105563720253470) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 122606686961702) (lf 1663131) (lf 1663131)) (node (lf 17114816755) (lf 7674701309857208188966) (lf 17114816755) (lf 17114816755))) (node (node (lf 3288653861) (lf 1143993478645252112) (lf 3288653861) (lf 3288653861)) (node (lf 13893165191) (lf 1080958476085887020) (lf 13893165191) (lf 13893165191)) (node (lf 16443547813) (lf 140753059438696) (lf 16443547813) (lf 16443547813)) (node (lf 3162371) (lf 140751447654448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 900818886352863260) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8191291231262545068174) (lf 109964048662600) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574767) (lf 1153025967741452302) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7600842271574581174410) (lf 79171280199696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12819292339) (lf 6715389548831227346974) (lf 12819292339) (lf 12819292339)) (node (lf 581655) (lf 1004393985495842824) (lf 581655) (lf 581655)) (node (lf 66528306159701) (lf 1062939679261065252) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1269907) (lf 100066497855542) (lf 1269907) (lf 1269907)) (node (lf 140200686117047) (lf 9371864810638310735902) (lf 140200686117047) (lf 140200686117047)) (node (lf 138553297895628) (lf 1062965521945559082) (lf 138553297895628) (lf 138553297895628)) (node (lf 139105067245805) (lf 1062942977795948586) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 11745468587) (lf 9371729694952907980816) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 105564794191918) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129454227529) (lf 8560027915313891016712) (lf 62129454227529) (lf 62129454227529)) (node (lf 3473693) (lf 1153035865762168882) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1171595) (lf 3260771) (lf 1171595) (lf 1171595)) (node (lf 1466419) (lf 100063611633692) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1135023667215827028) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203773485231) (lf 1153014973027663892) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 14026940553) (lf 116559171977244) (lf 14026940553) (lf 14026940553)) (node (lf 12886393012) (lf 7600842271570151194654) (lf 12886393012) (lf 12886393012)) (node (lf 2023575) (lf 950349691261059092) (lf 2023575) (lf 2023575)) (node (lf 134705544077493) (lf 1153024869706203172) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 6509813777) (lf 12886237304) (lf 6509813777) (lf 6509813777)) (node (lf 17248559293) (lf 1134993975838441502) (lf 17248559293) (lf 17248559293)) (node (lf 1925349) (lf 130856044576816) (lf 1925349) (lf 1925349)) (node (lf 9445872513899808129212) (lf 1153029268155433002) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33538393350181) (lf 9298077826646756917264) (lf 33538393350181) (lf 33538393350181)) (node (lf 8560226109437932765320) (lf 954868686199095348) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 855758700152225800) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1153035866433257532) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597579) (lf 3178813) (lf 8781695128555888640080) (lf 1597579)) (node (lf 34637904994343) (lf 1144001175226662940) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124504285601153092) (lf 1080962874669400116) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016382146554406048989228) (lf 8707800026287440527368) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 64325524299813) (lf 112156629106716) (lf 64325524299813) (lf 64325524299813)) (node (lf 1080978823360118928) (lf 1144024264971386952) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129454063665) (lf 9003074038853966594068) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283283) (lf 900827138461597726) (lf 117110136283283) (lf 117110136283283)) (node (lf 1126004372394033306) (lf 7527091324072197799966) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1827037) (lf 1004407181514620964) (lf 1827037) (lf 1827037)) (node (lf 1693419988264583256) (lf 846767993437683750) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1026919682161262724) (lf 774698303697944592) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7822338331541218279556) (lf 105564659974188) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 140750105501756) (lf 7315693605) (lf 7315693605)) (node (lf 9445881518900173848766) (lf 140750105313328) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1613957) (lf 3457357) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169870) (lf 105564793585692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100948774286038799349235726) (lf 954863183003811894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127590605) (lf 6936741461720796839950) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 113810124972175) (lf 3408255) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 131948912312348) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007206549) (lf 1144030862041153620) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837136) (lf 7674611236765148987428) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1237141) (lf 95668451147822) (lf 1237141) (lf 1237141)) (node (lf 139101174472877) (lf 1144019869072605214) (lf 139101174472877) (lf 139101174472877)) (node (lf 6510321741) (lf 1062965521677123622) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 9002947947960004640806) (lf 2056427) (lf 2056427))) (node (node (lf 7046832167) (lf 6715326490739862650896) (lf 7046832167) (lf 7046832167)) (node (lf 44535120453701) (lf 1144008871808794668) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449927719) (lf 140753327874156) (lf 7449927719) (lf 7449927719)) (node (lf 3285391) (lf 140753058463792) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4899086345) (lf 3490135) (lf 4899086345) (lf 4899086345)) (node (lf 1071961176664227982) (lf 98962489376796) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712209) (lf 954875284074168396) (lf 1712209) (lf 1712209)) (node (lf 110620845065368920025317422) (lf 738671705970737172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140973577) (lf 95668450738204) (lf 1140973577) (lf 1140973577)) (node (lf 16577454263) (lf 7600833264370896437278) (lf 16577454263) (lf 16577454263)) (node (lf 1827033) (lf 950362884595482632) (lf 1827033) (lf 1827033)) (node (lf 66528306045013) (lf 6936777502612443775012) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1302559) (lf 112163072270412) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 9298086841542593069086) (lf 12819292319) (lf 12819292319)) (node (lf 778271) (lf 140751649718314) (lf 778271) (lf 778271)) (node (lf 141304224719069) (lf 8707664936990316838954) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15772000427) (lf 864791193677381648) (lf 15772000427) (lf 15772000427)) (node (lf 128106595147913) (lf 927837187193028654) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 6936723444023752441864) (lf 8121032777) (lf 8121032777)) (node (lf 3490079) (lf 7674701321951836094524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476787339) (lf 3260781) (lf 11476787339) (lf 11476787339)) (node (lf 12282405043) (lf 112163071557660) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 138551351017568) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762366017742) (lf 1062930883168043028) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10134659219) (lf 131954482479132) (lf 10134659219) (lf 10134659219)) (node (lf 16845889725) (lf 783713204634501150) (lf 16845889725) (lf 16845889725)) (node (lf 5973385289) (lf 116008409235476) (lf 5973385289) (lf 5973385289)) (node (lf 1103514964915290292) (lf 7674728330355460833316) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 303139) (lf 139650862964862) (lf 303139) (lf 303139)) (node (lf 1630403) (lf 783720899605282860) (lf 1630403) (lf 1630403)) (node (lf 1925351) (lf 17181696048) (lf 1925351) (lf 1925351)) (node (lf 14093884496544902529118) (lf 8707908131370195288106) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11068532865974057410596) (lf 1134986279256850448) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1663051) (lf 1144019870549000244) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 1062924286098276360) (lf 16846282987) (lf 16846282987)) (node (lf 3457327) (lf 1153049060572987452) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p37159 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94412785c71c42371c87387f9105222040c98e1f218e1ee471185a90bce1afc1ba90ed85ee0a3c15e90891b951ee68628e05041a37540bf82990e8a42247128e0b1b960dd415a82f683274314702820d1baa05fc0c98e2305321d6e363856d832a000c13e43a584221d6a0c9c2dd041a37540bf83a5032a0a3c83a837305ed027640590c51c0a08346ea817f0ada064c04e87b91b9502761068dd50b46388c2cf8e1f0b4a3864021809c8c0307ac6fd409d8866180204cc099001602723dec7bd0fc90ba62e186cf05d21e3c38c50eb8b6a1bea874ce211b8e439e2fa823500ea074a412c8851049439602c81b08eb700ec04d875b0681438e29d903f084a026a870c18d055a1b34146483190ca20c286fc5a7215143762d3864b21b715fc2f350d98136435e21384350a7543560dd8de0a1a7170c2c950d1876600921c5c37b09620e2a862cdfb041a37540db8de105b206340e28e1d0b8e06cc0298dc700ae016400c8015035e08540bf8ce119c64344146828f05560a9c1568dcb1c16388c01685a3039e07dc6f7819503ca1f8c3f285931156226c2d387ef1046431470f41cf82fe07ac03a81cf0fe6226c3f28194a1a315e436784f90a1a17aa867c5a72175430e03a90c2a19b01d4865c20d21863752864c10302510e962d7820d1baa009c018802d1c32372c1be84c10749431e70f8e21208217c430e50c5841a37540bf90a71bde0c0470587450659430e0bf81eb039d430634585e6a17f142427c50bd8b4e179a855c6a90bd1428602c81b2a0fb010c3005075851e06241068dd51c1641f4148829f1c0a388c16c86cd2079413e0ac8157004938567058c2386ee3892603c7451c45226645e889c912f161c34047b78f6e001a404c15706311ef644d88228f7303f413e477b913621f23adc76f0eb640fa374c0e31b8d1b9e1be83a588660e922b8c37b0b4212c41c6420d830e08340f48571007a06722b8c20d1bf616cc70f81fb0566382a106c03d2142388c1598e0b1012387c3a2859b0ef6372c1068dfb030e1b9c2b785710d8e381415490b9033e38642d684b1005e387434d861d10fa1ef441688990716177c37446e7a142388c1598e0b1012387c3a2859b0ef6372c1068dfb030e1ee470282a9217206640cf8e190b5a12c470e86e70d3622643de820310fa413c6f747b98ef6372c106818501fa1ee48508e230566382c4048e1f0e8a166c3bd8dcb041a21ec44b86e7095e12c470c837d0b720e9420a90aa90131dec6e590a11c4608340c385b3033a067c10282a91bde41d470281830d8e03f413e8e151016226c3f947b98f72202413e477b8566382c8508e23041a061c15c90b9033e16b42d98e1d07ee387c3a2877b0d8642f460385df184542f615c820d0f522fec2ef8bf28ef7387c6fd869b0572083460185df183d1dce3b985250ef542ee2e385e6a16f0df41d250b380b213e2855d0a11c460acc7058e1f0e8a166c6fd90ab0c490ace1598187007a082c0cc50b180a606c2856c5b7030e0aec0cd50a18b6e061c01e82bb033d41d66f78dfb20ea086c85080531b8d42866f78dfb030e085483a821d03621734710420da14208323e1c7c3110142860c190a11bdd0b960c382e4a143080c85b420d851e061c10682e583d242ca106c28f030e0b942d9819b033e08340208e0b1b960a841498e2321423812172c28f030e42b48588e23216e080c6f78e1f0b360a3c6fd81870af216b470e869b0416382c14a82a10e8a38146e5904f207a21ec17287b90fde385285cc187008a16e40cf50b7851e42d60c390b3807a0662858c28f215f061c2db90ad807a067a855c68b0d36410470e90a98b82179a853c5f303a14296323909f8bf217ec29d4e1583d2427a172cdef1bf641d410c82e51c29428e0c3803d0341428636686fb0eba389284fc1d10be6083c70f509d8ec21bea3dfc7bf1019426e1be80450b720e8284cc7910f65425e1be80450b720e8a84ac8ab0fdd424e28683faa123226c416508f830e01142dc819ca11b00f4049508b91361f92844c59f005a065243ac7bd10ea15ca843c07f210b180c0f350838c3e19463f788ab10f5193632685770ca11f6e45e87daa10316ac2f240d98b621dc206bc0d70026036283fc6cd055e1bfa83ecdd51c160a746e5507ba06640dc3469038a0f31b342d486f8968b17342fb86888bdf17bc5a385db168941de4528839912620e283acde11bf6085c6f745ef8bba177c5b945ed8bde15d42f64dd7837e06dc6eb50738ac2415a838c18102fe060c752506f87ce0f5c27c506d8c061a0a302c60503cd41ae2b183711a3d41a618e90678e7e1cf42c9504da09a05c41fec15300490fde1fe84e107ed18061be84c10b6a0e922ffc6010bfe14ea832c86920c722cc4275061916621a282fcc430c26311a425c40108311e1e2b184f90f0e14ea3cac56309f21e5429d47c58f8a212a82ec561075e10242438456a0b7075c12e50598e6a075c19e831aa0af0ebc22d50558e761e72829c7350ef1414620484368d0f158c38a873b0f42093418d46858d0e15fc34243178c0e14ea18ac3170a720c52827c5f30c3916f62de85f50cbd413609a815102e1412e12981b4a09316a42f250478c5a18fc2c950458c5e19042c9504382aa05aa820ce211c3e1a446fd503f80f201f429d503d82060a3281dc03b0129) (ReplayFast.packedGroup 6 0x140408886e30a9212da712c4a71c4915be253856ea2af1e8c338879ca2a71fbc8a94891912622428aac5550c721dc28a9c33b05ed44fe2ac856502f205a44e7809f017e44fc5cb51518aaa1dc2121c243229f452c56c514d872a130a343c7150d0e41d28a5c3670ac618026fbcdf71e4206e476751498aca1802821c5652085440e25385532205090e1218b9ea28f099c79051458aaa1dda121c2431745450e0d282d4a2831234839513f8cba1e1489ec24111861ffe44987fe84872e6c56c8735025e090a40cc6390aaa1de2121c1550aca1c142ae81790fde410c0b489cf171a0d0c1b1809f017e2df45cb81a50cba1e1446088c31146224c40c87ff059e090c13b81cd063944ee2539102a25b1c7c843d12d11611a1e39d836102aa44dc18d8687210d44e6893871e824f049c08f8024a26f159409d815502e144d62a98778a267102429d51318ce21ed2897c6eb0b2544b6459889ea2271c542b187a5222544ae2928527063144a625286db096d1fbe2b287ee83a30d840e85127a0c6227a892c06900c60092891c6e30e3d1f9638287e4a2431ca4428511f8066025a40ac8bd1029447633b91169133226440a511b99c2227288cc3a910b322f442c84daa22f1c3c3898592898f142c2635115918621264498848a2271cbc3cd51118dea154c3ba510f86a6443619b8378a2171404884c54f094a1b6c3a5815b096d441e09790f4a20b15941b39042a207049426351018a0e43fe2ec87229043419c41050fd8a0611fc2b450fb895614ea410c35d06320c6c1448820a1f340fc01250f78922116a866c3372199066e2d6819aa1eb15941a89042a1e7030482e50f18a721dd2877c29f1dcd43b616890e991462062872c8b311621d32866c7350ee9432e45e881505a1430e3378454a1571ce439b8592a14312ac39b86d2a10b08d47cd50758ac61cec1b387a0a0c3129c2a884c6a083129c2634e25871e130a711c4a7098521be438886e9c430ecc27c4e1f8b82169c8554e198cee19ec2c94e1584fe0c52702c27f063137be33186690b25372e0a980b102d12076415881c8fbf1f7c4274dc78bfa079a671c86719c322f445d4c238e6a301e2aa86390eed21462ae870d06921e02410c1e50b25207e45988b0901b22d43fa84b6901721443a588a31169200e42788b310691fd645188508fdf0d7c09d90428fcb157439486c50f021f8e45887df916622fa3e9c5c10f311ee683088b08eb721c43ef46e991661f4a363c86f10e2229a362c7290e95180609790428adf15441c784c48adb01ec124908484f717442e784f884f3180c34041d18e76073e38a879a832706242e890a0813b062417b82e309f2174487240039bf608346ea800303f2387c0e28e1d03d2338c67081eb1bde07dc70585fd060e0c2486b85a70c02192a013c03b0135000e6fd820d1baa1ee43ad820d1baa05fc0e780030b2a16ac0ca80311c31000e6fd81930eb6073c04e8e0b04f2378410a90c51c0a08346ea817f0dd2372c013856d00061d04196881f11561fbc0e8827a80074314702820d1baa05fc2b7827d000606542d285a31c32388c15e880a8adf431470286c50d8e388c15e86fa8adb05fc2b5856f0ad9009e6fd81930eb6073c13982791bc2037410a820d1baa05fc406888510fe1fd43f1856b032a009c00090cb1bde01ec0498249041238842f88e1e8fc7064c06e8215041a37540bf81d11bde00ec03d8093012a082420a8e1f0b3e187a374c75b039e09e46f085c7041a37540bf90891c3e179c300c6b31c49073e712809d1c161d6c6fd87e51136208c19681cf0fc622ac3f782791bc2171c0c98215041a37542f386b31c3e180413dcdef048e1ba20e7c5a70b52301c70f409da18a381404e8e230d8e08346ea85a30eb609e46f085c70312064c6fd88030b8e4314702820d1baa05fc6708ce305920b84171827b1102203470c88850062073a04ec2791bc20adc04e48038366014c37447f180f6024a3adc2791bc24314702820d1baa0a4470582991c460a3c6fd87b9013b02746718e250b8e1d841bb875a8f73071470e432b807640fc04942799bf608340db8dd4839f1f9c0ca41939bf608541068dd502fe064c6e381b71bc2094c1238e211bde17d40e887f1115a200c13a81c50d1609e20c9cdfb041a37543dc81cf1bf602748628e05041a37546718e250656226c0c9828f053241d47118761038a0bdc70e81a70eb5202e2da84c10e011d6e2d482f70bce1bec17186ad0d961e843d7432b9bf608541068dd50fe6201486182751bde0714345824904f338748679040832737ec8628e05041a37540bf87e51016071470e85c706564314702820d1baa16a42f386b31c3e167c0c982c904f10cae71185a30eb5073e6fd82151c2a308c70581cf1002200c45588ad0fde208419590cd1bde027c07c815b1b9600ec03d81d70125073e70a8dfb042a08346ea8275036e07143458de11c3a171c2f385950b4e16ac8208e19049200c40e78dee9c2b4314702820d1baa0a4470a50c78b52179a440c5ab20de17aa13cc17f04f2000c0ca460182fe07cc853409d841a37544408def0c020272440c20d1baa09146fd87b9836e378204ec20d1baa05fc04e889b0fe637ec0db8de104a2093c8744193841a37540bf90ec813b027440587e5041a37540bf8dfb036e07146f08e1d05ba)) (q (ReplayFast.packedGroup 6 0x46f639491bb8e0a1dfa3ddc4a507f60fdc1d383830f76418c259517b8b5241242c086f8826f04dc8bd51b98e0a1e02228c5ff08a2104a8dbc3af08ad46d61d4843ea36700e41cf51b18b5e1922444c40b0a7504f609e8888a35f182c35e51ad807e026a832d0650965210e32a8843087943de29e86e321ed46ae04f8440a353110c88a8782a34f12d483191a590d21562401c545070a200c25a51a3887a1a848d0c7c51129467e09a8024a33b1c148c6c7290f01460e0aa8168a2f70a0408451578b6a0e828a7d1270965453620484548e030af437ec7010af21bf2887c53d0db643de2ac9065096d430e09a8108a14f17fc34150898e5e1e72430c7c110c141ae2d583a08f9701ec04d47b78f6e1f2a826c0450b720682825c5d90e49375e3978798971b2e343cc4a27880210f245ece231167010c1d048ad8812115a455c657068e1e12451c3af07e5049e0938a26914300d401c84c4913704f4449c04f09f1222609b80248987129c26148858aca4132121c50d048521e6386915690ef15948354873891a430a438c56121ed21963d2910e905706f46eb45698306429a0bfc17f211109f60c4904a830b061413e41d38306074a0eac18303a90e261bd8388871b0dec1c6419582fe065221fc55b087d12de25284b68967129425945598ab215a23c0c55d0f01059e2af81668f0715743c1477f8aba1dfa222c55b0889110e2ad8442887b156c21e44418ab61102409c82b1025216e438885a800f226c00347cd91361f323e3c89b0f8d217e456885e907f224c41f47fb91261fea3f6c8930fd9136e45184da90c7228c45048119146204242ec8b310b920f6459883c901f22cc407451d917a14723fec8bd0ff920a64148888906720a441947e190ca1f823e4c8650f911f3e44287ce8f6f22ac3db457390ee15ca430c8790ae5217e43985728a3b218428e485d90c6147226dc85d09b5216e42f84da8f77216c26d40078f76001a87ec55921f942762d4909c85b70ab4366810505b60a32712c5090aa2389289fc12f02d51e162ae87849727154c5c947d38ac61f4a889c50d2319415e24690568ae300bc2b850e78306439a858c189216115b60c5856ca0ff16dc83f46058316181282ac56320a906860c381a0833f061c0cf439d86fa0e721d1c37d07451b4e25586d2821312b4084419d830e06720ccc187033106ce0c481b2836b06240da41b1831206c20d7c189035d06b60c481ac8997129c26544c5894e1312264c4a70991104e1c08412873f0df41cf4dd580f240ea1d0c37d0741115e2b0845687770dfc1dd41e78316079a22cc56108b111562b0845488b7158422d445d8ac211723d0c5630f411e662b187988f3b158c3ce420d841a3752146c18d051940f60c6903c82df15940b741698aca05a20b5c56502d51e6e2b1879a8f3f158c3cf510986be44da1abc3572225428638790a09b9704b40a441718aca05c25d1c3b109f12e861d7848f07f52e7e45c8024973b02f45cdc15506c605b62b2816c9733446c38f4b978b521be45cac5810bcd18062a087290e0a18025c9c4a70de245323e9c7130fa52e3637886eb1bdd2df6313911695b3170c2f549cf8ac20ebc27c48b98aca372a416c4b11af52036372880c8ef7187c3bd882c901b12942a783271019215642a88b88bd316b42f4480d8e960444406480390060f3249ad1270e4124ce05880b7004922c61fb83f50b5217142f34127824e2e6a121c49900de052427a83fa824f090c09346018a0a22c227dc7070e3d090e0ba914e824f2e7c5d1870504862e84394812709f6142c2868b9917261b6c2ef86010e35049e0938b9a91771c14394854f064e1b74458d12d0e95213e38287290a021b6c38f8601913e22cc42788b12211049e5cf8ba3024e2e74382817515b215940aa812f0c021fbc1a18363171a2df40d28269227d049e12187af17462e7c282870504862e84394855d126624d40bc8175139e2b642b28155025e460c3f7860102d245ec5be8b8d068602fc05880b7172a06943c08b97035a125c45d8f41117a0bdc234884d115e2e4c884918d024e2e628bbc46922ed466e23f86a4a3333e5c766819b830e066a8cbc507232b177c39147338e661cc42c951938a4e14e43bc4837914620da8c8c63323211f6641587d8a323189c2c9518f8932459a8c6c12f00de052282bc67320ad462e2308baea3131c8c44e9187917a157445d8780a307460424b9182a30b1b1c3915183825e159405e816902a2054c8928027029146060978565017a03e40b4806300d205441fe517f8e0e1c8a881c50b2205073e2b2836d039d415e2b29056a2fb02340125057819e415a25ac4a5096945ee2a1855d0aca05e40b58169139e0d0c05f8781172e22ec23188bd10ce15a2261c4c31c4a0e5432551798bb63efa8bbc3a907a145d635391739142228c4474843908622f444e8722a2e30e141e647c1800e21943e051538e6a454a881c6f52205131e2538553098d45be037916d893203e28a9c36522a545ae0a180f883a3158c0e84243973605d41215169829204cc17b50c3875e430a8b3c50d00de03e403b809b007e00ec8b2c3f522c713d40a4485590e221528b0c8bd1085457e39a833b1c09457601980929b8f062c6e35157868e450a121c24315b1454e2b191568487454c121515b89a6134416a5159894a) (q (ReplayFast.packedGroup 6 0x492233bc50508f249ea00bc713035e06cc33b8016a69b06ec0df8ecca6971aa485e5349803e004404d5347932217644c14017802e006488b5345a68a4d1c77d81fb1dd14d1e0fb81f91fc54d167678fa303fa3e429a1c5b303394d060dd81bf1d9d49e628292790e414cfe2db90a2a67b0644409c6e310254cee92985e6a673003c04940d98aa61bc406c8e22a66f05d45824813a2b2044442b881305494cd67638f1103de3b6a751c2991d453dce7b98fa703d607bc77e92e520214cce93c8722a66305cc588532f83de3a927edc1c11d4d3e2e7c78ee703f23f6a7afc17514e93ade75b8f5f1f1607ac7714f5f83de07cc7654f4b803604a275bcf5f1e9607e475b532da07e4bb4049532b97ce05d452653299c4604a2993c17515cd4c963718934a64716cc8515321807604a298fc54d02b909f62e6827ca63b170c38c531b8aa618cc3788770a63314fc2ac53178a7e11e42ac53158a7e11d42ac40c5819603140125313807e4c4603b8094a61f01ec04a530d8baa4b5a985cb150e0e2c12984c041008a1312983c5770d0530360da87130b9a1e825bec77716fa1dd25c5cb8b0c2a184c5c24b8b981a185c5c553058cfa4152981c51908794c064319100a49f493c18c52ff8b5e1bea97ec6fb0b6a131297dc5250a4e0c6a97cc1d704254bde394911b8e3e446c3bf52f5894215bc24f52f3882200922b7c5090add4bc628483faa5df079c30185fd0d7d4bb601d803f09894bae96492ea96fb1cbc5be8b8ca3b70c6c8ed8314a5d724cc09cd2c902de05b409c83fca5d3445c3cf52e7816602e401252e5807a4a12971c07701a94b86855911d8f3644743ce52df8e760d4c3d3879aa34b0e1429e884b107a469241ac3a9079a20d441e884aa5bb14d421b52db86a2055418c52d982aa05b296bc4e509ea0fe296ac49507ed4b4e21b853522a94b461db80bb08ad44363d2910c9d7707e475d52cf9616118c58652cd8b0e1bfa941c70525054b2e3d48c06a593054409a816aa187054486152c790361d6c0b352c586a205b287ac13521e94b0e38f90870e9d4b062aa86450eed4afe0198094a57b118c95dc401088146ae20091aaa57318ec3bb52b783ae0c5295ac5350f394ace0ab828ca5631b44146519f8272467a957c33506f14ab6383870514f54aae1ac80bd02dd487690e8722a233156c88c49358a0224d425b52a982b63ffa953c63b0ee54a962c3864aa5471d6c40d524b814e492c0b352a1a0563f5c14c8f0aa53f186c3a64c4b8e0e1c14625529d8dba1b6c608529b83d607e40fb8f66a53307c40f98f98a52f160437f529580824a4e2db81a0a523010c85b528f818203e2946c78519c7338c2ac43eb87d60f6c27c528b8b8a170c27c52898a7a12da943d127096d494e2d49252a4df07c40fb8f5c8f7b1ef419850efa4de4a1c8778fd0a50f0a5414c8ef6a4df3c5c9379008a30f461c2ac52858b66083c0d052838a7a477a940c6e30a8a477a93fcdbf0e8a370a93ec5010a8a1b8c38391de896b0e1425a485590aa1b125ccc6dd0f031ca45cc878098831c143838c40a4f71c7c93cc6c70ab149de3828707189149d600581e69b0b1cd43bb9273063936066c28d9d1a3a0a646c04d85a4ea361414f8d18a4eb0a541488d2ea4e708246e352719a66368c1488d88a4df0a447ee526d869e49ae0eb831a918f077c2c9481d903a231a934c5010db6151c8ef48a9902622a2876c70d21da2302933c3af091a0fea932c79b0f3a1c3c5be8def0de61dca931c63920a14986337914ca4bf19c43ce5187a30e219a92ec5550c7210da92dd1f70885496636d871ea4af195c3c2525580fe0092929c5a70ee54946067845ca49f01fc302524d8e522032925c7dd0885492603d81e6a48f19cc2448458a48b0e0429d524386a649063389054a47f19bc22a523d870a3fa291dd0ab0f31457e0aa915ea4731c1438f52378b5e48d62fb8592a4671cec18c52318e521c143a3871b0d1a1dfa917c1e5063520ce0ca88330fd548b67d784b11d0519d633c86750b2548ae8208e230ee2048c914c5b10741054e0a980c502d1210e2ec85070e0a10041d48842a44f458421f51ed8caa1ca467091ed0f06027c1a1816ea44b0eec27c5223926a12ca910c6e502220c9c749521f8e36487642d88a689b704ac890870d09b6230290dc5810df5486636586faa42f01dc04952158e761e82909c3af08a9484628c841ca41f09348364b7d8c662df228ec4010a39483627184f70291482e31c84970d85482601f839ea40f00fc2da83a2a40b0ea451351a78a7a13f423a8385234d480e05d8024819305c4061c0c30192009213ec05304f948062ef917ea3ff1cd419d8778a0a3122482851fd85121b4a8fdc70d231947e62dc90b6a3ef212443651f588c6289a8f9c3f50726021c01251f18baa1c6a8f7c3f5070612d28f6cce122c21ca432a877f09aa110a8f5c3af01a547a61c186d51c45479e279845ca3cb0db40b551e38c72124c21b85350ef1478642488c30f09477e89c84b6a3bb00fc1d051db8da240f28ecc43d222a1dfa8ebc077012d46de24691b6a3ab107428c8746a3a71c541b687a0a3a320fc3eb51cf86ce473639d879a8fbb21243ee4e2180a238828e5c7330a754726394877ea38f00ec04951c58a321dfa8e1c1e3063547061cb83f4a37f164c207866508a9) (ReplayFast.packedGroup 6 0x1fac68a8d6503e2352403d8e0527e214b429583191ace0a0c93f93c109e2137c89282ab02914f0601681270fd614ac29683191a2a35940f88d4900f64f02373c03f0b621b9a9e0c02d09e2137c155915d0291381601681270fd64f046b28d1503e207f46a48e051ae94f0601681270fd64f0468e81ed03f634447028d28a78300b409387eb03ee07ac9ef8d4f1c0b01ec939835d1c0949fe2b18565130224741a489509b3b34cc6d181f71afd359e68f8d8b03ee359a6ccc5610aca36465998b3708c62cc2691cd911a45363633686670b251fae01681270ac60aec6c6819d0b664f043f587af24fd363615c803719b9340e6818d9d09623632677cb6b0caa2d62675cceb19dd356e6cc8d5b03e234aa679c175150d33c64e38b6b02f22862675ccf103e207d4675934319e54fce03d9272a7e314b429593ef831a062c18e53ed9a2a35d40f98d48a78314ac28f877905764f029f5c52d09e20a0c0844cdd89e2137c0a44cd599aa33729f3c57f03cd4f2e296852b0ac6159418c831d05ba4f2a6c8cd6d03ee36429e0d3df27ce4f029f4c0f701254f9e0fd81f71a514f966a28d7f036e06f40df8d3319d24f346db53e383d634729f0c00f01354f7e6cb8d6503f234729a1c03d26854f762bb819ca78314ac28f8d750ef207f49e053db8b5a4f6601e819ca7af016c01253d59a6635840f58d7e9b7f34cc6df81f91afd4f4e16e93d18b8e06ba9e7c5a90bd537762838ddca79b16b49e453cb848a0dc29e4c03703394f1e2bf864aa75715944e089ed02ea269a935c52d0a5649aa69bc177150900b619c802d0a5a14ac9368d3699cb076c0ec8d79275606ca66accd519ca070c6924cd5838a33529e2c5c7277d341e2e681b299f733e40db81c519f6340468353bf8d6642f29ddc3ef00e14e5e48e901382ea23ba6bcc5830352009266ecd1519ba071c6b84d378a5a14ac19c802d03ae0c7415682a90556084c809856309e2137c0a48d790f5e4e7c69b93971b6e07146995397a72e422c12d938b8b8e06ca9c3c1b304b5422e026804b04b535e629585630a3e1dd49c587789a872cd41c28b2e9a1b42548734d018b8e21de02681b283a717cc0e9402d867200b2411cbd302ea2bc23f5c5650b4731fc196cb3d05df05d4545402d8a5a14ac01682a904060c72016c2f10fd62d1469d82ef03d2158c2b28877036e0cb41b8802c865b1fac5a28877036e34ec17781e91a0200b6147852d0a560c6419682ad0556208c6a18cfb2116168c016819490ef1fac5a28d0d05ea158c2b28371270e21da680c37527752d165a281af035a171c0268d011a4a33560e48cd49a0307140e193be968b0b7470247eb85ea0bbc0f4828f0a56158c28f8d7f0f661ebc345863b0ef235d415d82bd168a34546808d790b3e05fc2f887eb0f8618729e1c5cd035d4f0615d8d14a77b014c0d65387843e4e1a69bc5630f5e35fa66bccd71a6e33740dc8d1499af335c0db81bd19a9335e66b81c31a194e1e2b1856517b638149c353998be2187a9c3caf106922f1a177c2ef0a5a14ac18d93870e82158c17a87aea70f0bbc9c393bd1c0b14b42958e0485df1d042b1856505de0dc49cc82dd0f5e4e1c6a28d7f036e34ca69dcd1d1aca06dc69d42ef86ea0bba9d6c5c727594ede02681b085df4edc17793bca77f06bc0d685c7009a33929decd7f277734cc0db81c31a8a33a49dcc04d03594ede296852b1ee24e1e1029386a713171c0d8527fa4fe368a9c3cda3057649fa5a2cb4504264e1c9c48d3c968b15842b19397168a34f69db93b91a1a071469e53b9837e06dc69253b79a2a35c40dd8d36a76b0ef424d53b38a0631429d8ca130cba281a9d7c52d0a560c629d6c1b1275700642c953a982ea31f29d3c5cd03614e960bc8b36a747158c3d9539f8ac2159403b939ea74317d40e9539f81e23e929cec0dd01294e6e16e8370a733158c2b2901306e14e5e2e085610ac617dc354867ea72b1acc3d9539399024e460ba8a8ca71f1a2c9be538d8c62164a9c5c63b0f654e262b085630c06173434453878ac2158c30185c10d11404e296852b04fe0c727d2c04b01a53dc6154831c859f1734858423380a6036a113c2271f4a3d6c1198fc6844f089c809821d1ee1089e10c82271f090b3616784d905994e1603f824703cd4e0e02c805308ad4e0612681e6a6ff19743c15311875211a421f4ca38d9a0a32648c03301e24c42173d37f192211a46514105820a0b9c1464c8d88f23232647c46508d6323a646c46f08fe32329bfc46308ea32529bec5f70c8d4dee22a845d01ea128a9bcc66b076a11529bbc5510812122431a8399086d472e2aa91caa6eb0fa42d5803907454dce27a83df02914dc603782430292178c27a90b707e94dbe28184690ab14db6281936b8a8215629b4c4910d7930360298c0ca6cf11bc32a93650efe134426a855923ee10f29b2c8c3118a2124437843d099e15629b1c50b00d2048c0a45361807216ac1f483a0a6bf080c01e809aa6bb23fc2ec88f0a2371c1488d535b84d206947925359912221b29abc5530aaa42da8d2c55501353f6e2d885b50ee52a4e2ed8a929bbb11d48d24dcd9bba07140df81c91b9937767ed81c7037637727edcfdb1ba14d562db82bb0dfd4d4e0068094a6a33b047b28eef03d63e5a760d35103da07dc76053519daa07c47aa534f8c06)))) (q (q (ReplayFast.packedGroup 6 0x526497f50878e0a1ca484354a5841e1932a51c5770b0e1be2a50c27313b5527e2da949d807e42da26fc4df0a75526e2d785b1099552662bc85870c8d525e20084630cba52569b28784a927118c98c5491a0c644a2a47c5b30341490e3d39242a91b02ec07c5087a10e1c7aa45c07b012d522619294892909480e05a9202a913064445a88110549521e0ee831aa90b186c1928748a90706441308ecca90316dc0cf4b998e0a2e62a3fc49108b151f67b68f5d03ee3b22a3dc3b708b951e633980c108b151de2b083af217d51d63d38378a8e7075c12c54718bbe15141c2914ea8df0334012546d907a1062a35c35320a951a6231884aa8cf22bc6709120a8cb141429f86e320c9518e441865ea8c318ac2c9545f8db64192a2ec3532399516e30d841ca8b3118c634545786ea4d12a2ac729230d514e2d89290a8a30ebc702506588ea0e148328558a89f16dc37d544d862a0b6412c544b88b211741d784a298271b6c36e8c12a59b15dc96654498baa0feaa23c35b2219130e28484c2a88b16dc3bc54439142052295dc65925755106004800b01a145d68ba8722a423144c908543f8dba184c3a4543d8c22183442f5087a10e1d1a7abced725323d5a63bc7070e0a30d25fbcc770dba1b6c5fb4c7797fa1b8c63b543b86fe12a427c4a938bbe2a4aa1cc563094e154c397903ea86f021404580249b97142c08e8dcaa86b118423a8aaaa29f14048a75433a8663efc35a8fc4a8671ae435b8fb8a8630edc24d542f8506509aa16c4dd09d6052299ad335285750ac0fc81eb1f0150ae7e181f31eb550a62bb857f0bd5509e0968108a84b3e4c76881fd1f59508e098805aa84314340379168a83f12449475019870a177c80c540f9f263e742588e7aa2c713848b14dbd8766016a46cc06f1b7a2362898c3fb07ea16ac85b5123809600cc038474f86ca1d3c89892148f7f1cbc33887a30f311b7e28091228ae723dc47c802482c31c148b08161281d061636f86d7030a1efc2b9471d8e3a1344392541d8e0a1954986c785222a4aea8a7d14f0e49245628086db09661c941c1930c9227244c48a8024a83704c40338148a8330d8c821416182c210faa0bc7150e1e0a32a0ac6130c362b92a09c54b070a44e2a08c13b06d205ba22dc0c10cfa116aa07c55d19c22164a06c5172371502e2a284b4a75b06249d652f78e0a4bda941c505250543fe28190fe88a3148c22851e38aaa478a87bc50521ed200e27f8802a097140c8254d79831235e2173cc8d05cd005e38a8016991f11bc64748ab8e1a22aa09ac13502d14dce2709372a53307ac94c526d866a49b26adc53d1ab54d2e2e0934aa6bf01ec9af51e5827647928afc35f22bd21ce2b18872a8131b3c2c385810d061b443d05295858a4a525c9c5091725444619d9110a80f0a1485047838caa4c0c3c1540588b611641db92f2a80743f423f886d11221a9aa00c7130e1e42ac6f7879ca17f129c85f51398db644e425953ff88d20ea421e53fd8a7611460408450a25b1c1489686c4a7f7013c1ec83baa7bf05542b287350aaa14ea7bdc45d0935262e1be837f0b0615ec28493de929f3dec7d981ed1fe5251e4c589470db6253a6dec5830af617ac9ca85e693171b8c36e898a9b07360c69482991b79202e372880b096d4fe645f881f0e8d4f7e2f383f2a6bb12549ef501f86fa16342bd850b098a388c09286faa03b40747d88691203d443e340845c9d5b0e041bf88cb1d5a01bc9fc87a50f524d749fd88fd131a26444c189990296141c38282f312aa04ac8bf8349113a1f6c67081670f0a027c3298655221d4fee4658ead00de4fe43d487a502ea23fc48088f1120a1c1423f850502ea440444e88a719c221bc2ac851310a20bcc47353f991963ab42bd858300de17ac008858d09520dfc00c82f5033e0cdc1bc82f3028e05040d98d3d09f20d4c38c53f78e0e19de29f8676a6bb4d1c0ba935d12014d1e9a3898c9d5b232c00885830af6006475682f5033e4e542f5882b05e606ca9cac49927bd3ab600885830af600642f382f303660bd46f1c19f105737349ca882b1d5a070c6f148d986fa0dfc28683f89197232c0ba817311b1232e47e817711954fd635a80f71b9a4d42186c30d0a754fc639a8776a7d7158c254837f26fb1c549be53e3891249761be838124b94f7e1be837f278301bc28683f4a75712449d5523d88c248f29b8c50d26e14eae1c0837f247d4e566e68dfd1daa06e4792538182ea24029bec13309f149fe1a78378a4e70bd44a5510f88ba2612702c0b50822115a6ccd37d0c8e17e43cc4d5b89fa15626a7c48d11451d3e1b291cc8e931d24289874e9a9314148874d3b80fe180c9c049b982ea26e268acd151a76353c0fb8d109a7707b49f14d159aca34540f88d4899f701ec1a7927299d7004c0494b4585ea00b23f5d3df0fd607dc0fe8d748fd734540fd8d28805b4e5493f8e05005a049c3f5856109e2137c9d5814901ee01bc67d8d23168a34ec0ad8a85150211a453e4b45805a049c3f5939509be13c49d5814901ee348c031939f006638149f5927f27e215845a281b30b9a35e403d80871ab633ac6cc843b18ce05d454053ab82861fac66b82ab27954e56016812724fe09b49d5527f805a049c3f58d151aca07c46a4807b03fa35d4939927f048a34f40168563272a4f9293fc02d024e) (ReplayFast.packedGroup 6 0xd843a784f9242a2f4c1d386530cde319c05384449c0b1b74285896d12e2550c38e8c530baa126403783fb0486372c1d9810b291255fa42ec4cd0a0a05d42a08a7f14aa1b7442e87b5150e11e42ac886710d221ac670881f10c648c427d8a8d03a229a242ec6dd0a1623bc47585410a0a2174534870709f649ec44e847508c6338453e8a81224201bc8398a8c90bb23bc47585410a0a04cc9b1885d114e21bc2ac845f08ea118c53e8a8122de01bc1d78e050176372c012485d8a1604cc9b186dd11de23ac253871d0e3e550c2ea870514fa2a3424c806f0486158c1fd83f71b960ec48688395097a42ac81f44cdaaea1ed4ac1817505e2318463d8c2d0c26176c38384cd113a229440a8ce11122450c8908bd319020d9482a86530cfa1a842328c66899b560c092817518c255d463d82f1185a50bc2ed861312da25c4285854f02961ed42af920122fe1c7462984cd0daa01bca0d9041099248348b18525072a0e5c01294d519021ca489088bf10ba1004633848f1c0953566cc94d5205d560eaba8a8514fe2a1c282854105e2560623c8a692af715648c2c5db0e0e4612abad57b02ea142c178812512e225b46168707285e55d444e92012b02314aabacc2d12da25c440a8ce122423204aba914382560d148a155818932506ca1b9166aaff50dc093557da40245fc62985d5048555ee5428a7f11d623bc28285410a160bc4ab98a69113a229c670886f22421564546847508c629f4540806f20e7372c83955798b6216bc71155778dba13eaabacbd30e9e19c41b28713241a018c89281b303c60962ab5d56b09aa1c0c1b092150ca619bc8fad1f5150155ce178812514d245fc90085d5048629f28d0c0a70cb24682ab8c615011e049a1c3c38710c122b624588acaadf030422b556d89320feaab5c7051519559e38a83612acd55a60ba8a54aacf37bc90a556582ea29f2ab1c57f0c9145960958166a27314342a0850524d244e493d810b0706117c8b2554b894a1b742a085050abe552aab0c8c110c61c6aaa5c707025613ec93d9139113a0efc42c54f988ea31423efd19d0fbe52baa61c615200551c6437936e9007162c324423f8cb208fa2a2c3252a9512d623b8802830b151428084a502561c1c2af85df28e2480490e889d113e0eac40a8ce120c60b448dc84b50e5a0612306c5db28e2530c1d494f90dae1832aafc04b00495576286849507f5530e28394c2aab7506ca1b555989320fd2900c507240150be0ab942ea7bb00f403d820327ba079aaabc063286d55563a78365222e0ab415b81e5062950f619c943caaa71bdc1ccc399099555461c1914eaa9f0d94aa452598a024962aa6c10b24d1552e30a8748aa930ce495b5547a5da0252902c4612409551670c9512a95f151ca5755438bbe1c7296ac38f00de4b52aa0c4e70a7554fe28385d90752129490e553d80de0fda458ce25071e01bc24a88b0aa771024a3f5539a09e14eaa9bc5930c5254d620581e50c1154ce29a85251c4a0e3c90c85af086d54c62a0927b8a0a49eaa93c1d12a4e1ed2a97c6712a2554b6371871ca3431a948d08442a1d713148759040aa5712643615073893219bc83983af016a02ec1fa8397004954a62ec850710c61c9426a9100a87b075c97d500b8cde54920c2c0fd0309220e1c2900a8cc30e14a94460d8c1a50f44418660aa5314042a284b2aa3f04c485f529daa3e4a7460d4ba38e2e2e8aa45c20329154bce03392f2aa4f1ebc35895258e2a0d8490a439d8b620e72a91c707258554861d7848f22613f4e7e98e97052e3bf2a8fc28f253a1b8c65e551d8de61bb42c952238a02488aa8dc67308b15466109860b083953de84d94f70741545e2ed871caa2b181c2095241a0ce14ea661c6532a252f0636e86db178130861b292409827330c6098c20a1a30dfc868441f8e8e146420f54f78b62084a8eac83d103e4752401c5450bb212d4401906309aa227c88051e98e6653da392c863106e1c948f483ccaa271c541b587a0aa2319cc35e550f83d63bdaa86c5a70bc9542e36d874aaa131c4c3d055078de61bb470c5505a07a0c72a81c6f10c821de2843cc7f0f6a152c36e861303a2421c64055018f460742a7fc6f10c661de2a7ec3eb0bd553ee2479072a9f3176423b86a4a577119405392ba8fbb119405381670fba4aeaa7bc7770eea1bac822485382ca1102424c84910a553d638e91730d4151fe337947ea9e7163c37d521b8aea486aa78c57b0b1a1bea661cc130dc6330aa77c27b036553b62bd85830bcd52b62ba94aca877160c2c68719287553ae94585e4a21f160c1bf85890702443aa74c57d0b0a179aa73c575252153969668778a9c714048ef54e198920d145f554df80960342a6ecd331a160a5c6c451f9808a47e2a6dc26f1f7d53667ed839ca9af1f4c99d54d58fa6179a86dc57721b5534e15c94d18082067aa67c6170d4d53361f785eca997027c83954c9891e4a3aa63c07701a1531638b87112089530e23b9174a9834a2c85e54bf8d921bec2ba8718a97b06b40d7805704f552ee0b2843ea973400c7e181f71e2152de39a831d063233ec1ba8776a17f0ecc85f52a58af24a92a5ac1f71e2510861a583491791106e20d8511084152ce2ec9022a0d70f8c83554b182060aac14654af8a0244a2a56c57f0c8d52ae3a2902ea95315dc2c386faa94f)) (q (ReplayFast.packedGroup 6 0x524623f84791899520e2348c68a8ff16c485b51f5aa26194c33e91f4a8bf09bca675439811e477295bc33d256d50361dc805aa50f1554943487f8e0a206c874885b11825032412c82510fd50be256853aa33717648cd5371898a455c820505b86ba416a0b0c507075205820d5c717077206ac66b84f8a3131c148c453598e0e45fc44c9142a50f18e48ff44c18932143403781330292154c9118dcb094e1cd48b78077004a434402983f507f6335c1c784c120de459ca62833d0ef102ce037849922da4a1c05980b922fa459a954c11b285d4a1e037916d0172126404794370116046c9b85269a872009205ad521016a4172930c1d704ad488e28692ec889b04cc38a8361243e48542b18735094e154c28593eb09f2413c2e583bb089a14ea90fc18d03120bb28aac639092e1afa430d3590d49043e0878860a2731bac8fe5135813e417222dc3af08b544a60c6818b0629449e37a9134a097455415b8c06a043030433988708def176c943871c899b20e443642ef899a0bbc63f44cd8abe133437b84a50db61404810904b224e31ec89c8c2d02561c1c894848b092a319c62983a90bb2487a894c5010db6151c8948c530bb24aa2894c5010db6151c037850d22512456178891517f1449e0ba9020a097408426686f70a021b6c2528497224e412c0ba9139185a1c1c911889d09f5488e095855f19c2216489083a70752498464051398dee40840ba814b0a8e0bc45fc81112aea4562893c4cd092e408437b85010db6151c2af806f0a1a449c0ba8c2d02561c1c894c7bb0baa1c6ca09889f02165242893c50d00de13349ae849720421bdc28086db0a8e12bc09982f102921bf4085926922521c14831889f0e3a17541fb8391072604a4010810302ea32048509566a097560c810c6f70db6151c5429021150e449c53e90fd10d6218c82551278db601bc893945f14d1449e28685010db6151c09981490216545c8939128a043133454286f7095e44e453e92230dfa2954aa58a690bbe125c28086db0a8e157c81083bf0e3622744538ce110de4dbc0b18a81233a402c54650218e061c14546873b06c207443d0866f0d5a2a042349020a4471b6c2a3855f05e229a409587070bbe0efe28084a50e36488c44e88a710b221bc1df8558a273133424b8a8511de23ac37b85010db6151c257806f0a1a51fc534813305e2052437e810b227244a4941870320c62a3444f871d0baa0fdc39d91fd0722559aa3fc6db28bd4aa638d889f20c6207cab8912902b61d2237bc6f71d3b31c4424c17515051bde26685510dee520c424854f28fe560c2838e9d02ea2fe46168c7b0dba0c9c383957125853a763da850b024a17b4820817518f6176c74e82b7255151fe424854f099a520c37b87b505e2560c283817517f21b74193912d03a23202424c4cd29061bdc5428a870a0a1504424886b10c651fc534870721fe29f2a41c49529e551fe1788a550dba545a424c55921fa117ca798a7c8def13342af8497290653cc424854f2b06141c37b947f17f230b436e8327117604ac38384fb1902227444f881f0e96145c42c83a7075249869308c66a8ff05d442446f7899a520c24b94f31092560c2838551203e142c09290410dee05d44b68c2d2afa1c1c44e881519c2450c8908bd32aaa3202424c4cd092e53cca418551203e129c54288eb14d214142a0870714fa54cc52a86dd09f649ec44e846919c22a044248561081219bc39d853b28fe45340ac815700aa13d49b18024aa6729a438385410a0a55cc44e88a7102a3384437914310924dbc51f8a81018254eaa79c56f02460494a795483899a125c178813326c655fc2a794f32b0a141ca99958717f20c9c8968c810e2a023c3a7812706820664a418bd2ab0f05d4abf55338dba05d45fc54f39c4a4b54a9985a929e55616abf958382ea314aabfc13326c60bc426684970aa2407c2538a8511d629542a086dd2a6629f4aa188a710de4dbc540856108124ddc9bc90670a765546968904eaa67142c2a884a70ade0e3c0379533023a0fd4276903f21a1504e8b1955107e9421e2ed8a86922b45648939516909329a48908a8c899b13344248a8518c231c448a8c7b0c26421c61687070a021b6c2a792c302b649a2843cc7b0a020bc48438bf8922b13344248c710a021b6c2528a850a9e31842af8915185a04ac3839413093201bc28687bb0baa1c6c911889d070621641d383f4a8271c1c638850118c2504c62949158a022a142a7814b02662454629806f0a1a0524178810b17f244a4abac3272ad7215c3ec815c922b140436d8a850a9e052c1c284b310ae1f641788bf902222176193815c90933814266884902ea15042828a8310ba2a1c037850d08f215646a4886910d6042c8318863122a0522424c4cd109238140ba8a8310ba29a436d806f28bf1c1c89c4849899a2124702c17514fd21260ba81330a821414541885d00de14340a4810b24d244a4424956a90bb15042828a8328be29f2266c4cd10ba2a146308bf9064e1b747028c7b29ab50fc839c8b510c6545a702c4cd10ba2fe436e8c6120e630b43838e05113a227c40a8ce1103e4484a428c81024e30b48a18bd306ca19c43a781d70e260964a44c25d2463014c0d94e059c0a3182839c6dd150a0c9c2a7850b094e04cc702889d113e458440f86c50e96320428c85630e2a) (q (ReplayFast.packedGroup 6 0x142c0b088b103090f36177910305ee05841778555092e18e409993630a160614037838f1b960fd421b840d21a225b40d5c17511d50616ab28c5282c305841e981ab030a2fe45428c710dc64564831889f2a850786275813121f106ae0d582ef22060bda0d5c16118c20bbc2a9850b02664d8c1e983bd26e2042c0b084c103c206ac1de85ed0266142c2a984a712e225b45428c810f6631ec2ef814b08ee210ca948db718ce1f541e683d10e6a1dd43bb81270dd653148228411876a13e20d5c1e105de154c285813326c60f4c1de9371023a042c28381610982440c253897112da2a14640814b0e0a465444f87350dd20f34a7f819f0742388c37583d1024e18ec1098085286e077c89281ab0b250f46191931e879b0c8498f41e185de154c099850b07a60ef4283936302c2129c2b1872f0e2a4fac4b684f90bbe0e9c3708c7b08ee54a4423888f0dee517c6338127076e0ed439288a510720f441e6805d0706372c71180250dd61bc420890450b2619d40f086088e4b11dc2859529111e517c093896d2a861b54820811d286d1b86397850b0aa61c92260d10317f105867028cf302c20f4ca32884882c33814260850b05de154c1e984750a7e33cc87f817518ee14142ac886b10c6219c67088150fb62a3453488ed11d20d24428812b09f61e1416a851b0a321cb439595290dc216fc0b3816110be08eca3150ff8a0a14fc1e984750ab20bbc260886b02ea1cbc431850b0aa60ef42828a690e0e13ec87f86d5150e1e8c9154cf3830a55a25c6d20114d11306702853f07a60bbc26093910e0a25be23a896b8a0a15644358863232913062a9850b0266129c2b1871509f20e9c2ef8e050a0a11d429f8559098221aa392c7a3171a48aa260c50b0e490f4e0c283d312de31846408bf9150a1c144b5818509820bda429c65523c2289a260c96f18a60bbc2a992231726129c1e98c810e0a1434037818518c204cc0cf8853099e13043d98c7b23ea176c63384650caa10048d191d90c16185c3938777067a049a260c96d12e21304177485392de314c09982ef1726129c1e98c810e0a14340378c6119e631ec2ed8723113a458467091f518ce119432a840110a61e128fac5611742406694585e699e725bc62982ef172606142a99223033e25b44b884c092df0f4cab2818505ee25bc0c2806f0a1a04cc0a4810b02ea330e5418a8d14aa1b8c9414bf38daa13ea4b7c18505ee38140c2896f02ea14fc2828a8d210e2a1c3828479266525be0ba82ef1726154c911819f11b223ac26044d98a7e525a1e9c3d309b2314a4b5cc710a02044494044d9830a0bdc542818517f2136463d896b18e21b8c48a496b80de04cc38a896d12e20bbc2b185531b96488c85f92688def119495d8a2719862f4a1e9c3d300de55921e9c3d31c091836282853d0dc61bda1e9c1850c1a0f4c0ba853f0a0a5604543460d830a0f4c29f860d12d60614679817508f214348b4810b150643dc52a496b8a0a2fcc62a8c5129221b8c3e9c5590d8e545a306c1330a1606142b18715094e13e41d383d305de1cbcab289cf02ea18323dfc47928b1183629f8505150e2a0423c855910ce45848fa92bb147d0f4e1e982c905ed1366a8082ee87a70bbca80817514d10616177828f220613641e987bf12d625bc6308c7119020bc4616834903090f4e26c850705de440c3df8c6118e20e14aa787d318f6176423b860d00ba0f4c41c88a52401183617791030f7e31c426c8c610fa631ecaa7872f08ee1764383812b070a12944b7896b0efa141c2af9201113a229425a921d102a20e4448810b07520eac8a183d3241a319c3068bd3037a19f4a9982d48fa70bbc26c87bf220631c4630872f077a1e8caaa8069073e40643e985eb0676494aaaac2ef09b21efcaa7910318e21294383812b0a0e157c2ef9201113a487440a83a92286319ca0f8bd2aa9f0bc461647bf82ea136428387bf14fe11d498c924b90d6454e43192008f7f0bc453444d985de440c2af915302961364aaa82f118ee1efc6388c81185a14041a4812b2a9e31ec92587db19c2059c3c2809f0ca61954a7d8c66aa9f31c4280806f0a1a0bc4616896d12e2309c24c80b328932f4c43fc879102a21fc44e83a7289245fa3dfc17522a513668a9955509b205d46308c7b00de14341788c2d0e0e0bbc8818c710a0225b44b88c270bb630a444e88a5102a22448a18bd30f7e517c093954f0556556a8e1d04f23860092925c89d1853176c8bf4c27825a046c0a447bf88be119422d8c6689b301bc17882ef0e5e052c88187a30932559c3df91cd0f320d0c329866f09b205d46338c2d17a604ac05392c72285136626c84d50e0e30b46138c29178e118c92555678a1a13cc906812122615556ac19152a99719545405153a2a62a1c177954b0a0229fc5428479263221ac431908705e229a438385010e45454e177954b0a02440c8a98a8d0e0a4aa447588ef14fe2a1453e80b300de143424c8a3f05e229a409594cb113a219c39193190baa118c9338a80a9970d2c38287db19c21e148dc86530cba146c54094cb02cd454e177954b0a0212942af8a7d05e2454c037850d093229a451f812b0e0e450c40a881b113a216c39183a72891552e8818a82980f1cbc3d18c06aa7740fc04d553386861e82a79d0410996142484d479ba8021e6aa67c40925a1) (ReplayFast.packedGroup 6 0x544e8b08ce108814bf6285855125fa4182120c1a5048153fe2fe85f90635533e22a8459076e0342a62c2bb2901302625882a318111ede13d9224822b1edc08a48a3890e228a28ec55b0a7e1472a4bc7072285110e38a87a08883110c22084d5238952462d385eaa22b19cc70e44458f0a44542224f39868e069479c47998e761e62a41c5a9243617aaa37ca5517f205d45835465801a002414685810365518e1e48388a8bf0814a47545981ba43e4629848318f5514630381e6a89305d4510542fa09e23b2a0dc0cd07a5114629b8450a5970cdc965525f86b6497a944c4fd251141460ab9050a3fb1c448fe540b89fe502a891c0f122454cb6286941a826b054409a4ce583123392915c4a7265915762a9922a89b7157426d4c95890a120464a5413a3ce1e7a92ec6c108521aea700c40b0c1123a63a28e008e5b102439a93ef0c72122492e88e90ef216d4396540386ca4852405c54109fa202a1ccd293073206829f5c7290e994b2e39a92caa67b12b4255828ca63f139c22b52838cfa3872940c3b508ad0f4e204947a87a30f441e98c5487a311fc1e8525f8f4e497a934c6150e99497639f866510e5491e00c801f06fe034422b52458b561af2439c56108121224aa0914c86d71c541b5921f2a8920861ae8873104149060fb8f0a88b7123c22d523f8b921c628fad38b04bd47ce2479450a3b3178c8ec51ef807a522a8f0c73b2a5d477e1a5919ca3b317842c951b9813e4c425e2c6e3178946862549244a32b1c0c85f51338ca64ffa87cd0f913ca121462a50ff8bb21a8287dd0031ed607bc7ce50f9890211fc4f750878a821b1283bc639092610da828c287284d412e33787b49c8b27cc88189ea9c3b0304690c48b19e7102422c4cc38c8a1de25c6c6e309f520be3e7882e922b124c35e472b894e1584204848926f21caa476c56122650e6e1cd84c491d31584204848926f2414431a86290a1d22c62049246911f3fdc3a29026818f031ca374873834e097a42fc27300be37f242dc2730bb63912424c67d10871024243921290731b8c330472d8ac24de4287472ba6ee4902287c59320ce43ea1e7c409091248fa1e6c40910e50efe248923e85df1ddc3ba86330dfd058e1da887082c317841fb40b385de05842aa80b3077e058c1e683cf17f11306371850e879f177c4b6897100ba023c04380f701e22a140939125064606444098c710a16047483084c50daa0e0c21283cf074e0ea426043cf8a0e1c7483b83ce8def0644787450fa2b2418c44f871c82c70efc1e68bf90dee31c4371816318f6143ca8b46f78a160efc8b48123079a05840b180b3077a17b463d85d917f2023c0938199032209bc76a4163877e0f345fc80b302c631c4371954318e20efc5fc850f913e418c8ac8a8482c7058c1df82f682c705841e6896d12e2372c28582ef092e0efc059813326c60524085808702c600941d494cf18cd058e2ef8a8502962fe4283855f011e049ca80832319021c148ca889f0dd20574289850f2312058c90e43cd877e0f3417b43d388fe520a1e6c17502c21bdc245845f07a60efc05982ef0aaa0f3452a8a830e4b1b8c6ad86c72a850f362ef850b150e2a04a9483a9108e21ac1e690fd147e14449ff86530caa02d454646f781660f4c1df816102ea177c1de85ed011e02345438a55024e066423f81911e090f4e1df82f702ea0f4a370ce1d1e0a06e479e43d385de058424b925d077e02cc2838555011e021c046950114aa23ac0938199151a177c0c887050e462274453873519c20f4c540856108124b44012904f285d0f4e43787050a0e157c23483a926de348442d851302c646e21dfc0b30a0e0584177855f22060bc41df8c2d18e204ac38384a50bbe45fc90e889d074e0ea440a8c672286122c204956f17a50efe1df817505e20bbc88180b315062a1c29e90fd10d6218c5c643bf82ea0bbc8818161150614f41788a6902560f4c63b8639016615542af85df077e1b548ff44c188ae319a1e6c26923410e4e2ec9402816b1cbca8940b382c20f340c2806f092a02d4059839317f230b463886e30a0213ec44f906322b213021c9c0b3016a05840c2849500de0f340ba84c0816702d405983cd07262fe463d8c710dc624545424393830a01bc28681330292042c05a80b3079a05d452a8a870c1a2a0a05ac161030a1254286806f01660f342af82f1016a1b846168c7b18e204ac2a486f70216140425287070bb60e4a37bc16100de14344b68c27092a4d74a0d916323e51b860ba80b5830a01bc28682f105de058424a80b3079a157caa58a8714d22a1429e812b016a042c3838501094a2a1c84383939852487444f83a720c647ba05ac50111d62a14037850d05e229a4613849526ba506c8b183f518520e4c453802510de02d46ad846f15010f462378c4e81670f4405982f6898314342af8a5514d22a0c54286e302561c1c280853d23be1eec08585d5282502ce0c2850d00de0f441778161092e49741e6855f184e13041e9817512da32046168c7101660d240958501289113060c2850d00de309c177816107a2125c92e83cd0abe552c53488eb0a0204ac0598a3f068a0f4c43f8a8c87a71cbc3d1904a87a30f340b082ef02660614037850d05e2052408583d1011e049ca8083d3064605d499e8c7087a7330c54243d185e255a45fc43cd879a))))) (q (q (q (ReplayFast.packedGroup 6 0x372c047808b010a50dc868932d002e2e4c2a9954f20fa10fc286806f265a049404581312ae20cfc2a9808f1726553c83e90530c760bcc25384cf07c62c7ca6044cf826201bc253850d01f2014ca60443f867e01bca1b8b5b0116021486892e722de508c6bc87330ef21dd431782090f4a0dd433f825c802f01bc6e5943716b60bcc996812501160214868808f0a1a145440b8af50fa6005c5398ac314be1b743918a4929ea069424c916f07ea014c83e8f3e802f01bc0478dcb011602148689437265a042c09282f316b6145440b8af50fa6052c00b84cf0faa1f5c3e887c5064e303c60584010e4610fc5e147c580de023c6e5808b010a4344a1b932d021604941798b5b0a2a205c57a87d302961f5400b84cf196a32ac200872317d210fea4b80a710361f1421f47d78a9a153c65547d180de023c6e5808b010a4344a1b932d021604941798b5b15ea145440b87d302961f540ae87d10fae20548b0883f292e01bc0478dcb011602148689437265a04941798b5b15ea145440b87d3002e133c537872317d129be037808f1b96022c04290d1286e4cb409282f316b6145440b8af50fa61c8c5378bdc8e470cd43914a6f97be100420e843f0c26027c8b78be48fab311c5f68c390a9e29ba00bc817029601bc0478dcb011602148689437265a042c09282f316b6145457a87d30faa153400b8c4717da29be53783272329005e037808f1b9650dc996810b024a0bcc28a8817011602148688b5b15ea1f4c3ea854d0296005c44e889f102a1ba40ae8321292e1c8c5f4832717851c8e0378dcb286e04c404592e703ae0d3c935916f04ba0de485f878d0f55005e28a870700de372c045808521a250dc996812505e61434ab884a7002e0d3c383806f0a1a1c8c2ea83fb01e6508c58fccd52979005e19a813105e6129c037850d06f21c8c2ea83fb07f2126407983950f56508c2b194bd217e075c00b825c8fab052c61c8c0b19561b74193854f02ba1f5443184fa94df01bc2868c3d0802212c20e83832ab2417a3e9c1750a0a29b429f8a6f25ce45bcab48a7914a629d436e87d294df29b429f8505163e29e451e8a6f14a6029c20086dd0ab254c443384d5244d2c7e29f806f0a1a1c1cab4849907f62bde2ea8aa58a0a4cca536caa514b229b436e87072a612bd640b851500de372ca1b8b5b0a1a4cb4092808b010a4344098957105e6042c047845f01f20fec1fa809f25ce014c2ea907d072a2bd4282817515ee1c1c391889d102a2c7c231949714852c7ea4b8a4495ef29bc2318a6c95632a942318ab095eb2bd45f48c4715860d14a4b812b02964b1a57ac5d5094e335c85f928b0bce2bd45398bed0296153c19386dd02ba1f54431871c95eb2bd45248bc3066a0c9c36e8f331c2206f47ce4af582560d14a4b881b21d21d6c460816723be052c56287a706a6500240bc51500de372ca1b8b5b0a1a4cb4092808b010a4344098957105e6129c0478b512afe205c22f80f907ea014c83e8af5164a2c4457d8b6f034a1b747938eb10386379257ad2cf1bc21b7457b846315ea2c7c8c28a1095ef284c5908af7230b0c9c0d283351e6537865af846316a9205e0378b5b265a143440b849922de0fec1fa80530baa41f48c291d116562c040d28de0a3a314142a0855910d6218c391871d0dba4c2a8c2cb2516222bec5b786dd034a3cfa5adc48f29192d46179806f2556532497380f922de117c40bc817169e285c5b58b1116de210619394d4902f205c29f85430a822a9240bc81716162c7c5aa918516a1205e420881708022c845868b5b230b1c1c36e85db24f121062828b2b230a2dd240bc505263221a4435883d10c610743098b272aee2c4a28ac50d00de372ca1b932d024a022c04290d1026255c4179810b011e145495594c925ce03e48b7942308be068c40b8b5316ee2c5450d8b5d16e6152c20083270c261074420883f0fb222dc0ae851b0e99205e40b8ccb19662b046548c19198a052c2a78401064e184c20e9195a3a2057240bc17514ee2abc5638aa3159a184c2a58401083a20ec41e881522c221a42ac84cf2976456a28ac2f3094e01bc286957f2aea55f4098806f0a1a36f404f80f301760fd41c1957319ae4654995812b068a450c40b881b107a1d6c0b3851502962abc5609469154555fe2b280b7297a508aabac13105e6129c037850d16522d4c57f81a52aea55f6a5e81af0b8e3352abacdbd01e602ec5ae8b6d08c637866f08eab03863c8aab9ca7702ea3112ab8d0b92adf067c2d683f8a9ab1b74a6a54f594922b0c52f8abf155653d454f55698a0a55a45528ac9230b461498c55698a0a1c1c2a095310ab21b744358a612acf218c61454f58dba196430985db29e9556e36e9530aaab052c3ee54c199ae5304415554f80de14341fa83f9093203cc2f385c7284547361b38155239a415427b8d3b02e1552e280850518212fc6382870717e155161348f208e3714142ec90fd0d8e1c6a70bcfa71e7606fc0de81b7201e385c77e9541806e135e2d6819e85ab135c16a5533895a129c0944c038bb6177c6015023a0463efc3498fb6a0471a5c34a9022a887142c0919442a63704bc45c816901f20544892512f8aa64c6c8978770a9a30b14a68513b8a1644eaa24c0f100ee009486194de95a72dfca248ad2992b11c464a552fa67a361aa94c0bd2211) (ReplayFast.packedGroup 6 0x26b64d689f893d7153c1949268935b26b44f54da783ba00924d6d107135900d601a81289387369ca5e8f3a935b26b44e1505f82aa417a0e7c1cf0a724792444c8890b25417e1b190589f9f4ff43d04f3f80b206c24d6c17513593ccea8988669dcb401477b81f31ed93b7e39a833d0eed3ac631a8592914322849b84e9381120244012451d88c64c6428e88669d170d3c0f34e85a936132c82084330a124772734c79104aa1a12730c2470b8e42c2708c5ed0b520b6c15686cd0bce4a2c28486fe9bcb07a43254de189ca0b846c24d9b8b8e36160c981b300ae13e26c0c34f2a9105fe151817e9af30fa45374d37812632ce03c816898831b6ca9849c19382310469b89a6988305cc0ba89ec938328349d289c0853f004c0058070852b0a546208cb3053e0a447454cb59346297c0bb8a08852b0a5465a8ef505363b7a65ac29305423b9214ace611cc60a547344cb398823a1414c8e9298830a8c14e82971f9d2fc63489398822f00bc08b4b5b8d921b3c1634b5185c6340258fc07521ce2bd605587c90fed2ac69898c9107e92a6e3379117247529d6267916694df16ac2f54a6d8a1a4344012806707e92966085928890ff02fc248931a90a719cc35f483f80964b8a417c131016e05a240bc06f0a1a15441c7856f092a488c1fa811d010e434208bc117105e0e323ebc0fd02251f560dc81c31e511f163e287d51cd60a4c77347d5853a0a4474647c59dee3a5414b8fd08f2b384c1e48fee8f0f16d48ee42b1856240f2381c5a90df5145634a869b2069005e19a878706f20d4c1a783430fae1f5488388d905e60bd42678515002e01bc047850d011602143e295210252202c09f870301b612b408080f922de117c3428817063a14ac39a86fd107e4a140cf85ad0f2a2db46228cb319522b045f38cc5025655523cad29d29ea1e5483d8327198d20fea608212902f077c187935f0826205c28f855710564a2c99d48179b0a14ec37e8d808f0f1f5c19a88d905ea145400b806f011e14341ba912b062a0774405808b26be0824a90904f0f0e52dc18c916f0e761eaa405c009002a04a499647d791b20bd428a8017011643243e247d58faa0dd419a910711b20bcc17a84cf0a2a005c037808f17da30646058c112a962c44383812b0fae305c614889d102a4584a4b8bc32992075c607831508ca09dc16981a328e6095c32991aa8faf1ea43e2954d18351f5619a910705e60bd4267801706f22fb460c954b16220d0c1a783530abe04ac5e18c1d292e43a4460806f0a1a22ac43f8499182d1f4e23288528fa31194a0e47c580de14349968149025a50da381c1b329ce1c0a3cacd9b1c223e740e481bd1ffa3ccc94581b28e4f52b485e44cf8a2a2364267812d026250da391c53d0a7e150c54e44cf8116133a381c1930366171c1fc44cf85e60bd400b806f011e143426787030e4651fc942863707f2139c0c994c08e471c8c38184cf0aee01bc047850d002e54840a4810b05e60bd40948015003612b408090f508261c9c24c916f0d7a54ac1fb80db049a0ddc85c82128e4f023c39387c50fa61f4423c87948fa31f4454e90f714b11f463be853f0bb61f423e9ca7715462abc50d83490e1a14fc20084790caa52523e2c7270fa61d042ab87c50ac61f523e9c7d3159e219456647d38e4e1f144328ab12ad229e2393cac714c229d4550927d156d1c8e03780170a1a052417a84cf0aee1c0c09490f5011e548400d84130aea0bcc00a81b3020212b439385630fa620aca6287230aae1f5639d853a8fa715d417982f50a1a05240948015036612b4942863729811c9e267857505e60bd4037850d0292005c09480150366150c381810b0e4e05d441590b907ee117c24c87d10bb62d8c87b8b128e4f133c2ba82f305ea01bc2868149002e04a400a81b30202150c3818579207a023ca9087d3013e45bc0ba8b7916a62d745b9840110564d9c9af820b0e4e0c723e9c06f0a1a54840ba82f50a1a2d4c5ae8b650802118c4158d5b2ae2219c1d392268e070bd4179806f0a1a052426785790aee15d404780172a4216b42d385a90b5604a400a801b0366104c66b870307b61e1c07c47d1954a2fc455290f718811f1655e8acf0c1a299a3cac46f15351e1e88383350fa11c0e2868149020212b42ea810b05e60bd41fa845f09f21c0c98e87230aae14ec3ca87870e4e4b241bc83210f8a150c0ba8aa5162a2ddc4058b648f8b1f145318acd10162ae23e2ca6d0a7e2a92391c33f0f4a1dca267c2f500de14340a48017011e4a440cf84cf07620fe42e38129095a335c94544cf866a0bd426788d90a2a01bc2868149002e04a4080810320d1133e17a806f011e14340a480170252006c256810105e600540d9819f2a42236428a8209099e12648b7913109da1c8c2ab87c506ea4b243e8d2f901b51f1635f860308a2143a391c7a90d7e0de4301825510ca1a2228ac01700de023c286857d0b0a003c01090b705ea145409481488a2b01bc28684f525ae55642f340178e461454037801705ea441c3e2890f02ea238a3e2c3350b1e062c0c3857d042618ec37d81870312063441586b321dd1c8e28a916f013e005c47d82f312a61c8c88389268e47062c0c6814b02560cd418a835306860d3c4cb8167127e4a8c43c4515802e061c0c485850afa133e037843f8bce20aa00bc8d900de)) (q (ReplayFast.packedGroup 6 0x44011801f0032407c2b986db20724d744788469239f0bcc93d870711cd40e646584cea027133c7568951a02625c24a2c4990bd5244e05989c0899f133c883891312e1211e42388c12375244e2679107122524be28c910a924b0aa441542c59c460b142624913899e244c8a58565025e142c3f7943a9243154c491491391ea24b48a58921130216342bd86f90f5e244c27285890b0625a44be86db28321a2449e865d2071248648984e522960554496850511ea0e0425493df12c223bc4b4898129261c14434906322b225148af89512b1624f41b1816a9227452c2b287ef2b65233e46790749223473c467c4f72209133e4908931099e24bc432891c899f23d449484cf119e008c0088019003e56f4489892d0a0a15042ac886b10c655dc488870706fa13ec92c86d51249233e2388469119e4e5448f492191ea24a426795bd125a008c0088019003e244c383891d124224bc28282f5122222ec46d49218046004400c801f12261ea496589212b1649fc48655bd85e62472addc53d0dc649ea267c4cf11ea24a4495846f125a176cade89310e0a56eaadec92b0bb60044011801f0032074448987072b77236c2a18aa4899f133c46d492595d22492267c92d099e1ed447a8929125611bc28285430ab221ac43182f3125624a428280110046007c00c8c291225133e47a8929125611bc49685050a8615644338ce122c2259448e8865126246ec48f935d099e4d22adcc28d22554d9604f8f3a8eff219c88484d5813e544a268c53f08024d9426a877f10ce13442ac53678a7e10043949366a703441c47751c58e1a19548e2492da70224b48838978a7034e044c855b789623a42962c155258953b6286837d06fe53b41f949878db6261aadac17913593d6636d90389d8b3da47ac81f71d893afe7b18f5303ee3afa8fbd31723ee4812ad9c12f287556c605e9288ab5f3db47cf81ef2009407e2a8901eab5b12a41bf850b198156ae2858553098956a612980d4a0cb13f483251a19d5a24a24b2c8cb1252233c0bc88da92471cd449148f591ea25924c2c50b0989248e2b28155234123d647a898502ea441c4914ae98a162ba2ad3c5310a5613e2ad2c51f0a424a2a8bbc50322ed568e2fe938497b731bc32c8bdaab4305e44fa559f8aa6388aacec337066a1932a30c63728c120a641487f8857f010415f8198ab3737d46e2c0e31b89290e5208a43070a291aaccc5071175565e6e981bd1d5156562ed846f1549564e2aa88ecab234dbc92dc3a924b5563e23786551e6556363f782f6ab170d1c26c5303817e3cea5dfc70d0e0e2efa8ddc3a908d6195498191baab13033c458531b82224c6aac3c6851f914c6e2a4931a977714dc21b4ae9824a132251bd58515d228dc5dd5585a20e049aac1c12f2831560628086db2a4555fe3868784aaeb4c2494947b7a1661eda18bc317063d498e2aa9262aae705cc4e842b18d9a0ac2ab4c5250c110d561aa93b685830b0499f52378d8648dc360459980ee40ea015c02b0b3108b678f8e43045a3d32ab1c2dd278555660a1907d07f11cae2a8872aa4ff0cdc93f4a75893229d251bc175146d55560d793c30b9e1e7aaa7c145027e13e2aa6c17313594c962c085eaa31704442a4932496fb154c3978b7c974b2e94234918a974b2ea42318ba4aa93169c3548648aa130bf417f90d6a99f533c06b50e3807e438a57ac5ab23b9075603a823508762bd40ea54f589f20b8ca7754e78a16388a1c5c02f0715535e3b594a90c9d53464d186dd1369521e2c3864e9dbf18ec76f540ba11e132295cd487281547963d4833f2571474e8f2853923a553268cf84f8a35319748d44f339e66356aa60c70d292952ee28287050a3214448c354ab8e0a52523c0c6db0e0a1e02a4dcd630e8a35eaa24c04b0066512294fc54f06524a7aa4ad36f0cba219c8b08ce1238b47149ff548d8aaa191476f5487909a45849024fcfa20a0d9c39d84f71f9e05b2a09c1550a754ad633e92b528253d7e00980949887154c29d4c2f862a0c6c0ab8ca2964f2c9c8838c2e964f310c7af8b26a8d313cc1fa531388564c4a80cc5ad2031518e2db94d08b331664a31541d82aa1cec1b3831aa803500475581c10dc150060c781c70dc14e963828aa4a6fb06bc9e19508a677169c32353338aa20e3c21b532b86de033c3d085350a72117427a8170a6371c1495552cf8a8e1b6c3f2424184ce0902963c0c304964b22955c6e329c54a8e03c8094929b49f44a65299831a062c18f5289825e05a2942c12704da09bc4f74cd1a4fa2c524a6ccd1162d251e4a3894c8103020406a527da4fa2ddc3728b64a4fb1b743718b6699a31b6c5874cc18ac64df2449c13111252fde2ba95629337528c8d8498997ee321c63a86e517f525364c4894d0dca266a609c1890316096a5f1c6db0dba2c3a5e2cc1319a2307c3728cc097832f045e28be283c304b40f046df8e0a1b7a93cc4830bb23ec2934c5c320de17b291dd23b25364a647a6523b9d9a3bc40f78eb8a32b46544ea5227a95640ca8e8d4bd1e6920ce0188833071146ae39794d6a32b05cc5245185869a40f287ac06700da4326012904f290d41ee3329212a02f018c037814124490276a5e82e101393bfe80b8f070b3a3bfa80bc5a50b3e405a32fc2230cbd3cee097918289ab45846708a2709aa1dfa4fcc7050e35) (q (ReplayFast.packedGroup 6 0x7ac0f78f129e973d2c76750d9801a041c86c55d39cba07bc7334fa383f23a827b7d28b0bd53d3e00d800d01253d2e7d181f31e9d3bee0058f4a9d773aec77d81eb1edd3aee0f78eba9ceb00dc0cc4e6f83e639fa72ece751cde07e472e55d186a6179c85487132429573e2d685e68cf719ec3899402ab9b474c129816e8e6f1cdc36487a0ab9709ec9db48978b02225a958c31525620c6aae4c7351987155466155c78af2067aae2c03b269e413cae153018a1a2e8288dc7050a0a49ec289911a908f1c149808846ab871cec18f415983ce51440ac853aab83040419d8128a7fb40fc0134171a7fa05c2064c13b06d20322486c367121903d6126804b089603d4ae053998d1a4e62ae0c07f01a94f1e2ba93c6aacb559459755bf8ac6158434255bd8c8a00d2ad4c55111d9558e3bb855501294b86011868325c219fa974cc911c251ce639b87391c324ba2aafc189031609626f7c7370e7237bc97454a582f22722487c175121d4e860b989da9fcb05e44de4cfd99fa377a7b8c17516752e7e097882f173d39a60bb89a49c0f2264a4b4d5f922628326aed01506ee3f926abc179139535562d585a91c45354e0ba8c7e9aa313cc3cf4d4d801a01c267eccfd1e59352e89281489a8f142c875427d84fa3cd269acf1f04763e6a687c1c11f2d33f60e38ea899db3cac7c881b7037e06f47748fe12a82381a66cc363019130265128a39069228124fbc7451b6520c619c81268fd317dc2d7875d0c911f9e22586b11cd11f5e16e824f27791f3e2e68251036915c610e93a0806300c468782b30ae11ef634594a48b4b14cc2d245718a6615c40188d0f0b4b14c47b845718a6614c425584ad06360c7416b828c832b129c27384dd07f20fec21591f882ff12c460a411985e21bfa018c0311aaa07146a34035807251fa018ccd91a6a07a425393751aa200c42d2803502fe33f408c84a91aba0a8c0ca87e9106215c41c58415077a0a7c95f44a9856e357a0bfc14319b104666a68cd9094e4dd46a885a5006234d40f4829d032a1f9c3e7815b0fae04646a584b11aba0ab46af403599b234d404780f71aa600d41088d4d02fe050c67e417f82fe336425393751aa216940188d3503d212ac14e815b032a1ef43f4874110620e3437c8d5c871b12c42b8838b08ea2ad201accd9094e4dd46a885a5006234d40f4818f1aae084c20b803519fa0e3414782b7032a35743f488310ae10e3666c84a726ea35446af8c091ab905fe66c8d35095212b42be95570b5235742d38d5719b2129c9ba8d510b4a00c469a81e913ee0fbc14f814319fa05fc25887e910620e3420a92be93ef15f466c89f729e233b24fbccd9094e4dd46a885a70b52148429784371aae354c20b80e51aba355c66c8531094e14844d684b119fa00d46a687790e8a27da66ccd470386336201ac4a7095a0ad401a55498956129c37f523586c60c7a6afc4ab094e250269acd471abe07e46ab81c5036e070c6aa8d3519b206242e38d01276e53c491a82dd04b9357e6af8d46aa670ad4a8a4d5faa66357c1bb8126aa6754cc0e28d54aa6754cc0db8d34aa6714cc29881c319b2340416e831aa46b12ac25485a72469545601d9532a9e300cc25484ad00ee557a26fc4dd09bd48ce84d94631c45434e2ba85770d01006600c801f01a11e5e279879708a9338e389870f28c1113e2b084e7089e14ea4a0c5a90dfd0c3e1de9228861b0c3c186493d8e22434a486c155246523862a0850519c646f2330c6db0cc1234649e88d1121a25040ba88e091a3234446cc8d9004523464a088d102f22382a5bc191182d1ef63de81949bc301dc079844b00a656a258fc4f71bc108d611a8b1e8e5b155439650658a7e41920e9c1ef03a54c4e1289562a48f17dcaa4507b81e64c4a2d0c40f20f50e2e2d0838a8e071b2438151398702491a39ec73d2271443e887802288a314bc228545b806e53129a1c20f2685020e0419514a8a3020ca2853aba756008a9f1d3e30045513612390b10afe4e12410cc1310411cb69f1872c896b140425a540b866e52da9f4c35d28991576285855c873315441cc53478a96516a5c6c501171941de2aa9076a48f491c01151398e2244e21aac5c706aa3402995c12f26c64baa978c175183949fe0199216a3fb1cf48fe5273806601ec9f442c18582502a932d02f1e26071c715525980820ae40cc42cf807e1b9c21992f12451094e12982ce83a7086c03a81d2a45b0a5c14d8f16873715441cd4f3da45a3f2a755ceab1e7a3b4c0df8f049e7b06ec0db8fb09d573cf479181c51d553a8e7518e6aa39f14340368148a0730a8c7e5501386ee3c4a5cac1a514a5261e59e8983966a1b6c59d48f58af22e5246cc351017e4b62465c7a324c91e7633e932a899f1cbc3d1879c8047133c01188cb11b123ce05988d491b305d44b848cb899e008c809892d11960bd40ba89951332252c2a787290dba0c9c3a588af19c2448417989549197008c267817524e6008c267817511e61e9c8098995119624b414786dd064e53c42c1857b06ee23642f393471ff923ce8098023099e05d44ca88cb125a160c2bd82f529e2252c46c86dd0bd6260c2ef903291cb150ca554573930e2652011c8fd202623bc481802311e6152c47a892d08c6473c1be86d50dba1b6c4728ae911f1008e80988ef120623f42a0892d11ea) (ReplayFast.packedGroup 6 0x2af465d8865220e2d8457095fd17c232fc0a5870524ae230446288630eb60bcc61f812b02ce440404f80a7192e41746574ae1869e219465f8337220e2d84a388bb506460bcc61f834904de3e4255ec415016232ec20a80b1157a2f8455a82f5182232f41938cb9220e2d8494e86fd05e630fc1a28d5d0a8a0d4c5da87ab066a402255ec41501622ad465d834f05ea304465e83271972441c5b0929d0dfa0bcc61f8d5d069232fc39d8545176a0cd40eb926d062a055c14685db11ea3ff22a2d0730a891e6e6f7879a955355345b04a47964648045a04a2f82e62d824b4d2c9018605ba47cc175166923de2c58024816302c454180b1153a25a447b82f314e123de5419107142a2d3455c850511ee2adc47c8abd10ca4a0c55d8aa90a8211bcabd48f991ee2adc8838a15069e0d24606834f157251c451782f514ba176c13781911f42066c76748f7a20e285455c87070a0a23dc47c92432596445455e8abb15520d242a091210e5223048c3886308d255dc5478a5d00de45b404692a925cd25a654182f31506441c50a8b4d14e2291c8838a15068a25a455b8ae1157a21941a98c0d85ea2aec2a08ab90e0e297437e86dd0e3635745478325002e28ba570cab912d22adc282960f148d25a654182f3220e28545238a71068a25a455e83530e761e9ca35866f1552029c72b8c0d05ea385a4b4d107142a4b2c55d91211182218c55c85052aee0bd452e40b195c205d44b480b09d6318a47584969ab062cd2058c0b10fde2cd2058c2f7255230ac5e88b3518ea0554383960d025e25a44b3854302f205a44d680b7016202fc0128c65024252548898c50ac2307cc7e255c9867a5722b06d14b18f1578e02a80daa3cf4fcc7ab4ae1953a0bcc5704be38ca651ca57cc45d00452b868838ae102ea2c8c5b28b6910ca2d9c57c924316c60bd438385050a862c3c5f183272bc64b0a57cc2f5220e2be44328b6706a62c8c5b287070a0a150c58786fd17c60c9c9618d5d23ce2d8caf1c6152c19479e39d83530f4e3f2c10f937d1e914666204867d23ce500a570d10702ea2c8c8838b650a0a2b845b388bb05ea578a570d10725962d8c19b8b652c222be41a7947115c20bd458785db04de06441919198ac231414b07c8ab2acf559c460560d95c205e404789acac0b19748de55a58cba544aa38c3370c8a572495b81d720fe084a8bec08722f9329627a816e98bf0bbcada4b4d82ee26b254eca9d18be32940ba910716994c060379300a82751c446250b1849e42c2227c44f21360b1294dc7b704f61c6291dc2e305c21eda919c309060e020c29d444fa61248cca4094f281030154273853b089e02027c6c18b031a0d3c18a46d18aca0a3499e86d128253b5e146829482c719ac0b14bbf807a135a5d8c03301f12e2696884092c0d2e16afd932097031cd486687cf8a4e0c72177cbb10f520cdc1bc8ed70f9e1ad41778cfb05e648ecb0686330bd618ec17a93231f1a0d0c7ab8cd7170a2e248778b8097633b5c3e7960d0c6617ac2c0863b1f1a0bcc17a9604970b18cc31d87690eae4a6c94b4b839f963c5c0e18e2c85df1f3c19b960d1dae18cc2f585c50b022b647c687a905ea01a40a18141028e5694ad3937105dd2e065c38b8517062e0423a853f1757177c5c8c70715492e265d88b8917222eac5dc853f21de441c281847504ee2b9c2ac812b10ce205416882cd177e0694a238ad28f9f3b5c31d83370f520bd499187ce9d8f07b476352d39cbe0a8476d48a18a16050c450529b8a1649be25392ed2a753afe75f929b03e249ba94dd29b1dd9482e36487189daf1ea417a83370ee642bc3d48ed7066e1f3e17987cea02f051c80b4ed78f520cdc3b9960d05ea494c2f58ed7252d3e36b0687a9092e482c31c8ba725a534b603d80269a2f0a8c7c64cf799ee345c14d8d2c9a33346467c829b1a5d4c962bc9324a5a715542f58a6f0b524b4ab06d2cb002e463ab05c1f11ea158260d996078012004c04d4f459bea07c46f447cfac0e3d147df81bb038e3ca43e78e029e8b07140e181b71c521f3c7a256079e1e3b740e481bf1bb63acc3e7c0f7009a0de43e786c0ac0b57ec1464f699ed208a471f55ed863a14dcaf6904eac071cd418e550f870257b2a3ec7c9100d4a6e75f81ed1da549be7b181eb1f2948ee2e38d01246203e27abd47d1eae543c7cf4f57a4de07b476e445586fe0e0422a80229daf154c78d4ec3a4763d5c76b81ed03f63b0a76bced703ea3ad27abd23b253607f47ab480985062022b00c66d0bc21b02afcc07b2bf14fc639a82850dda2d6c3694f1b866e4fc278cc07b1d152eb6aff86be974f1afc2e086c28e63154c39886eb0ee92e965d28bb3175a11d45d34ea59d4a3a9c0f68ea88beb17d478d81eb1e3d17d60fb81f11e31075602485f503a957b61bf95ed004557fe33980231b1957f65f0834b197d4f8600e93e0abf7006c006809aaba7574c72f55f98066026aafbc2211e35310e2538c42abeb070c7df55f39eba07e47c155f1832257be76495d51db957b62488456abd700540048128abd3030c09c4f4b8a1655d275dcebb1e95579e2479166abcb11dc1c2841aabc72c3c0ba8c10a5e34bc458c55e1961605d460555df8d761264a144d37806649fc69b55dd8a0a1562aedc40926f155d62a9904d2aea567aaecc5530995575eaba8e22abab)))) (q (q (ReplayFast.packedGroup 6 0x22ec36284d3115e205467082d3237a068c5f1562bab062cda669c6e50dc6334ab14c6e50d8b153c3625623ac46589e17996258fde2cdab11d623220e2c445b78b7115f62c942a7834723f622fc40f86c50dba2db2b11cc7f17a62fe46168c810a9e0d1c8fd88bf103e1b1436e8c7cac331b743f25567aa82384a3f2c54f0fc905c62b2817084fb401c13e8e54a80f1c14ab39256a3ff18eca03961896832d0433d8555208e47fca8393f12a3958867c782971db955b6037956cac3f12c4538561da92e3122b0dc5550c72498c42192070ef1586619e863b20a5585e2ef9188aa1f008c05f950f221d0a0608d8281218533660aa8cd8a863176c26049158c7a2452061c0c30add4ce600e9338a45702642a8922a906b14042ef838508c220d2153c2a7218542fe25390bf286213e2b0ac5512275584e6aa85e6ac1b069416651bb88d617648dd44cf86ce133aafec8f52639555e08594e2aa6b555c07c48558a021b6c42a540586864522955c54902224aaa8ddc6550d4a222c8b08ce1237533462ec8fbe8cbf231c18d44d188c613422dfc5bf0cbd25364a68cd0a3031154a024d359a6a46029f8c73f2a694e6619d93f0a52f15d494b42c18b2e4e6215fc2bf05811e062808780963f13ac58f4d3586fe34d25dac73b176934b61038d2ca4ff03c493f47e98d561fa2541c60915050e6e285839a8b4312342d044518a521142334c6690cc619bc01185929097118442550f5a25243d24e1cda91385470e89491c2ab03151cac05559828a55620f0c4f103c10e96a8a83a4a3ef140c8fb54d78b5e535aa00c05d28014b1e0c592c6abd30adc89d51bf8e2e46faadad0d107f5562ea8f904eaaf71b346a3554da07e551a161c56f05863892a9bc6ab042536368338d8d2a6d46fe2798711237d548e8cf92989f9f05547e755218506430aa44cd550bc9388e3ae8e22a8f30474828496982660da44b454718c7246d624991b52665519e8618d4a8ccb171c66b440f8cca077c20744118ac21c5c20851b5881a15bc1c78493023a29b2671c66f09221e6467186bea23b10048da4d4b825e22e46a54d358af6163469a4b7d8f462df239cc739223911361db844ca80f0cf40eb8b4ca71b480ca7d52b38046124422a48bd917a4102465c1d7119546d623091b48737048c1cd51a3862a4acc18d50e58d42468c446851921c94a9e124868884831974120529982aa0d8c94c8cd8a4a342845914889a0ce2222061c11d0246030a912c397099142962539579214923de09788b90aca055439a9303105e14ec47b8412a3eb0474a135171964e06945f25085872a13227fed09f0c913cfe01192e690e715544394f33817250da70cc47522e134d6aff838124a2008a690c65d1e6532fe62481a517d532f635691f49973108c04c4caf89f209ec79f40cf819e2e6a64bc7c90151215642a84b698eb0cf49534c738dca332a62fc66f2281190e321938c96831bb4a0348cba91251ca267c8cb1682133a465c73b11952f861b7879d2592008caf4479d86de1e740678be0953b170498390a88f3f1e7c54e87a0987f390c8428f4c982334d47214be189ee05ba5dac36702aa0c7a5b4c4eb207d0906052824096cf108c216853a96cb2efc1094b63802a04b49124b4da15e084a5a0c66f00451a0e2c08682964719f40118e18961f14cc0b446838b0e1a0a570c0bf1a4122b605f88ac957b17743524abb8cb24ffa0a9c15301960092465c33b119529c6538860918e529c63048a7118e92ae60d2915b18512ade05b805a953b1cbc3da4a718c122a7463c8c710162141498b886719c229c40ba8bd1166a22ac3f78c2a94e3560c5384a9d8c1231c48a588f8951f0d9c96c4a718c1223e46384a478c1223e2517c08d209d18265178609220e2852304ca2f148e2ad453882ef1699103e207860894e328bc55b8ab5157a2a7423c853f157214142ac886b10c60bcc6148a70948f28bc5478a4713592a3e5178ae1156a2aec55e8a9d157229d4547847526da21ac43182f31ff92b865178abb157a2a7455b8ab905e60bd45388a5d0e0e1b7433b8ab4948f05dc55a4a2f945e2c3c62f8a2f2b6a441c57082f3145e2d945b38b0f157a2a7453a8b4108ea4db44358863148d2c3e5179107161e21945708b69157a2d8c54e854d05e62c8c5b2870d08f2176c5524b618a1a01bca904b0f945e441c55e8a9d0a9a0bd41798ae116c62d9c5878b230c260c9c5b38b65129a1414a914ae182ea28ba554c5d5260128be8838a2f15c20bbc5544ae195c228be8838a2f197a219465f910716c20bcc61f83490256052c65c8abd153a0bd46088cbb176a2f843ee9467195d2ed665d8865197e1c348838b61069204ac19b834f28e22ed495b801704ee325c1688899240151c613783231f21519e386910716c20d2409588ab11822314431875b2202059c64b809f00de123c07c530fa61e084a941c07701f132f655e8a9d05ea32e465e8cbb108230428c3c49128f141ce2ed8b90945f26b40bc8a2e9ffb48045384fa18a6a14dc9364f5f80123d7a72bc70d2b1537be29a85370631303629185350ee91a8e112823d0d452af620a80b1156a2af49658ae185ea32ec65e8c11064e153c8838b61253a1bf41798c3f15c22f841a28d5d06a632fca3386c495c30d3c9218d5d069232fa55ec41501622ad465c82f51822) (q (ReplayFast.packedGroup 6 0x4bb4012807b1a2910862a991070e6a0cdc177839b0d8a1fec89488170bda20441a4842112aa2c9c61b899704de46ec61e48119dd23e342ed94b68ff70dd47ab8cfb0eed1b161cd84a7124e24a45b58817107609bc5a191bb16b10afe42382f303fe211c1cc82d303d2441c36288550c120afc40887fb12a6264c85a898e93270d246238c45117621042838b27231e30da4a9c50b03d2254c64f85250a4e4134851933f26be15e4a8284c892a70dd477b8f9f1eae07e467d900490230afc1cc884703fe441c362895310aa182416981e90aa2205c64f88111326263e0c88ee89023154425381e9069e0dd47ab8da310210afe1cc8847220e1b1442a86090a160b4c0f482bf05a6211c1cc91070d8a263c1b987fb03d20ddc61c8349188e311436e861b03223c5ca6b8f1298733dcc69683011fa527f62bc9486931f0e6442381ff220e1b144a988550c12129c16981e90aa2205c64f837306ee263c4c9c349188e3114acc8c36931f3bf47d38da91ee607e4184830721ae40424a9c953131e4ccc4c948558a92044442a870d25560d2466596290fc647ea42acc4710aa3112408d45106191fee6558c39266632a2362c1ff07320b4c0f48b6f16da204436e88bb0d8a141c4578b4319c2463caf38cef237907fe0ff82f3108d07fe3fd93a10ff607fc423839905a607a404c833703d21554965817313fa278438292ab0692182464f961d03220d3c77447fb85a61fec5a7c1e901311fee4238d4705a60e6442381ff0aaa07a46678b6d0e0a4aac30483370e6a142c64f81911a3a48aa0ffc847073207fc3fd88b782e627fa3fdc17313fa276c89e961883ff211c0ff910716dd07fe1cc872905a63a8466789c516222d3c30d929f116e1fec0c8826d03fd3a8642383991d4227f44ed89ff2c323e8489ec34905e627827d0cea113b620444ff4ea1908e3a84883817316dd3a860b988471022351e8838b109023211c1cc82d3199e2db438292ab10221822667d107108d20465b686dd11761b1428388b5168620442b7810b195b06441524c9f8a162dfe82695d694df0d1c8fd4847ab1a2cdc42380b318f9265e245840901824c7c41d4847ab1a270241dc48b0812554447646f7a27a1e12374d62b166d15165c28ea0889f040c990441d96762ccc597884716710e662278c1d190233341cc860922b2418c44f8b8d0dd10e6616983990a8a05cc5008c8103d2142c2a995750dee32b42a68337199232b430b8c1d03d229bc179806f2446372c04d807900f647cc65b84650802107441d916125762fac1a792b08def07a42859575132e307440b8a6f06ee33346648c9f0bb217b437b4a6f999a332464f85d90bda064477746e985e631222a2cc8105de3e821cccccd183a32040a58ccf0a9e05cc50083990c120444ab59158873330746668ccf0dba0b4c1cc854519910e6660e8ccd199e1b7416981e9073232b48c79485193e22d44319542873332042858c1d199a333c36e854f132e0b4c0f488170aa20e6c24b8c9f2a86227c374881f02ba1d24085860b1a8e13141cc858114de06442ef8eef06ee1b0a27fc39b2369113e640910716e10b4eb1682d3089e2ef41798bb90e0a2e1c5c78349255658643048a370a16154c19b817313a20bbc5db85db103a3e345bf9613069e171c676444fac5a113c169833505e61824b118c19188a33341a4817313fa005c64d84ff249a332c1778cc50bda17747c65623a4ee4aac60e8bed06921e040b98c1b13b60bbc00b8c170bb617b47c6553782e627f27f0c17313c13e367f083751ffd21661348f96889f58b416982f310b205cca9b8f8d0aa61cd48f2844f188a4b065f38d8b903a3312227cf8d0842154c39a91e5066a113cb0e89e0889f154c8f2850b094e005c2f6844f06ea362c7f094bd0bb645c4795444f8aa6142c25392c11b463ffc450844f297a3732b0ec9fb103a2752a9bc859066a58741a781d706f24bec18a87ab22020ac481e94e70b0242e4a9b88caac3b05cc210961d183630645f689db233a005c4609153180158762108173029658746658c450a9e04ac3869121117e2304374881f21d21b14b11815cac3b1084382961913fe311c5f48017193a55ee8a18899232d3e3639a8335069e075c7c696250b1a468a880c50b2af5216617988590aa61cd48f28cc9199a26644cb92772c4a2fac0b98a01002e327c880889d102a5872b12c7350aa6142c19a962490b30bcc42c4fa182e6280242ccc1d199a333c36e854f066a157c6249277025605cc5008017193e141c27d889d113e205440f874b0a2e21641d48cb72c5e0d3c7d08379230e1eaab17d61d17d555eeabd9040903b1c34455881d228558b6169962b922631f2b11c29b05a1244e0af8912aa9b129caa6533386925862986d30d0cae19545e7530d98d219745ea4ae388124cca43cc34719d9197e833865e867f2304874887885a70b4c986910715c62dc41798b6d0e0a0cfc4948b11124e2c9495586090e6a142c2a991e516d6588c57d962583ae0d3c95b905924d6468c2bc86cf0dd65724820959f0246562c459562396da2ae61a388ab1182218c8748ab8a61b563459b415382a604749b844678cba119c052930c85a70b4c5f1c127220e2b8a269c56f00e10b4eb1182d305e65894169c1d72c560d3c19a831504ee441c5888b6f16e22c945b6870d0dba) (ReplayFast.packedGroup 6 0x3cd410b81e9200a401c34880991fee1afc47d40999f3e401c3488f6d0056013c20a83ef04fa10ac891908b1fde3954525859d21ce194404c45e9809a17a42e38d01276e01c41ef83f1026613e42f387111759167e77b8f9f0b3e1e1a47dc0ef136120461de80708b3f3e7c77b877b200a3e7c4088ff70d3a3bdc0fc859f0056013c20a85c7276e23ec12982491caa3db44c9c5f32106074a47dc02b276e40147cf88111fee1a7477b81f90d7e21ec1238213146521ee8038ff7009e211672a8cf3156520467cf8ef700561e1c77b8f9f0bd21dee0db8f348bd3013413e402b8bd24d0c01540ed84a24b82055c42f009d00ae2f48f9f005607a43bd8e12805740147cf802b1fee1a740558a330d864f6c2f440ab9f3e384c0158ff701da401434e85e9009e023c10189b11eda1afc40880ab1ca920467098f9f04a61e560de8f34805740142f48e131f3e00ac3bdd3db015100ae027842b1fde16742f48e131f3e10541018f6d0be61e547ff869b0ef600aa3cac5e9009e3e7c7098569200e16b435790a88ad310ac7f7859d082a2fc443d887d212a42440158fff27b6080c7b6821d0ad117c60e18e1281331a2c357861f0be2401a027c099009d044e10793cc809f3e7c77b87871f3e3bdc0898795009e01bc089404f8226013c2d38da11b461f360a381411edd044e2f48099a686013a039ca2b08c628b2032c6af00c9013e8028f9f00e6324472a804f01ba03dc7fb869d01323bdc9af8f6d2b5e02ae0e9821b212a200413a40999fee3e7c80281c5036e3ffc79a9361009a171c0d8938b1fde54a416e84171fce0594508404f80e6324472a80331f3e40140278099012a01ec03e8f6d0426086c15f8ff710221a744d489a11362118ca8d89aa80e73e7c7098073015307247ff4073a00a3e7c70985e926be3db4ad7803d00e602a42d681bd09ae3cd414782a929a63f4474a80fd005202ac72a81d30fe61f3408940ab84a640147cf8ff70d3a013c80386bf043a2a84525846301822ab2054c0dd01e6395402381d300ea086c3fb90950f92200405481651fce09d40e481bd0d223ffc79a900704a24f4a039c04f012a01cc03b8e5501c2011c0e9821b13521fdc84a87c9100202ac21c84631fee127c34582748f2b36846d1879507be0fc40db8f3516a220a60a084f88f2b00cc0db8071009a3cd23c3c1c51ffd17a677b8e1303863e7a2dfc2e309f10e261c4802f1d290afe0198da11b4603dca458f6d057e3ffc0df8f35009a12760a0807107ba0fb4a7a42bf8be603dc1f7827d09461274891804d0d161abc21c8e551e6a401c0e988290b7d09f601980f7277501962e085e8809f264c47e8a9f11f63e7c13e804f057e019403580f1209e1e1c9a18ef7038a06dc7ff8f350bc2178c3548d0110424eda3c3c4991fee4014a95841726c23fba15fcf9f1c260afc1e3d34303863bda15fce1304fa264c02784991fee3e7c54f90052a561afc20b8fef038606f401f83e707ae3bdc79a957126be4c4c1548314809f09f447d8a9f11fa264c54883c701ee03c40198ff7286a058c15f92291fde0f0c7ff85a70d52419c4389181009e57ec1049461051657b215fcff7200a1b0c20b82be878f2a4413e8e13148a3fdc1e386b51ffe1e543a1c5b123b90f1e7098f9f200a1d0c1e38a312b5e07e49af8ef68e87401454f899304fa2a447098a451fee124455584011ffe1aec3ca83c90ca647743c392051fb640244228ac30e8651b21e3c99301162a4413e8a451fee124455583a901e639547cf8a9f1b3e2bd43578fef200e0e141e38229156a2924610905b17364be45628a73142e136c2858ac3298a567a522c3cb078a3ffc15fcaf51fdd09f67cf8993157e291413e8ff70d3a1a7c34b90051ffe437c803427d9f3e123c079827d057e3952522cabf1f3e2a7c4c98a9108ee3fdc079849b1caa291415fcb9b142e05947f3834f01662b0213ecaab157e292415f865903a22a14803827d28ba3db42e4906c948b292410d8229150a3db45229006956710ec5564a458896395411082251e6a3f9c2e6835304f1285661681a517a5265e96789ac932726bc7cf899301d24ba24c9cf9f135e038c72a498fa9962a324aac0a51501254e3ca8ffe9253323c649847719410afe4948685200e254c32b82be92a732dc32c8bea925332c46648685200e19745f2481181ce03b440840a3837e06dc0de8fff2ace3bda050c0a11356029c4d040a18142028c52249279422283c1c28a14916b2b2c5288659156521565538385153109f610b821b043a09f2423ca890db62a0a409c54b27d520469748e548ff715e42c386488feb574c72e81eb1cdd1b166a18b3082bb1524a5788570fea1f6445a815d0a36542a210c1e9238d0e66abc8ffc85a706f475942bf8caa2f7a0ffc84705e61b1415f8847220e2c440ff839905a62fb421082ef182e0d241378f9106ea3e7a362c847220e0cdc179842187320afc60d87291622052c0ff82d317da04ac1a49121117e2304462881f10c61d6c4f58167182e027c8b78c012402306215fc1ff108e0e6416982bf05e60cdc0f491070842063c7a586090222204c5b68c4506921b145f3834f24b23a3a362c2ef1b15108619b82ef0842182498d86c488430cdc17784210d8b33140c8826f1d99108628585530e6a0cdc0f4842126924f84b0395fb24de))) (q (ReplayFast.packedGroup 6 0x4892456c0bf194a22b267ec46508024d1a677c0c1256933ae11282311eb9333e284908499931544aa943cf8cde35441e74cb78e0e4aaa658ce311c960a5c71b4cab8e0e156e095855a994f0d94982498f931e2a1a650d19d23f630c264cc11b284d107620e8b3e99274b9ca9a4bdb874e10f257ccb3b15f22cd2119d30d17b501fe03f824704651f8e3f193ea8733129c1cc4c8f82ae0c7a646c81f107d318e69d92d88ab7156ca9f4af9ab022c6a409c61310252a7e1b295c2932f0d245cc494586962e62494c99713e520fe2a3950a8f2b151c36d8501225902a623c89e680033e7c70980a90f2a433c00047959c261e547cf43c79c2600041e38f9e90430ef42f54805801a00ec76b45f195f217c23e3c5750f8d16fe17085be8f8f15fc3274117822e11d42318c4e88c303c441f42e785ce32646538461196119467b08e7109623daa2f8cff11c160f247f4459d991a24a22b8c28b063115a62fe818b222e1e621f8c25f27e50e26a58912a86ab18e431d87ca858301ec88f411798a611846334061851a580a015ca9f05823c7a000c061000200ac08b820300f64f642bb859e822f045c1248820822f080c8028f9f200e1a441aa944d024e4a1472a811704c23ffc5ea81c926be384c70e838918d210ec7fb4355a00a3e7c35d81170406049a030c0010056018477b8f9f038a19447ff40619dee3e7c03085cd04924edc2f84061a00a3e7c0fc8127038607147098fff009a3404730905b27110006802802b00021a2c0308f9f0d36187c7ff406180021a2c8028ef71f3e1a7434d8ff71ffe070ca668e12800300040308fff1f3e368c6d0802b0392384c15fc04d02820bcc0a394ee80c300ac15f861f2b5e3e7c15f8f6d200a00ac2b482531caa086c0e99095100209d407380e11fee384c3578060857f00040158ef71f3e070c0e28e131ffe0d541bc40019eda40140158c8f1f3e56bc00082531caa086c0e99095100209d407080e71c263fdc032806187120afa000cc8f2b5e049c7cf8f6d200a00ac803821d0ad231ec1f880dd011e09d4631880510021f1c84a857103a600040028e5501e603c47fb8e1308ea01821f8c02b191e0fc42b4d0072b5e3e7c8028da31b421aec35f85c70b5a0e842ce8e13271615a44a28f5e991f40147b68ef703e6084c0934c3f8d92513a61ec175167130e62e6824904f1165e2cb8c3e871b0e347668df5038e3e5a1f8c3f113dd194607683788c4b531402286508c430024675456b8c4215ac31247cd871e42023c9c07b040642322cfce8b06f1166eacd859f01be390a20bc3bd09450fc63c98a8681471704225906c80573cd40158fff037e3e7a015cf3501463e7c01581b7037a3bdc70985ad28b6534c74a90090bda0fa41f88fef0992587a051cf9f014606fc7ff411783d207e49ed8ef681473e7c80281b7037a028c77b8e13051e0ae415485ad28b63a547e8900901fa166c3e68ba71fee35e47f784170962045a3e6cda31b420fbc3e64787828e0504945422d8f0e08b261bc1e901252fc6a13912497bf05e44f94bbb8a4e2eea54fc2c1153e3b325d6d0a3033215dc93a479382f231ea2ffc5ff0b921e4c33f4b59877a17b24ddc17902ea26ea055c58d07022c8c0554b4388124e0a57ccaf91fd60f2c7044af987860f147064acba962052255ac1af035a15d4004819c9567138ca3441b9837233f2556c1ad035e004c9f341b9837206ec0e08dd283733bbc70681b91e592a862588608953f06e46fa400781fa001a522c08f093526a62a88d54932728fc13389a691f7211c545487b8b5a42a2422c56529912086101934e871742441c547878f0e38fc10b8e388f0f086cafb477b8c0617349534651a8c656ac9aa461f8b5a42ea2f4c1bf1bbd167e0748dc48b3b171c58f82e329f9165e7b4821d0436394a24ec1f91ff10e86026803301ee12721c6c38d1ba60724777438d838a070c70642c1ab2e070c0db8dde850303bc7f940ed848a4f4a055c37f15f102661de83a0809f062c833402b80564d0c04c402b9dee3e7c3c38ef7009e00ac04c80ab1f3e1dec35485c10b4e17dc0c48e1f276e094c82e80ec815702649a18f9f1dee1e1c77b8f9f0ef63bdc14080990b4e00ac2e38d01276e00ac026818901561154019904f10410a067cf877b0156115404c802b009e36846d18d010b8e06242d3803300ee448c09e83df07e2179c27c86290e224762055c0ab0133401404c8fff0b2e3e7c34d802b009e1054140838d200a3e7c12985cd1caa4edc1248f6d2b5e264a140c0990b3a1b0c7cf90051ffe1a6c14081e92b5e0e348038ff7009e51344224281a00a167422a80990d863e7c7ff869b0056167c01b8187009e21ec03b80f1009600941c6804b200e00dc20a8da11b4601c41de88430a1a04b416080d329de3fbc14090b88b3b02642cf802b009e0e267ff841508560e2407b8f9f071a00dc6d08da3009a341c038813307ba0fb42df43899fde3ffc7cf90070d760e241c6c1bf1e690e2607b8037200a3e7c0268071077a0b040f4819905ea4a12160c597058221f4848814307110266015859f279a07a42d690051f3e013c20a82031eda17cc04c80651fee1a74a2d94d3028e40248308e950b364dd430f8fef10fa42441c6406587de019204ccf9f0b3e00ac9e682031eda368c6d08187006e16b4027808f0bd2) (q (ReplayFast.packedGroup 6 0x249216ac7050a0a0d1c32e8e570f0a279c460928710c62fca08bc0232552457c0aa91070a86560c5eb81170e0a04845cf89e913ca52544e94117a2be441c2a18bd70e0a0b542228117292a4dbc5e688671e7610048b091b8822f317408b896a888b2f2c6278c4d1cae309216ac543220e457c5eb87050e6a155416a8445292a4dbc9258bc6888b008c954815513d220bc8be42d58e0a008c954815513ca2f2c6278c251e76352c1a3865d013e137c3c283ff1182069422290e905a92f5e6188c6b18ae53045eb4bfb854e38fc889806f2b6202f415e916d0f66350a5ecc4fd2b1e1954237809f251a0d0c96c49f3a20e150c87e886722c233848e288ab13d2033c4e9483f82f2043e883810f107e26044ecc7df13e920feac1810f220e1ebc46a87df13e227cc282883f1176276241fd10713a6142c2538565054e049417889df297a069479a815b1cd91f7e0aa812f11721fbc9b1882f004a4aa417b410fab06441c2a188d5021e32244fa8c7918561fbc6378c3518ee32dc5ff8e3f0b47316c234896a821f441c2d187df220e043c41f8c8713e638fc3f78bfd196e30ca41fd107194222fc831881f107d043e88387ef021d20fe394910709fa49345fd45a3a20e168c3efd30313e6441c98189f1135a441c41f914902b60d0c3ef45a3a20e150c2d18c8717b23164a558c6c8b47441c3948ca1118a31944378c510b464db2650d1490fde0d0c6504c65917e2314831881f10de356c8858d5e97f7442c5fd8e3f13e130ae98189f497a311d49b6410f97a230ac0588e5718c90436086810e9153444c0928b0f1286042c96a8e25011e175436a81270e3a22a46564b0fa22604740378499272a04bc9b1850b11724cac69a8e1d05ba2c3a71fc06f2226143409788b90242046c1788b0f1c3938c623c846f12c6205c62e40a9890a02a2456d0991159387e2388c689c3b00948688ab690c343f423f85dd10c138562f6850d2031382697290af0ee50ff609783fc9bbf1a347da4b0f8aca4ef458794bc8083518c85c804126510ff60b4942307f93716271870f21d536a625395a89b17141445d48d5aa1e235213fc35f04fd350e29390f0914b0d9c45247e38fc622aa13fc155054e2d8c884827f249d32969e193d10d75318e0d283471e4122964678c63283908fe135823e84671a2c119459da7c622921d2c2a707490b9e2ce82e681470934051473f854e07fa207c73f081d3236286956c97132e2431042b786da0ada645c2a729ad31063048b3497bf440c7a54b81854e449a5b1c2a71c292c7e2788b1e96b70a9c5ad4b45854e4272163c2a7058d0d0615383408e8710cc3a14b25854e2d12016c2a7005923de49188f69253006c86c48a5873651c2418c4ad16c50c5e39f83168fcb15947e74241868e0902040c4ed010117d62fa8ea486770cdc5c0432d8e7e48ba153c33b054d0ade09d95cc847f029411f42b58ac244548108491230e030427385230a6a2ec4a9d42a7854e229415b82b5054e0bd464542b5854e0ad417a832c8667350c41842b5825e5064153833315162f7c1538333190e1c14545854317b20ad49818c59292a31b2153c7e5056e0a9c1998c808fcb1f9419982a70dd11f961538333150a0ccc1538c7d0fca24a463847e586421b6ca0287e493072b043a4d53716d90ce65398fe116490a9e15b82a706721d2419993908e930ccc59f433986720ccc0938749066605d46a84749854e0ccc954832113822cec3008b3b0a0a283448e89190daa1d244c18b31024a44ec30d84630a46117c23a8b33165e47cc9688ca500491e6621890e2854f0ccc3cc82b7151a5684199898112fe0ad498187ef054e316c6378c8918f211a463b8c408f331e64494c929024a142c09783391a6e0522494c12f067222e4af493630aa2026a3ccc3210f320ccc41fc72922921fbc1a18929194205e445f8a89191a2a0a3ccc7290a820c8419982b50fde452498187990686328445f88c5103e21bc2ac85a3107e357e62b846918d5355e5068d5192262a22494c92913e126de6a8817502ee26da6a8ca1f02f2273267ec9bb140e05dc4d04cc98b9a1b0257cc2550d7922961998c7e910b22e4a879124906328740bb89b48fdb12c47e141ab835624623ccc4fd27651e5e0c6818b17691ce60c592551109168ea7c80b0896709b470142c388120b0a0e5d2010bbe017c45287ed03950f3e23f85d915490ad615a9112854f142c09282a71a950ade15b833310610ade8a582b70666168a1c9c17516790ade1c982b706662a221c9d14b0666357c15bc333056e0e4c8a58b3a87270ccc15b93a8858719bc1e787970f310ade8a582c3066607a495482f10a9e35442828d5727560e4c58d8739092e1d2427d889f114e418c43784b3056e2cd2259c9190a0a12cc1c1808d22fa021c5368b89165e4dbc59947498daa58544c3473983d22cc430d8475231e2cba30dc61b0a9e1564434883d103e484494f439382ea354215bc1250a160adc83042c3a2960ccc3da81e905e2153c1908d510e72244c59c8af10c2a09941c98b2f15f20b0c3268fc48e73354428283330f6a153c1908ca706ca008c6c58b3912322ccc30a873908de1564434883d103e33f43a48b311992261a6c5c3331225355e19989c09aa30ccc6a84cc9824a33226a8c913166d350e0ba8d569a3b05d4a524ca58a12) (ReplayFast.packedGroup 6 0xc9c42c46c782ea29e45298a6b0dba11fcaa186c726d91cb61a9873b26fa0bd439687d986a61ec43bf8abf02e627ea3d8c7b10d0246523d8c50519fa1e5e7038c288e5b0d4c39d937d05ea0cd400b872d0efe305c55f9171198e2f9419383451e551dfe383850502ea29845648a4b22862264abb472d8e0e1a043958be917862924420808f17b91cae0ba8a41149e28ec344c47f2ab51a061a281a52a89168e1a38b988b3b0cd40eb926d062a055c87044d58aa244ac97d8ca303ba4d4a267d0b928c65204262800d194644aa265c50b0aa244ac26584c9024640f4a4c930e899700fc04a44b78a1642e4a7384c92256048cae3903c893f142c93581d725f60c5422282b119462d34262815708664292222d2fb0a16539c82090b90086476c222821280330064887417183ae4bec0b844518d621dec9c193a6888f300c60f85dd180905c626590b902e10b562f695d10aea0b52155c2a7069e075c6c0943d055a0aac15490410996084c2848742888b10cc951432da252432216ad5d1218e333a0b8c4cb20824be42d88509287102ae01180c10155036658488bb1695031600a8d4c818705e406182f50c1205d400789bd139232dc06c40c382ea0bd430484fd001e150c06182ef0dfa253417980c502e20444193880d096e146cab54171801e0bbc17980c502e22c643d3924306a64054a358fcb15da4f0c10f8f4882e3003c4278b1481870bd4304800f0a860bcc0b8811105aa219419686e3196e43dc5938b2d08de11fc3828b2101862aa449a432d8222003c1968323088a2b9a196c33716e60cb4222c017168e469c0478b52865b2b9c0c8826f1cf6496476642d58c1205c408882f505e613f40078543129a12dc42b87d9018a203428d885c818b03145bb41718c120bd4179800f162a2c4c985817110ca2c640078b0509fa150c61485db113a0f3c5528ce1018611bc23c88ab161a2c2c8798aec82e3003c9858b05162a18242a1894d018a1c6c061801715aa0ca430a958082a72dd487e8b488243117c248928d0cba2d7a055c57b0155045e1538808821f12b441d40d985e626fa062cb17196e2caa061cb09196e2c72007c00f220e030c0bc812f220a30aa061c1790046030c007812f220e44144bf89d88187452c061800f220e322463c8bff196e1fbc61a40c382f2441c00780c3018a03642a1810f0f2e133a087c98112fe27d4615915f2b0638fc6378c770b4503666448977099d03160979105001e441c4bf883e8187452c01040a9864e50fa010c179220e1ecc0078c8513ea30ac79d958318de1a14119846f01e640a2007c1790152003c06c812f220e150c087892122062e4c01080c3082a0cb446989f10a0a03144f49477091a46fc17b40c59cae524c231865d0efe277a061c0c3065a279a061c73502aa167446993ef12ee0c8445440218aa6488c490850d004203140618b0f023a274c4f8904120ae1c1436a89e908c649ea087c00f01b21df4883810f12f6234c88981251286362c4bb40a982f2003c25380d902aa1df409791070aca150c090821502a61cd42a98c4305aa10543d9832d13de27c405486570a0a1c1408b834302de05c48148447093d0cb62a99223094e01bc6e588f685ab1df446a87b305aa279c4af87de85ab05542b2873518861df42b78e251b52102c206948d252a1a14986812703ce3c547c381eb1f91054e0908215001e03643be9107021e25ec3d885850b16234c4b98681260638c4119902912c612549b3895e8243003c06c850d0efa441c2a18021107e154c911892101861054062811d28f2444c82089df13e227bc36a870d015249ea062c02102aa04bc5cf8cd913a5030e49080210fbe274c4f380c317350086ac1893a801f05e406c81550efa441c062818d0b0a003c010818b0b16234c4b395832606444c49d89630d1204a415e865d054e580c3d789771eb225ea06cc1790efa04bc88380d90242033c98188d511a620fc0629183220e4c0c0aa88d30e56154c285812f2886054a090c12f220e150c01181210e6a0b54007802112c6256c94c846926de3cec49d8867013e569216ac1210e6a008c0aa877d220e15942a180c518861f7c4f883ff13ca27a4382936f292a219c4e9916123722e6a090c77d220e043c4b1895b12f611a41d491491e76560c3948343013e46a449d40d982aa1df4883856501b2033c98189d311a627944f790f90cae20fc06289f30e6a277c6d48c432212128c22887b3205103663be812f220e150c01183d105aa1cd406c800f0042258c4ad897325324dbc79d823309aa219a06cc12105aa441c1e8877d0e6a142c2538023025e15943d987df01b227944f784a113e253aca5942d5a20e0f443be812f0a86043c4b1895b12e625ec9b791ed10cd04863be9107018a258c4b3897326ca563a062c0c5220e563208bc0a90cae4a32062c83f0e82441c09782a722be4aa408b80cf260623544f88e4513be0b544f2832d024203148c1432d875e1434282915f2606277c06789d3068e4aa40aa82a7025e501c4f7848d0e5a473c062913125e646da16ad303220e033c4e9834702aa150c4f989ef0e5a279c23a83851ab652eca368868822f4aa441f873522be05541538741220e04bc2a18023022e2fec4f88e4513be27a43828bd913de0b544e98b9b06c6336418c831b065a01b4142824723b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d4061850b094e06941a391fb1182218c874915b01b22c541938da323a1036690082d5002e036219ccb7b165a2c0c58c81a5064e3cd49dc83c681a3034450d8a1f140e28745048a0b0a0a168a068c339067e2b340688017011e1f6219fc33f149a28f451d8505132d0cfe1a5833f14ee20fc529433f82560cfc890433994f6299c5688a51159e1b742829497113213ea090c33906ea010419a80170f56023c090483f8a0a2e62090c2f305ea048422481ff101a133e0ff84cf1996311c5f48c9d24ee55ea267c32725e230645e18c010e520d2c283961682430bcc17a87d90186150c253850b096e133c0ba883f16f62cac5808b7716922d5438681a5068e141423a81211e6d20fe41f884f10af2ca46c58b04909f1c344278b1515fe0c9c43c484f8a86141445d80d912de578241fcb7925e22cb45a5883f16ad1f664278a1b141228745078a11255a1f62427c84f14f22b346258a4f2af62a5a427c8410e52213c53b8a3d14a614144a2484f90a21c34460886321d2450c52692011481210653d8a67159e2a64553883f8e0e1f6623a955a8f63292440e8a728673010419c444988922b02363c32703fd0ce617a82f30672156e0b88d1d0e91133e9dc957c86730ce422481ff099605cc40644cb93b60c9c4ff4449942e2924561872b158a43a446091de8673034416ac505136e0ccc0bc8175117626f2068c6890a0a26dc67e833301a22e620b8c55b158103461a3834b141501061a992af220e0bcc3d3833506a644a439d804106720344155867b24da232c2ce80ab02e2055c33e8123002e133a068c35301a21e9c39d937d0e5a0cd419c82d5094e010426a91290ac6142c17a8017096e20ac0a180690282132c36393710a461ec43c684f908923aac3ec817516e62ca457f882f8bde4d6a3eccac708f22a8a3d8d21509e64dea363c4a70aa2407c41d44cb9056018c0348023224a413ca13940925fa126c1738eaa8673010406884cb06a619ec465867d0ca61cec9368157066a075c18a9129015616743d384d505ea005c89291a30af2133ca328338899f291464943398f4e0ce42f6860901a20d4c19a92611056027ca6984cf1582332c9108c18899f18240618d5b155e496c54a44cb8f4e1cec1a9937d0e5a030c24fca77158e286c3408a4c80831e9c1a983350d8e0104155849e80831b1c1a9873b26fa133c19a87a705aa0d4c39d84d50a160bd402084ca8d8f034436389828eff1b1c39644d5803e1dfa25bc50b096d0106285873b0ac615446d484d31b8a055c0a180411055133e06883350f4e0d4c39d937d0e5a1b1c01184d50f1a1dfc19a87a705aa0d4c2b1850b05ea134c265c4cb096f133c25b477f8026002c00d832c89a70e6c269882b290212da269c39b0a16129c0a1889309a5135606b802301a21e9c1a9873b26fa1cb436392150e1e13cc27b84e30f4e0cd41a991290e760bd48d181dd03be445c3bf84cb0b6e12da265d54709aa132a3bfc39b25fa04740a193d685ab17b428482d48e5b33145b68c450d022f9a363c0c30ab726cc0bb8a1a81a3441c068415395262a92068c2f50e7603449368157066a0d4c0eb83152252505c90a867d0046054c2ad82d91e66095a2adc15301a20d4c39d926d02ae0cd40eb8315282e485433e92430e5a005c19c86090d8e1dfc2ad8b2728622fb22adc707196e305c5888c0f0ab630023bfca73157e285c5558cab15211b1e30480c30a7a2a4c5528707164e1b1c5054339811e0b9a0a9c0d106a61cec9368157066a075c18a9417242a19f4396924305e61bf414688f50c12054c94e877f067215243838cb729c6305ca50815b0bb63e5a3bfcabf135e176c1398fbc82a71824061853d02a6176c3bf8aa50e0e20bc5054153943205dc4d840d185ea03440a947218a021c8444e88150e56462c5888bc322862fb2395ca73142e525c5244689941205dc4d1415386a64aba068c3530e761cb40a987a705e64df430486890baa034439584c116222fb43d88c168e570d4c39d937d14e61f6450b40d1866a1e9c39681530d1257442d685a706a60bcc39d88f5234607742f6880b01a217549be86fd0c12030c1998cb50dca201438e930f114e41744378d5b0e561dfe237848513551a261a9873b0f4e0bcc9be86fd0c121a244208b270fb22daa344c3530e761e9c179937d0dfa18240618cfd066632d437286890e572c9c3ec8a188d13176c41f415385ea1cb439d8353066a0bcc9be83790f4e005c2f68609066a1a24593870702a61dfc60b92ab157d1a262f686fd0c122104061872b0d12282a420c5db253a1c747de889f04d2418c5e1915914911cae2ed86c70e0e4d6c395483f84d23ef2396d10705e61cb2406cb11064e2dba396c73b06a60cd417a872d2486075c24f859d25f6005c25b94e70e86084a396c33506a651d419a850b05aa0d4c39d937d05ea1cb43448a0b160a2c9c5958aef064e176c42c468985ea0cd40a9868919e120260bc89c68d13176c9ad8cfd15f5054e00b85ef02a628645ba8afd162606941938f2c82a7054c50b8b1115f620245b741538e0e141461488a710de054c5048a1d0d12283a0a9c543079e054c584880915e51cb6396880d105f20bc7f08a72905f05d473442d586a623d416a95d1296244ac6aa480d8e5a2c9c17a8335002e17b42ed86c717da311c5398bc91013) (ReplayFast.packedGroup 6 0x333464d8b6d06921774441417ba4ee4aac6058c17096a30020a9c32f104e1f840be817b0e46356c433881502a629dc56783490599054e956815284f3115c22c83b504f1087e94082e6819b0bcc17a804100c20cd439a8cc305de2194883801702e203349e193b9277a064c09080f9040b37bc7bd41718aa6539c3a19052819b18242f680d1093e033454992ad0dc61c848068f431f7a1c8c10f8a43229d034640680c30e5903365298a6114761a04504406185ea0182062c2b929e5028619f83390faa0b4a030c2f300821cd4432833500c20d3c82c81d70b3a13542938157234647fc66185810b0e163447a88cb0cfe028412b80cd238600f495f882a81433d7c683406180821cd419a80610f524b2c31d91e518ea031400690e122560d4405040c5a98a4c3a050c0410e6a01848f28335259618ec3d48c750aa602845a681dd257e329443280c5027e382430486d51b9a0344061874924ee1c82068c7c519690316020873500c2479419a92cb0c761ea463a8553169a077495f8ca50f52382481d95631056473c94b93ce8143438483f800d261d0186883833500c201dc9de80412882531c06b94df00aa01442b080a1291a51049de94df00aa014406b8561014221940b885ed01a203120b8c50d1016547cab88731263a20aa062d4df288217b4251882b299e531460640a190ca0dd4050880b018a17b4068d0d31bc50286253850b096e13e4afe882a80c34b1402080a106ea52341a18865066a03440b8850b0e62154c97695472546006c03041718c120aac7048171255a1c7c65a86e30dbe081444e8277102a3384395878519fa195cb068b2681a302840ee804106ea5234068850b0aa6551a068c04101420dd419a8e090082219405083750c120aac185833501a21b5410242ab818620343a4420582e21c7c2809239113a227c65a881520c61f1452c872a81a3010419a82090ee50286020873510ca0cd40508315234604843668897088a0316304877f101a0342050c04110ca443c39a8335014256fc9e18685112e434c91f82792152172c062912b1bde0c6422b8157040a1bfc28584d32a99081639a8cc320a6081425190f51055031699e828d001a04b40cf84f9028e20aa050c33506f2010439a8335018a0c64299852d0892142ca5e81572256077c432910f01420aac28587350c8219143ae84c72b3e04fc0a18123116636f419642ab8082219439a8335063214cc296850b297a0aac25b815722561354894910f23261bc437592ed2a8e164c19681e107a60ee4945805b028643d497a8eab05aa07fc265815b01ca03bc71744cb93aa27144f0881d13f50b5664a8175137626fc41789c6855726dc1558b70814314cc296850b297a077c887817105aa1c7c104850b02ae14b4299873509aa44a48c986f10dd64bb4aa38593065a07841e9928b0142281c509865d0e8d1126304833500821cd44328449018620346228ccd25822db2224c0d1035e06b42ba85810012082422440d182e24ab438f80d1107e1f642658688818b0cd41bc8121066a010439a84d5099e12dc062875d098e52c40a188f5105503162a9850b0ef2551c15890e10ade03146e544cf82421dfc10484ce907f1c7c068874702ee292479c8a728fb3292432b8abe8d1356ec34444cf80822194304880d06220cd426787d8901b1404061927725562f0c5f68c1d2c1e305a3ecc7350fb20a34870858111ea414c66181af0a46034438f944b01421d1a3ecd33d0e6a135400a800d051606b422480d10aea1c7c3a380950e6a5724ac990c701411d1e5038f3914151c7e4db8ac4899f18240208865066a133c061927725562f0c60e8657182d133e39a84cf051a43842c088f520a6330c0d7852301a2512c38f44cf86224cf439a84d5002a003414581ad01a211242ba84ce8e3f22d49d880a18142216c2d1c177157d133e2808735040602542aa95c92b261b5486388b5247234f444e853b102a108c3958eab099705dc2428a1888931bfc0cf8cc3261d0f1e35a882a867f0ce46ed81b71bcd0ce670187d51db90b564ce89a513421a044d840d994ca298c3c08a6681a3036406889a481b303644f142ab97d6280465f94e1228d04860d781ad0b02005414640d9939a280c4ee89d7135a525c44c8b8c81a326c44d0826918c501068838335008203440eb80d905aa0d3c18a827705ea0bcc1558609067204846658b6f1836311c382915902560d24865884c824307fc1938b1102422fb219ccc1d189232dc66642d5942e0d3c18a8277158a2b0c179812114e5036602080d101b2030c155c2ab066a0d3c0eb831525f60bcc25b9101042652c41bc85810f561aac46540d9866a03441a781d7062a09dc02082f505e6036453c8acd15a2287409583490e1a0b441998815002e22749008a9681b30d3c19a854101b21ca416a8a1b1412282c28292ad0dba556cabb92f708be227c1bc8653103e1eac46594730e8e171c8d742d58e5215040eb831504ee048453b8a530a0a4ab436e871f25ee227c329881f119651cc3a3857528ca182c0cf92f8824304ac1a490ed224103664db8017011e2102068c04105ea0bcc068844903fe20340ff84cf002e05cc26540d1866a010417a82f301a2150c0908175067203645958b770e1a0b545bb8017011e2d244b78b5481b305d442b817501b22bfc6c58aec81b3)) (q (ReplayFast.packedGroup 6 0xbcc6044167824e0b0c502807305e628940b383451441059e51a82f3144a1c1c39d8167146e497c17a8a3314461b7451885412a6219dc1e7846f145628a44248a2c85875014039416780e60d0c886812680e728c451a80731466049c1798505144a5614502812b058628e42ed8c2923120ce444e851b08de11e423f87db02ce28b4515913514510b0e09382f3144a14140398a3305860d6c3cb8a208587049c1798a250e0e14140398a330dc2443451b85410bb60f3caca9359145228b422d8a2080e728d40938a3105e6289437082ef146e14140398a39233a230443195770e4101ce09387a70b4628c41798a250e0e1b841778a370e420a3c36e955b05860d4c80a80730df91c8609382f51445168e515812714620bcc51286e105de28dc2a08a750b4628a238fc54128a91c5e82587ae8dc3267c51881772b0a2812039ca2d11ba11c42348073133e205c51446818c12049a2d1c475175511363408688877756bc0f681fb1f050b0e24482c286d73b941b58f1303ea3b221b5c1f103fa3e0a1abc71502660d5c1b5921f06da23ac48c817512d90dae1b087150ac60eeca8f813328ee2e4cad681092a021cbc2d18553094e110c39e904f06d6429a1ddc50b0b46129c660844d0e2a142c2b184a7198204241dd889b02661edca8085532912440c19f882a8ccb154ca81465f80b216fa312c47308da31522cec18b118d14ae59d841da7522a2213dcd331b6e071c67441098a16129c09991030aa60cfc295928b04f60424263814310550ee68118fc920621a7c81441098266129c28587170a5613e42e581090ec2375c945876b077209ec5d191030aa60cfc2d182f30a16129c09984110b0a160c415814300e21074a3382d72655107635d859d1aa210722cec17d02ea1072295d1030aa60cfc084852b0ec21992295d1030aa60cfc26381430b3913b61039248821304cc28584a7021209ec16e82d9275d0426179810917be142c2a984ed0a56189466b8d3d02860fa4262462597be154c66b8d3d114218e42f6452b8fd6049a276c7350b46129c28581330e2e13e41dc85850b06154c81f94790049042638b85850b0615d4099850b0aa6129c32f8109098e539c3bc811d0a56569c5d183b91d2622ca084c65f0b02168c88186e10c4a042416c8b4d00f604cca3c84ec82132d3403d852d02661c7c08484ed8b0a160c012801709da4e7c66b44ed89da159402d912513811c7e00b93ca8dc3168c253850b02662e8c38b84f90772197c2c285830aa61b84109807b004a04749b8808f00e2458a370d1030aa60cfa36fc6df1f623ee43478fba8dbf1b7c34c86931f811b7e6ef8fb28d13407434b869d20591a0634a869f2049197e8818553067e191431d80170b4604cc2858553094e082434094e70cbe53da340c6450e2e16142c185a30266142c2a984a70eba1d5c332903f174613e49b883b9023a50dc81d46659a6635fc33285c7036e3512332c1c51b6d197e5d1852b27461dd2106d4010dc243541064641801e07fa2d1c5530266510a2cec66519a915be51f8a8d06962832289cfab1cfa12c47de422b84c23b3c75a822b1d4d13fe224825c89a71b6c3728a62899f129c2a8808d2a7112de80f84b689971fc476144b789fe4bfc71242c5a11e0b1225ac1791371128e1a58a48893f05d458b44678aa2539a22cc269157911260608f3e888b052c8b243b5a71a008c2478454873b123c4c543518aa647a21a6c9050186266219fc50b21724c24a4094e686731c142828aa50a26462219ac48715c50cce0b985a2865f26c40ba89fa85cf0d1c23342d589a22d72169d29d183231cc65d41cb8666072c56142cd94ca030c60d42ab9cc63bac2588ef484f31a647cb427794a60d24504421fa0ce413c01283190516197a084c11d0211083e5f68b11068a2f0a102c48126d90776891825e839722dc5b741a386662b0a0bec3210e7d05ee39d904f0635054e38286db2ac24672090c53f24f5034670180e31b91033613381ca80c3152441a404191ea250200bc04100c20bbc00b82f305ea0334432833501a20d3c1ba8e09291a17b40908189035e4ee40d693bd0b9e15d42c0858319aa005409895350dfe142c85f4121a91a17b439a8d3d1056050c0348063028e0504a1d812102a61bfc0b8c5531141054e2ba86410e321ddc5a685210a4603c407b8279202d04862c786cd209e509c6d3960281a30bd406690af019a0104030833506f21d7c39a82f30b3a44a400b82f5220e1b541778865011e03440d793c3035a4ef40c981210b060054102953481a317b417982f51056228430480d1093e4ab40a98a930e3a1c8c44e914f102a338449388551486525c1a59257164d054e50b8ac50f622afa066c041019a0dd419a834d069e0bd40b88e0902a505c619a87730242082419d415380c201041ba82ef002e17b439a83351a864fbc866851f0ee630341a68cc310ca20ac0a18063028e0504a1d81530676509c0ee912482a720ac078943701ee0a2c755821f20890336020833500c244a4066905903ae4adc0ab815305b2095c06080231e65054e0208335019a41648c9862f256e09dc0ab81d720be1cd426a91291986018417780dd10ca1d040f482f5002e468c0b8839d0b021634465867f224a03049479261041e117c0d186090bda0e340a980c302b605ec6228cc51952) (q (ReplayFast.packedGroup 6 0x4a6c0f2859301264494973940d0049024e28584a7023a055c3cc84c4810700440c5883a8047005c0618a5d14ce2984531853d0e0a56541e78a5b14ae43ccaf3401f803e305c1778bf8803f2fe46a38a5f18322fe400b8337003e30044328735183a1a2c1798bed0e0e25242af812b0692008c40b84950aaa202c538954b094a1524041877926460bcc5f6812b0abe3064383806f0a1a005c039826f0bb61e5c90e8bc3074e0d3c1fd938b1bed020e037850d0daa01043dd402398322fe400f8c0105e62fb40378a5f10ca30741a4801700e60cdc0ff87070a1a302c30b80230aa6020c049810f2146515a087c5530a4e005c2bb8579020a3bec81e912b1d16580a082c149025a0dd4adc409382b61512041c527181601bc2868017066e1a2c3b192a50ed2020c3258fdb24a60fe498083a70fa6303a041c5fd29fe0cec08291850291008e5fc801714be302c00f8c0105e62fb40378865183a0d24095814b066e1cd434589490126008c95280830c9617f48d1834f1786579c3ee8c0e8107143400b85a70b624b5c5c2814880472fe400f8c010a1a005c039833700461cd43bc80830b6e515a041c9490d162fe419b801f18022194179850d0046024c39a8779259a202c37f808306ea30ba041c01700e6302c30b808300163a2c9ec9344810700442558581183a1a2c4a48b61209e303c041867f0caa36e429d40938e6a01bc28682f3002e488c5c98dcb01261de4651810f0a5a502a087c01724dd02ae7618072812700449e392a50c961c6414685fd20d214b4ac540238e6a005c03983370d161ddc86692a50b5e192c37f85fd2aea3d5a00fc011012615544a4801700e6007c52f87350046303c245840925a245f4046810e804707fc60e8c1908d646ec0fd80228127302c23b8bf9002e01cc30b886500472fe400b8073183217642838c1d0e0a09bc8ba401f90ca2fe200ccc1b14ca003c24f40118046158400c80110126219400f82f30156236c28595b28157024c7568010803f02ac0ba80190022154c1be94e70daa02ac2a1800f0126219400f892d126224ac38289f924f6247c22f94ec81570044049845b2341025e19181fe81272544049891d001e25c2049c951003200442a9892311b5007e008892d003e0bbc489837f00460e0400f83bf2042543c00882ef1239007e008801912422592008c011003e0dfc0118381077e4084a8780dd012624b4479891c803f025c049892d0b12160c2bd86470022007c2f2895d12fa25844ba85d90c261ed4817401f80320e7401140118022007c04a8097a03e0062049c019203e0ce200cc01906b625c400cc34d11fa0d3400b807308aa0064049861511fd024e2c48017003e16440498445003215ec32480970f5602ac0f380730b1a1be400881531f023f0c99a81ed03420a9c80141538126162400b801f0b22111400c857b0c92025c3d580ab03ce01cc0088947054e06747614097802e01cc2c6857b088a1be42c4801f206e251c153859f0521024e00b8011003e024a00cc34d0b1a15ec2c88153003219a43d3946a8033025c16493810031025e00b8011003e025a0a9c455069a008c1bf93ab2566408432988d12a1e0ce41798609120a240446d88e7094a13f4470834b09b6054c9ae83c111e111561a6844512050d3600b8073088a030c4ca8329132218241a682a712960576088815c869b0d3400b8073088a030c4ca8329132215cc2c6857b0df2162480487a7131a1924a61434d802e01cc22280c3132a0ca44c886090f2a0d32222c4b5088a26440618978888b116c22284b508b6115225ac45b11b63ab4477445b8022007c22d801711b2024a22dc971001e23ba22ac0c323411116489891c87771fd475b829b26690d6e477800f272d0ce600b9348866b140c98a42d183fa3b72164c023091219cc22a42c39d963b6c14d8e5e85230eecad78f5d03ea3f1200cc0230032122489c416784121f2a093c75d0df901ce039816705860a4451b833902ce01cc161812717722e1c1648681196e0b42164c2c3066a0a4403981670e76049c16482d185e62e3a164c4a7146e2ee45c383270dba24dc49c854f024e04ac38382c924be2edca6a9517175e227444f839b0aa2207c3a5851705a22ea42839119176619f4a0d942e85a324dc40b957285932e1c5dc8a3706a60b2436e815f15a60d146ae82d1185e2ab467642d18592057c56983450a160ddc1a9945d0e0630fc807934113850a46093886500e6049c19a82c31772059c5c381ff177a0d6c5c78349196e1a042a98c9f0a1604ac39a8705126e057c0b989d105de2edc2ed8ab915a60d3c14882d110362054874875b113a230422292010f0a027c5d486530caa53ec5d9429185223be468f926f102e17b21adc2f3024d0ce63638b86866b2f8c161c16700e6049c00780c305e6150c161833915ae2b5438383350aa60d6c5758735066e116c36a87750ef21ea457283cf15b6130c2c385fd06ea468a22dc707001e241c2a18127018612d41778ae513f219dc56d881715b90d6e4328126866b01cc09382f3001e2b5c3838907121214142a180c3146e22ec19386dd2ab62bac961845f06a6142c30583350f4e1e6c361946b0bc626a43378ba4866b182c57294150e3611bc56e8adb066a2b7a19cc17500e50b0e039800f264d059e17a812680e701cc0b38127280a) (ReplayFast.packedGroup 6 0xe0213bc011048e0dcc00b807301b60bbc169918f035a0d241ce8ebb2bf64c941468af52c0e441c0d583c717620e9c82785eb063e16a4292933529ce09da1e3c0f7098602821d3c0db048e0b4c0d68349002e0bbc8c7839d06ee2e9a1cec7c729210d2600b918f05de20ac1bb8143028e01a407b86c32452322c26486090aae0e9c1ce41ad802e581c1778d0703664e2c0d687c701e61af2169c49705a603e41e3825300a64e2c1a443c785a6091c1c0c37701410b4e12380db220e06ac177806300de448c0d683f1078e005c039934b0b8217ac6bc85a908ce4cd430482d30186025c1c043f18022021c89284ad011a018c8278497002e34f41bb84b50d860c1449443c780de125c1a483c729220ddc35f43c78022125c06d806300de448c0d683490356021c892812d095a005c2ba8ad90b8a0ddc0a393e509f106b60d68d07069e09721a4c3770d8109de1db84a4848f005c85a40db802e42d406d40d98032151413b80d881b70f1c24f83790f4e0bbc00b807300f6036c55682470ada45bc1a683490322004400b807b155a091c25b856d220e06ac17780730c120fc424b80f90286340489282950d7a12b41898929012e34ba25bc50b07e2125c8b5906087e3026c013946505290d3637e921b24164f3c253850b10ee33546c2434985de00648b7819310e20de43d39107002e01cc1a693450692175435e80f7071a0ca413b434d80220bbc00c916f06f21e9c0d5801700e61adc3a180f90286051c89284c9095a151415f82771acd0d26177801906f21e9c883801700e60d249a240db878e127c1bc87a7220e06ac177801700e6130c1f885d50d661ab49a2850701f2036c0f2941f017212dca4193250abe00641a4c277065207fc978854f02ea0d341a48b09161a11a45c8427784ee299a2afc01700e60644402851b021e372c04b860886932c541a48bee8a8b005c0398329018607fa28dcef51e2207ec76d4097929a1b8c37280971599145e9698ecc896f00442f191d9231e17848338a2f0ae245f206dc07b035651440f385872852484c8c780db096e202a283c07b00c601bc8919429197a079a1f8c01100f620ac69e814700c601bc0349123224a413c25a828b0a0e0fc435e4507a69e48fc339866d1061130e35c80f71055127e00b8375069e33ec03d934f093e3a2a252c609129a0e0466984d3069229e21e3c30906020c1c17d81ab05de005c1bb84a503c6079425a82b3098603e424b9607078e141c41586af04bd141e2b684dba7161aea1e3c3c70f8e06ca261c01101e6513405c824d0d82335c35f85a70c9e435c256917c878f4c8c1e344b58022050c5f844a5802e0ddc276807b27e64d3c24fd5df25dd11ae9de93b9155a03e435b80aa812f05d4147809688b70c9454544559aa62cf21e8c3d118a6319c2358c7a888b43e4a2c89ec877f1ed482a42d3854e0b4a166c609076e0a9c0d082cd0a8e0efc06e910719690ede19083b6877f0a9c19089a314ce0bcc9f58a53115e1f8c67083bf23f62e7413b443f89d213bc86b43c19ad220b467f43bf854e2f0c0618a3a876f030c39f43a7802e01cc74286091e7a07ac78b8f03096239aa1cecf891cee12c47bb4381854e182426982cc86ff4b2417c90c285970acc165434d94a6003c99b42cb8596005c1538073066e06845c5959d06ee09bc7e242cbab3a005c039833707020bcc1bf834d066e0a9c00b807306e60ddc77e95ef2c0e0c046968f8b1cd648b4165921b03663aca1a6c381002e01cc0f981f906ee0d347ae4381802e01cc80983771f8a07ac7c1834d860234b41a68f8a86ff2c9c30b861518750d3614b8fa31d050cee31d807283570cec1a681ab06fb003c47541ab867606ac1a6435b82660bb21a6c33b12d90d2e38a8189031a0db409d82ec842748b475140ab842602aa19dc34b06ee0d2c19b833b06b60d3c1ad834d2abe06240c58257002e01cc0c3818d032249fc41592471d6e062c0c381891d760b2c757932f1d4d0d6e00b80730316061c0c4835b032208ac49f88df001e05d4485435b86e60d2a1a6c01700e60bcc4ac858f0afa1bec4ab818b030e1b747e58f8903d63c5a1a5d129002e01cc0c5818706ea3d5a19dc8e31292003c4874339ab9201ca0d0c1a1182d0b9e38682e6859315d498341a194c2003c589817514c104ae29292dc821f00440c592548047008c5fc4093876e02eca114023801e51ba00fc01f002e01cc19b82ef05e6008c04987350296054c09590b500220bcc00b80731d863d5c2fa8375021e44a418d91a30186413c1cd92a482570bcc00b8073066e00240cc8ec31eae17d43b1875d0256581a0a9c1ad156a014cb038ec3085e03e20a5c06f1cea111c2f69350825710cc08794e70185043e5ca8a3a8127008c1778093002e0bcc5568bad00f6079c2bb857f087d024e008801700e60cdc011818b175a5144031807b27e657e439a81e70fd6155426794e48047024c08785fd002e0cdca2382ef003e008c2a9850b2af2192c67d84331c460de2087c093288e0bbc00f801700e60cdc0119323094e154c2858f571a2a1d4c3ae92ed2a7610cc2334093802e01cc19b944705de007c01180930a1655d47614093a88e007c17982ef002e01cc19b80230aa6142caba8f1b010700443f5850b0aa6129c0c5807b25da414c04d86eb0ea21bc440b81e10106)))) (q (q (ReplayFast.packedGroup 6 0x1ca33bd1c72a663bec2a8903e865f2afc63d8019065e19dc5b5433380320cba0d0c1a105ea31ea0d0cc7b002e01cc0d08abf064621940ff432f86660cba33ac6750cee2dac59c867d8032202233bc00f220e31ea33aca87220e2862334ccb300491956018865503da07ac68d46559ac607c4689464ba81e19440f795b71fd9190e15c82bb099118ee321863b1f71190e0f681fb1efd18ee0fa8f548bcb023414544db9a0e136a2dbcff31dda07e47ca45a38c0603b2008c0111265133e00884ce8b3f0044a91435180220d422cec0110b39087e008821e818f0044063459380223a4a1fec01107f916460088e3e865b0044196458d80221f7a2c4c0110e71160e0088c928ad300442b4404f8022013a2bdc011107515ce00888448ae300445a0455f802222222a7c0112a6915160088ce28a2f00444b4450f80223632283c0112531134e00886428987004451744b780223ac2064c011019112960088cd8893f004449e449d80225182235c01110fd111e0089190887f004491b43f180222df21e3c01124050ede008951c874f00448cf439d80224b1a0f0c01103c10e260089448870300445364353802244ba1a6c01115350d2600891d885df0044a8342d38022143a166c011286d04f6008813c859700448e542938022413a145c01125d504e6008813884ef004433a420f80221cca0ddc011224906be008911682f7004485541158022419a082c011208d03ee008904481db00442c940258022009206dc57d1005020e008817a803f16ac0954019803e0cdc008801705ea020c991860b003e0ddc1b98019059606ac17987fb25fe023421992eb08ce036c0088087011a1ceca2e843f02ae4494094920c81b7005c03982cd076e064477e84a51e2d020e00880db00de018c00c801f0596021c04682b3002e0bd41798377010606ac03980ed209e064425a83012bdd036e00882f50356007c00c82cb011a0acc00b82f306ee020c66a80db085a108c07d83070612137c0f0853b2a66052207dc01700e6006417a801f06ee0bcc1658083056620ac0c9955d2be203b600b80730342111ca6d40db8022006400f82cb002e0bd4179837701060acc41581932aba021c04681ab00e603e4029944d2462094c01285750b02036c6e586ff07464cd409591511789020e0d5819b0bda01bc40b880b2716028200fc019002e06bc08a801701f60bd40d7819b00e601ec00c90db03aa0de40f388f505e603b4432801f010601048298805234903b600c80fb035e0bd400b819b0bda01bc076850d11ea0bcc1a9837903760e2408241bb802206bc00c80fb05ea005c0cd85ed00de03b4ae885a90b561cec1a9850d11ea06ac1798d550c12202c0dd904f03c22b2c18c41bb802e01cc402808d007606841378b8b284a1fb473f40ed8f560de407680a0835f0bd400b90b5002203ec17a81ab0032005c039807b035e1fac107806f224a12b415f822b088e06440dd934d1d5108ae1158eef093a3e5a107c1af002e01cc1c6820f045708ac0fb81fd1f7108ae78681fb1da9083e00b80fb10560bcca2680f903260e3403d82f50032005c03981bb0a1a12548d683f88377111c1918a93158e177454a41af802203ec17a81ab05e6006400b807b035e018c0349125209e12b425a8313051606ec69e8928837701bc3a1814702860bcc17a8019002e01cc10788770a3e15d45fb84c50dfe007c30481911a0634bc1508cf8835f005c415944d01f210bc9e3960881f70bcc17a8019002e01cc85a8d150156045407d8193041e0e340dd822b254a19349e3801f163e06bc0d98191288e00546898719051a13e476581450526397a115c2f5002e42d400c80730156345407d820f05e610bc04b80f92462093c2c08bf706f21d4c8d1420f80220bd40d582f30032005c03182bf10ee12b48be93c683774d440e481c5071a052e0f68dce81f7005c03982f5216a0064055811526a217d40df80fa822b42f486e85ed076210cc21793c081f70bd400b90b500e617d483880ab05e600649a8882b03764d3403781430296448c75a83230e86397c28b8e331da20a4c01785af009201d41bd8ecb19461b3407d86ff095e04520eac0171e3106b6008917c82a71e44869411183ea3d4206dc26f0dbd036612281b0812f4ee40a9401985e60bd400881ab220e036c04b856306a6490c3d3945d0e760de438782b3035a036408880630286413cae1941700360bbc00c84e9002e01cc07b892901361b0c75d92fd0e06083c30493350186134a088c011012e490c3d3945d06a641540d6801706f20acc38784e303561e6caaa8110835b13dc006806926c64c8490640d98022005c04b924306a61e9c82a83790566517438784e303561e6caaa80db01b20446415920d0d5e52c494195c5013626a4af540d98022005c039835324861e9c1bc82b3032208aca2e870f09d21cec2b181ab00c6413cae19417028601bc0d582ef002e01ccafd892907e24bf43fa94830c124cd40888bc11499025e00880db220e06ac177801700e6091c0d680ab03aa064c7ab83750d661aac235831525f6323412e94650e860d340788053209e539c1c691db0c1203640c880971d8e145a0eac1ad048e036c00b80731eae02ac9fa8ebf0bea037435986ab26a220ac0df81bb00de448c75a8e3303aa3b620d6c24701b60b4c0d6827701e2) (ReplayFast.packedGroup 6 0x25f64be897f81ba32d40bc93308047441c011497d92fa008e0118a5492fb00644be89bd13b6003c4d147b18f623d5a4bec9db02ea268a4bdc88b112a45844378abb0a2243f24bcc5031c3122ce2bb88b28b1b441c2c6445b8646116a162c2c511051a1e00c80b286970d2c3434949831225222d1c18b0b45103e315840e8127018c04940a38d5e028a4bac18d0d9a03b2442c12f110925c600c82f68fe312b43f847cf80a603e2292c5250f9d25be01f8c3692d73d146e8495592aa28fa4b4c03112d207b40fa8d7292d3358c0f78d9492cf0ca41918bfc8d8f0a3c363496580b600924b1c5c7199125861ae8b6292bf257c6898d2703f6346a4afc95f03ee07f46b9495f9b2a07e46b1495d9a7e35043a28d38928314c4297894113ee364a4adce131c5a1d147154959941a2cec62084c1160d255e954802492a325447d9494d92ae25644a68dd092b307e40fd8dd292af37fc6ec81f71c1d25460fe8ed2929b07f46fa494b87361bf24a4c07700a600924a3c29306392516544894398fa24cc7b849419b6236bc29d493f9ade35c429d493da512270249dc2a7101124e620e88db1881168e2e085a2925724ac40641e983d22d3a49bcc2d001e29a249ac9ed001e269a499cc7d001e2a22496c92d1a5924c60078c3c925b0c1c18490d68ee31dc48a8892b8aa620c2494c1d11635249e49386970d3a40d2493d0270d2240a210ccceb1c82086472448bd8a1622f2117cfc71eb608bc79342239e3a088c7c2492585120bda491c17b0f412486a9287ae923f12ec37e491d802e2702161c2c3123a39e414c8e80923b0a5c68b491582be1dac3b28212921f3b2473b82a31f110b6e16d830305f205aa485cedd20723a0a483c15f054e241ca9749099dba3f2c14c8f8e920f34c414c8dc0920b11dc62941b5968606d2058c0b118e1240e6c48d330532370a480c2d905ae096247fd6211d05235646a825c91e30a9c17b421384263b9c4788fdc91fb405477e82a31d2d23be4778f091dc20a6c73248ef91de3f5414b8e9891ef3c2c74d82971fad23ce785902b05463a6a478c2a31d1923be14c82a31d0d239e46f8e1f13dd238e0d794028f7f1a2c3df48df91be319c23989ec91bf121423789e88f7f1efc2378c5c91bb2cdc599846f1671236e58d8a0d196e2cea20ec0b30839236664189130ce9235616e825a91a7047401248d184b60bec12f415f854e057c5fc82a702be00644ed8a5f220e4cc20afc15f11a2441c469415f854e057c0ba946f054e006465a48d3854e234c468800f14a9234e0af82a728dd23461538b1111a2282400c8fe491a30a9c58348cb8b661922463c3a7156e009245bd4d3029122d618b81588dbf180c0f34689874e05a2226c6df089a1a6c34448b38afe102c16548a5914a023a457c5550d020674159812b288922960438497030e229401e83a702d24d0c3408bba9153174c07648a5914a02dc0c3889903592296172808e9143226485c489b8fa610da44cc2b90552430a429ce0516611c6e429871a8cfb2cc47028c60872731fc00783928cef4ddc248840925a24de42b08115099d008633b8021220e0ccc50c40218cee0084199867680430cbc010867c8cef2a1c1978021187907a60f48676912f07a4856409783d2025a444c1e9114919960f489fc81b707a406d40738cca01ca162c1e905890d461a880728b3b1674039488383d22dfa265c1e90995087e10f80728b27164c039487fa61e01ca26ac4d500e50cb61968072802f005c039427f83d209fa3e3c1e90f8d21e60f491d6856b07a415a487183d22fda42ec1e922b90e660f483988b07160c039485b83d257e242cc1e9267118860f48620858307a4160485783d24f2242ac1e927b1213e0f48cb88ff707a43fd440f881e01ca426c91500e5153e2a780729093498403948459dbe01ca2a2c54500e5134e2698072908307a47fe483f83d2371a41dcb6500e520d60f4953a906307a45c2482f83d257ea416c1e927c1209e0f48b88903b07a4b03481b83d2463a40ac1e9278d20360f493fc865707a4195480983d24cfa0acc1e902b120160f4927e900707a47a747f183d224a23f6d5bd00e51fa60f48d368fc707a43f447e183d251323efc1e924b11f760f49272893b1274039419b83d2066a3edc1e92b451f660f492468fab07a487147d383d241323e5d51900e51eeea4680728f6f07a44cd47b183d2428a3d5d05f00e51e9e0f491cc8f3707a4a28479983d24a4a3cbc1e923611e5697c80728f0b53dc039477f83d2523a3adc1e925490b3616680728e9307a486e474783d24f3239fc1e927b51ce667280728e6707a49a7472d83d24e12395c1e91a751c8e0f492168e4307a4991471b83d24bba372c1e925291b860f491668d0f07a4343402783d2009a2b6c1e90ad91a060f4908e8c0b07a430240fb81f601ca318c63100e518be317807284230844039420b841601ca19ec33d00e5080e1018072840f081c0394209841201ca048c09100e50806100807283b7076c03941df83be01ca0ecc1d900e502260448072833b07a40ce419983d20662315c62b00e518f631e80728c9b07a4326464f83d2193a04dc1e90135079e0f481e68c6f18dc0394197832e01ca324c1e90c910d060f4834083af075c0394085810a01ca045c08b00e519fe66180728c8b1914039408f811e)) (q (ReplayFast.packedGroup 6 0x136c2d585a9054e0c842ea859f0d5a24843b387a329ce2a0c0ff86410bdf05d44ac459f8f661ed41ab850794e22a0a26dc2a706ee0bda22dd3a912b110fe53481a5147d0e762f7839d0166320a1cec5ef0166177462b435d83564b7c432946b0e1e1724381843e86a7259c22d8a54863f430c2cf42ed8a7621041518d0885ab452c4e042b1889a0082126c5af04121f8c47141e38de21bac08480ec83830e7409a4093857a070477d95830286024c19e86e50ec21dac3b68f1b0eb2057ca99803b089e20c421095c103c6093418f835d127109363b0876b067a1d6417d8dbf16ce03e439590890042249c7e28fc90d1e3eda0f1c0930ec20d4c8aa8497049a03e20e0c0930ec21dac3b68f1b057a0bdc15e81ab01261d8437886eb094e560c0a28143067a1b943b5876d1e361d640af810901da07941a990db138209ec0e0892b0cbe102c26740ff802a12b407f94ee827b04f41764093857a1bf4253921b123e06ac09f811d0246129415881e306821ed44e0808f010a0b342c182d509b6126c2b08093194e42fc32f920a89b70af40d590d12ab10b5690d90c685630af437e812324360ac40f1c01706e6006417984210c421c8c0f181b304ad0ac615e86fd024606ac08e813f094a486c1a0821103ae0ac433885070f5e0b54361920b05c627041ae80f310910b5615e86fd02460b5400b837309b60064391825c85ab560c36a83410e9e08443d782b10d86194c339845f1382023c20e867d166e2cfc59e911b0e520b52283c66d00760af40d586af0b521bf408a811d027e141c2c189c0856300ec15e81ab0562214435d844901e6040435f8a9f0f5d1aee15e85990ff21aec35e87af2a4e0bda3fcd3f1057a06ac2d488e30f5e1afc249948286a70af43ac876b0ec21fe435f880b10a203cc1a9485191aa0bda1a9c1ab05ee235408485991c020d4a405c7610ed61fe435d85a90d7e0af477d95eb252e202c81d84930bd5202e07988d5271623423fcc7610ed61d6415e81ab0cda199c1a98143067a4c840808efb089e20c4210831f092e095407c44db8ff2005c01d837306ee006417986210e46136c12b47f98cce19b415e81ab04221dac2d795ff12ea1b2c1a08373063e14b400c81e88563240415847f785f60c0418388b48f8706ac0124625830e062c055461d885e19322dbc5b712a207ec0fb8f068c0718946348483189d111e3bc8775088e1eca063c0c728f600922fbc03d10f107060c881c08be7062c0f288e28b4b138c27983f515b1165628695b48a43148cab4436b8e760c4c3d7836a89bb00f445743c19e16039471b41c19e1e3acc0e08dda82fb05f44fa435b86b60bda18ec17d13990a867578f0d03823762123c1c11ff1086e03d809a83ab00f43e341d383aa0de20e5c6030bee02aa0cfc04b004905f60be819f03a6003c23383370395074e0cf817d001e057c0ba8d8b1391067e0be82a70642269c19b910705e626d44ce89a50e52214445f881f210e53444d9417d8efa05f44d74195832a235c0ba88c8832b233446b800f119103260ca82a701921f4c1054195819201142998531032a135c154868104060c720cac0c90d02032425391f9032a061c25680670b25044e10d81d301c2011c64b87f68193044c0cf80c88227044c9af419f854e16920bfca8704d228fa064d515048e00f427384dd2ade139c26e954107e603dc089803d169e082c8f78031030e53c49728533095a42bc0cf8575054205fc43b93b7019227020bfd2e5041642bc0bf803d033e165429885210ef217cc2538988854314c42908779094e33fc6b18d7329360f0430e417f8a6214843bc8533094e364c6828db31b562504150817e8be736ec34d85f319e918766bd82a1182917ce2f985330a42074c3fc87c30c3a25740df89408227202c1728113085e0a9c40584950f2625a2405c187094e12b42c9932d0572202a089c52f09ce148426e843707ea044c1f947e98a6613ac4e081690fd250b403b8420908334c4699853a839700640e547c7833a005a349c693002d052e4b581f702951ede69881f71af91e5e16382950045052e0a58dd08eff00c40f68d6a8ddf35840f68d7e8d2700645a746658426057a233c93513810dd63bf889a8347005c4ca81a30eba119c1ba87c7243610d421985f5824a2612233c995034616bc3ae83770df21b344cb4375932a005c1bb8d150caa068c3ae837508ce17d400c8017169e1bbc00b8859096d17d62d792ff2432435c3324467802e0ddc4ca86551a2a149c29c801906562644219898486eb006400b8377132a068c3ae87970bf2194432a8d150656005c3ae864d086619444c287b685571a7c3498ec505563e6a15fc651213e21046f2875321ad0aae0f88ed883470bd400c82bf06ee005c1998995169e10cc401837505e6119c99082ab0ab6068c2ed875326a223d48d142bf80320ddc4ca80170f521acc17a81a3002e4d4432a8d15071a4d3415f85f48ca31d8c21a864c8557005c30486e7281e19440f582aa93330ddc4cbc375062926561bb80aa894705f450b84a315890c9605f85870825068e4ca8323064a068a061c0c313b526564bf8cb513b605d44ca496589d6139c256896486670ccc33a4995933a0ca44e54991969e005a4c6cb4f186e10d403c903f0ea621024c5c79b0619260e03d885c930310bc5a740238046) (q (ReplayFast.packedGroup 6 0x1a6c7ca443f9f323fe434a900086ef01fc06180ab007a005c0cc82a9132d0a3616381aa8187030c1468998824f00f42d9898c81870ddc03f934300f61a4c21a8433051a005c00c898505ea441c61b8127052a030a1bbc07b06fe005a146c1070552005c3908107820e0ab400b86cd05e60a3400c880286271a6434f8f9883470c4c86b410786ee1a4c21a8377020e1a4c21381a300f60c4c26f844321ae13c421f444389d610fe00c801710ba10840a441a3a20e068a083c5270a6e041c18881a305e60bd4368437785ea0dda1ddd4b90a3607f40fc8f9c86ff0064210437780fe005c00c84cb169e441c1ad839b0ab6182437181910a350d6e03f8017169e132c061ccb512fe0e6c061407f86ee01fa161c03d05161c8a108c4e7095622a20aec8e711be0cba03fc2a706420b0c03f812f220a190203fc07f02ba1eba0cdd2832b6905764e0815d083a2cda0aec9c100fe0d04108819b02ba0d6c337936886b701fc3da415d858605d403f8b3d0682057c59d86dd02ba0c94620415d82be0c840ae43258a0a2ccc4e084a70a16023c33e840108c6524c433886b22c2218c27d8b1b2a4a33043298bda85fb19cc9b442c38586452c6ab42c38f5e01fe03f833c849f10744e041e588f2241207fce9d188101fe15382e505fa10fc07f83770eca1d543b3876103360794a9982c300fe0c0c180830508861f5203fc1e5007654cc15381ab049e0c1c696857b00fe050c41580f90ada2d9c24b8d2b0ac63494346802080ff201403f882a849f0a9c0f2803b2a66110c495814310560c941ad80f91292093c647435baa6600ec5b3842b02510c960a2809c85870ddc38141e582be07942b28b9d06fe0a841dd8cf70fed0a863f782a703560be4368828d25b2179403e832483cb131c0f2880501e63374a16920d05420c0c18082f90faa1fd41ad93348543057c16183bb11de0bec395869d242a1af401041e5854e06ac0af81e5077633dc68c807b060e1fdc3ea84b50b7603e435d8b670cfa48cc30b82b50041079615381ab06060c0417c84430fea4cd4227806300de0a8425881e50faa482425681ac889f1fd4a1687d506b70d6c0f242fd86ee1d5414c82fd0fd22d3c31089c106c6564c9719288888734440f793ec86d30be414c42d585f60a6214dc823140d0a668a489c081ff0b541bb87650eaa1d9c3b080ff0536057c7888e671a4e34a414c83030faa0be4aec8f0106b712c4150cc711506452447c429b8ec21d9416a815f01fe0a6414d82a306021fd214dc7610eca057c07f82d505320c04a15429985360a647ec82971d3d0a6615182991d110a6e7888e6705363b8a07fc2d503361d843b387550eca0d6ca99815f1b060cac406903f00760da40948b67032203fa094d4e72b8103fe15381ab0af6057c6c184370a6e539c0948145096a0fdc150923b01fd0da61bb87672a661d540af876505aa1d840cd835b1b060cac01d82a7035620343ea842b02aa0a4cae08063102e10fc6ec8f0d1e0e0f2c1b4443f8322057a1b4c41d165d0d6ea99830506020c0c3ea8d591a5207ac6ba4305854e539c22742d5854e0b92111ca15001e10fa091c12311a508760078a46842f088c10e82171e8d07967688f0103de3af20cdc1e505f20d6c16a86b30d5a0794254819b06ee14f42ea83050602136c490844323fa24043b3833d1d76116c25187ef054e0da2251c81b1179116e22182a70356175470080ed229204241b4c56f0bde128a1adc2d50d661ab40f2853d054e06ac1ad856506d2116c39d84430f424cf4181830125b21c3c38981af282e148403b855f26a5116e1b4835b05aa1ab40f283770f5e1d5419e830106064b643108b4f10e64b8c480938b04b10da617c81e486b70ddc4e042d586ee1ed419e83770f6a1d9c15387b32746079429e830305f20b5485481ab242a1c3c38994170abe20ba16ac2f909d242a43cf41e586ee116c0f282d50f65079622d837713821bc425483770a7a0a9c257852b0f5e1d540f285c70b860bdc1b4835a83cb0a9c0d580ed02aa079491a452b8f460d0433d859d176912be09785650d661ab422d86f10952066c1bb853d054e06ac0af832122961ebc32087670eaa264c16181452a6640fc7b7834902be0a9c16181e90d5d116e15383770a5617542f682f70b3e116c257452b86ee0a9c356852b0f46248417b452b86ee12a435c87af0ece1d5438182a70356175419e8737028600eca99928301f2026c2bd82a703561c9408e8e25089214ac0598b3f166e28345998b2f11ca2bc2392c2a70e491cde15385d5098e256448989448e4b10744ac4703854e5632378c4a906ee14f415381ab0b0e42843d787550da6127c17b44a986ee0a9c5a284a90ec21bf436686c90f6a1ebc35c86ad0ac61cdc83a82fd23ea142c4e08341054e06ac166813109f201542a746bba4a217ca040c08102d11abe1038e01207516762ce83012141183659b84791661066e1bb82a705ee04cc30686ad1242066c19e460d8bda03249d18e1483370a9c0cd453d89b616ac2bc8577054e06ac0af85d506ee1abc22d853d0d5a0d244908a8914fa2a1439286e320ca11a453f9263150114f62ea83770d5e116c2f684af950e116c257815f054e2a2454285010c1a54b429e810b114e21bc2ac8913090a508449a895888b712bc0af82a7098224cc22d46af86ee) (ReplayFast.packedGroup 6 0x1fc3d78f5682bf01fc0208378827f01fc2d4804f12ea0c6209ec07f015601fc5a7813d00f6108461b8797007e0c2c09f8bbb227e270209fc07f00f6257c3f584210f2e2d3c09e842d20a60c4403f836b16cd04f603f84cb00fe04a4020803b0f2e0c2c1bc412980fe02aa089c89301f103fe28592ed03c102a681f885c8127085c117407f80fe1fbc049409d80ea044a049c093002e23c203fc093002e01fc5068093002e093a03fc093041601fa040c4fb163501fe0498017128a024c00b8081054e06ac03f815f064204a42ea84c10152027459b8b3501fe2cf436e8601167e151419240a982be04a42ea84c114e2024c00b8081011e02cc049801702be2cdc5988b390a861414306931717222a944348b1b0e0a207c59f80a906ae2cf2094c093002e086403f82a701fe04a437e813d1c5a3c5c0e390328253024c00b88f100fe086413d84a70a1651e4049808104320a9c0d5807f0142197c16640ff81260cf204ec093002e244a049c2b3040e027409f809300fe0a9c97280ff27aa0e9207fc129027e0d0415392e5122a1dac3b78e85013a20bc040815f0542107407f86e31286286a094c13f06820a9c972876b0126057c03f890f1e2e07ac485409d827e0d0439a807f02be0a9c2aa81e925ca109c3b58129122a0c0c04e90d705da3702094c1e9086604fc1a0876b054e4b94040808d0aaa1cd403f815f2a660c14094890321ad07a609f83410e6a0a9c03f91511012081a0bec3a7230504fe00c8081827e0a5c03f82a704260a6c4e082990aca04bc48887ef2b06055417f817d03e654cc0f4833d0dfa52fc2858551010107ce17f82f90432024c03f815f054e50b40a4950916ce142c47b86fd01d60cf46f98ddb03e638aa14dc213027e08641538b4f067a1bf428589c1025e055494485990291084e09f82a305360da409f829700fe057c1098dd50b3224f2151c13f05fe0a6214dc13f052e01fc0af829b0aca04bc82189110fde055417c817d120e2d9c95080ef12110a6e09f89c0852f01fc153820b10124b941a08b4f0e6a454209fc2b3002e188440182a7052e54cc990850b04320bcc00b807f02be04fc05081911a6653ba14bc017169e01fc0af82a7040e0cdc21a84330322261437e82968433057c10c8017032208641b982a7035600cc00b880502720acc1038693085e024c03f8f73028638dc1e08165052e16bc3b586fb0ff60d7400c831c852f1a4c2198f031cd610d47428aa11e2d081e049807f2bde081caf94219852e050c10c80f10536430c47882a7035601fc0e7941111090a6e0af829701ee050c03f82b3043223dc15381ab00de018c17b841d166e2cbc23a8b3120a206b210cc29701e20a8c15382db05f20bdc16c809304ae01fc153841d1c2e086414d419f806601dc0cf429785460acc0198143054e06ac03f815f05ee270428b82db039e0e240be829701c623fa151c2b3028601fc0af821305460da216ad2c91f490a8e15182b302860a9c0d5807f02be03dc078808f11e6153c037841d026a2cc459b8475165d0a8e03f815f02860acc10983030126243c15382f705b20b5c47e913f121607ac15180f113810a8e049807f04ae057471b429780fe32c40af4207812601fcaf795d52c21024e049820684030ccc818902f0d223efa0aec22502ca2bc209ec2a71311027603f815f1b8621041518d0a8127080404e813d054e0c5c966809309d904f649d8301052e0a9c18b82fb040201fc49d813d06821dac96684ed1b7e1db4183830100f60c240af853b05aa23b4211831f11ee057420e88dc863f0804180807b06120a9c0d5807f02be1e9c18f8021011a237c47b42d580fe057c5a7841319de008413788fe827b08041a0876d0ed624ec03f8301027a16a4361829706b20b5209ec20112760c5c3b5830105f60a9c96684ed06b61db403d8309035601fc0af86ff2a921b2416a83590e361afc2b69233011a0c7c09e893886b701fca6e815e86b31f7424b849119ba48ca16ac20105a90c5e1008341062e24ec03f876b0eda36fc2538309060e1f544c24317894e24ec184820100fe0d0418084bf0ed60bec1838dbf062e024c0ac420184020a9c19b86fd00f6006461b839b169d0806100807b06fd0806159830100fe199204ec359054e0274100830900fe0d6c390915086b702741a0820086b34d7c04e414594fe2a2441c8a82813b0c0417d8359067a075c03f815f1206084c1538143028a452414c8b830142107493e84a701390d6603f815f032234c4180807f02be240c1098309068224b403f82a70ee10cce28a8fc50d1a1a6c7e4429780fe057c6c38d31052e3422040c08109f10bd640987b9262d0a562c08579041e19fa0fec57d0b16191c31241079cfe39ec0fe8e5e818716bc057401b80361e6c30281570a7502be2fe8648815b059459c4005815a0014057404180fe01041bb84a9020e01ec0618359052a14e489f429580fe0104254810725b5030e00b860525b50106254837700fe030c00b82f5095e006403d81070082108414a835a80830bd41bb80c300f6006403f8017066630dc5a7855b0bb60e6c020822a895f006403d8107002e01fc3d48421186e2d3c4a587968953005c17a82e489473d4c0fa8f9488b707b46f8444f80ee1c8c05b8024888709e431d81fb03ea1a647a9427988861a7413c44439fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x3840e48235032a3fe4101883b0b5a534c7b382a91d22060c03a90e71f9a00a40034071815a00bc3c9807f028e05047cc80530ca636546cb8f6700e23fe40df8f2f009a572c46a94ee80e301fc0a18e91028e02b401e8141298a400c0298e511b2a365c2d6873f0f0e439c6bc8f6f0fe63fb41de838a80a701fc056807100a6383a003c0070fe5014e03f8f9900fe00f403b802f1b2a365c0e481bd1ff23cbc2d68bbf00a64e2c4a485c729a60b8c17081370bd60fac8378bbb012901c603f80ad030e00bc025803700e201dc0cf8f9901b23fe41f7807f015a3e6403b8187033e03647fc821f0185036603f802f006e04b402580710a1a36546cb81bf1e5e1f5ca7792c90b7e0ebc7d240c380fe02b40178037030e067c096804b00e214343298d951b2e16b45df83df07d24a2c08d84f915622eec09594271c021b3c07640ad815a01fc7788f99015607140db8ff91cc23cba056c07f1de23e64126807f1de23e64061804d0159030e03f80d91f323bc413e80c281b301fc0558f991ca2194c0178ff301ce10ec06c8cf3042627a206cc07b005e4afa056c1b71e5d00be03f80ad030a39447cc80fd200208a401780d91ff210fc0e281bf03923bc47978e0f276e00dc2ba824e81b301fc05681851ca23e6407e9001045200bc06c8f2f04f6383c0db8ef10b5a00dc117824f8f8e2f5206cc07f015a3e6401785c7276e187c70781c31de102b603f80fd20023e6406c8ef1015a1a5c7f980f7049b070c70740ad80fe03647788f99015a030e0e28ff8815b01fc06c80ab1de23e640c28e51005e06dc0e18f2f1c1e09146808fe32a52030c02080ac81b301fc0c28f9901fa0364797825b037e087c7fc422f80fe1a5ca668ff2843f1cfc10140d980fe03f47cc821f1ff210fc0e48e0f00fe01340c28e51005e36546cb8675028e05040b280d929dd087e017861e81fb01fc01780fd1e5e087c30f807f1ff201fc07e8f2f0b9a3e640c28e51005e08bc07b8877276e3fcc061952904a21a7c02080ad1fc508be03f8f990392383a10fc07f01fa3cbc055856d002e01ec124808b005e30e47cc8625030a39440be815d043e3f8a07ec07f1f3203f40db8ef081fb03f4017887a843f1e44802418581e601fc0c280c300823fcc7cc802f11b21a5c18990011ff21704840807f030a3fcc01780c3008223641898ff90b563e6434b90010b8218946ca8d9707ce087c21287b30f6a1e341658e210985087e03f81851fe600bc061804111b23e6434b90010f661e243da807f005e010446c83131ff216ac01f93570ef201fc0788041005e365483e949f0a122e043d99163198225c20c2c07f1fe606141898ff91f321a5c80085c101860104312802f1b2a1ecc3da90990f122514059821f017e0a2c907808b058602aa10fc8dd0c1a2eecac94185818600bc0c0c04111b10126498832e805f01fc7cc807f0092383c1178ff301ba00bc7288185030240120c2c07f1c1e07247fc418180fe011c356900108760602017c07f045e0614017818904a61af42e38e61216201dc05585ad0e7e00f410f422f80fe01241178e0e830b01fc0248e0f030a08be126822e846b01fc0e481c31ff21cfc778418580921f3c017418180fe070c778873f040608d47b3404981ee012206cc2dd1fc5012603f802f009a012435e9389042a34042e38ff320023e640c2868b01ba03c4728843b0302235406c8fe302ca09d4a3e8004830301fc3a3824e809301fc017804d0312061412993a71a0e394412882490ce63f8c055803d01ee145c7f9804912c20662024c165002e3642017c07f030a3cbc13d8e0f005e3fb49b08048805f01fc797802f01fb01fc024cff9037e3e62017c07f1e5e00bc77881b71f3100be03f8f2f04f6383c0c0868b01ba1d1caa08f9901e2080c728822d1ece01d4024807f06f60aa415c8fcd1d2203f401787c1100e09d213dc07f037a3e62127c85b0155093603f86b92009061603f81851de2093470781c31f31093603f8185011e3bc47cc81c5036e06447fc8f2f00460bc46804185811e01fc0c28e0f0e7e08be7fc81c91f31061603f87471ff2401402088a5092e3fcc3408fed100a0f0c8b78185165d084e02080c380fe4012027c07f1111006603f86e50b5e00ec02780190eae1da410988151bca030c2fe8d151069084e00c87570dca084c10b842083a701fc0e9421980fe345432a832a842f01fc03d80791a2a195486b421380321d5c3ae86e500fe047c9f9818b010e10bc10984ad0202367486b421380761124108c1bb01f1047e03f8f56803301fc02786e500323d5c089c0410f69013e089807f0dca013c7ab411380760d5400c40c380fe12ac32a818b0bfa03b2027c07f0eba1b9400c8d150caa044c02780c282271d742d785870bf218a440684bf0df1030e06182bd0355030e03f875d0b5e193c21a84270dca006432a8d150d6e00ec07686cb0d9240fc195853b0202009415e891f1126553c02a80f8809f0af490d40198b5e062c2fe80c300f64fcc327842f084e10d4027824d084200643d7404f831601ec01d8421023e143c02787010d9212ac37284bb00fe367403d84210316133c05c8112823f062c2c0866d12c61be490d84a7164a047c186844904bd082e03f85531886137c01688831a29081e274821083e73e7c7ff81c91c2507ae39580f883d3) (ReplayFast.packedGroup 6 0x18d600b805f0d720b442ef89328c5323a4150422f802e08ba160c02f058207141b44625802e1cec39a87af0625052e11a83770796052c2f441bf9c92396c0df8e3a8c2f0d0412783c504f5182603b95e2841b118c1064605802e29fc0078c608c03005c1918d568be304c48594353802e0d4a1e8c01707a117be00b8912869f005c4e04101802e061c0c5810083a700fc1fa415f802e2512020c8d9002f005c1a7815e802f17bc00b804100f6074c0f340418082005c14893430bdf005c0af8041069e166e2cd81f0862700640f8c5ef03ab07540f8831283ab0754a5a45ef83f207547e24295826e0a0203fc07f052917ae03f8c108bd301fc2f8444380fe110a13cc07f04f1041e03f8106894701fc25141fd80fe07f21ddc07f0775179603f8624855701fc155414b80fe052a2e6c07f12bd111e03f84468b7701fc3cb41cb80fe072a2dbc07f12d1167e03f895a8b3b01fc4a6459b80fe479a292c07f0a49166603f89468b2f01fc3d8455b80fe45122a7c07f0ca9151603f89528a7b01fc2db452b80fe192a04bc07f012d08ae03f822a810701fc041429180fe0a42039c07f00e50d4603f83508a4301fc40c44cb80fe132a28dc07f10fd135603f84d4865b01fc196400180fe00021c6c07f0719145603f859689e301fc2cd44ed80fe586a26fc07f2325136e03f8dee899f01fc41d44c380fe1cc2260c07f24e112fe03f890c845b01fc11643f180fe0fc225dc07f0f9512be03f9052895301fc611445b80fe43ea222c07f111d10fe03f8794883b01fc603441380fe44a21e0c07f29b10e9e03f8784874b01fc8d543a180fe4fa21cec07f28490e2e03f8d22871301fc68a438180fe48f21bfc07f129d0df603f8d9c86f701fc3f5437980fe4f2a1bbc07f26a10dce03f934486d701fc8f1434b80fe0d2a1b4c07f1d510d7603f8f2c86b701fc777435980fe1dd21aac07f1e550d0603f8fee867b01fc7b0433780fe3e4a199c07f1fd10cbe03f8778865701fc3b9432580fe1dda190c07f1c990c7e03f8ff4863b01fc7cd431b80fe3fea18cc07f1ca50c5e03f8f30862b01fc68d431380fe3bda184c07f1de50c1e03f8eb8860b01fc774430380fe358a180c07f1ac90bfe03f8d8e85f701fc7ef42f980fe368a179c07f19bd0bb603f8d9e85b701fc6d042d780fe0c6216ac07f1fe10b4603f8e0c859701fc7cb42c380fe3bd2160c07f1e3d0afe03f8f94856701fc77642a780fe382a151c07f1c710a8603f8df4853701fc727429980fe38d214bc07f1ec50a3603f8f64851701fc7a6428980fe37aa140c07f1c8509ee03f8ff684a301fc7ff424f80fe384a126c07f2011086603f8e5483f301fc7cf41f183f2001a0f1c1e308b637fa0f1c1f503f637a20eec615000d07560fd82d083a715dc0ea41c980fe1bbc6d141379c8e07d471e411b80fe074c080c1290432046c21784332a7a04dc0e481e3025218fc0ee875d0ea6040410c842f02360934127839d03e1093e12781ad104e0f42080cb25095a040415f424f92e625dc4b680b308fe2cba126c42f046a0f444568ae0848f12b40a882be846b01fc75f41f180fe3fc47bc81f11e0908be629800f14f9085e0078c66823704a40ee87530432078c0e481370156085c2f6875d011a53a43a98433023504065928101045d046e5928381023608be3f882c68433078c0ee81290ea618fc0e481370aaa01fc2178b250caa3afc10c89c1131a04bc8e78444842701fc0aa836306350616591818483e704b401241c983ba04a431c81c8815701fc21780aa83c701fc31c80aa8393078c0e487b283a701040e941e38082077603f81d2839301fc0e487a503a73d5c09b41c985ee01c44e0807f035604dc055872f042e023403884330caa158c86b842f180e0d84a92831502ae0a2408285c126a20e041ce41bd883a236a09cd2c90312252409c41b9830627020c6c18d0519065688181e305ed06160d7879e83070df44b6417b811e247209bc6450251006603f801901ce3d5c42d80a081fb4aa40dd40d980fe03647fb401980fe3d5c2fe818b00f6039c34980fd0b4e171c09b80ed124a006207ec07f1eae15b407386c101fa07cc03f80e71eae15b436080fd02f601fc6ce860b286635f476e83a1038e380a0bdc1f71bb6072478741378c9e03b4013939881fb03dc16040e781ce01fc31e8435085e109c8f386350c5201fc7ab818b1b3a03d4186807b01fa0b4c42e8157037503f6336960112c6077207ac07f0f6e3682073c07f0c7a3d5c073842f23ce02843ed8963163e09140b780f5011a270207ac07f1eae01ec07c8c3681cf01fc00b86931eae18a40e940d9a4823eda00cc07f00461c8487780190f89030e05180ad078a37cc0f68e02815b3ebc0f68f7681473edc0f68f7c80eb083c0bd87ae80e301fca0e405380a601fc03881c90bd101c603f8071037a3cd43568f2c80e301fc70986ad1c19014e03f8f9f1e3e37d43568d0e805f01fc9a68f97036e3bba015c07f005500a602087ac800f01fc8028041000e00bc233400780fe3e64014807f000e400402980710156378405180f5037101c603f8053005e001c80090051bc23cbc03b87e70896189403882471c1e0b540cf407180fe014c00390011f3201940748e0e80a701fc1408f988053038c728400780fe014c72880ad005e3e640388e0f008e)) (q (ReplayFast.packedGroup 6 0x5c48c4373802e25b21b8c01715010d6600b8bf486a3005c5e7434d802e2cca1a0c01718cd0cce00b8c70865b005c63f430d802e2a1217ac01714d10bb600b8a7e85b7005c54542bd802e2fe2152c0170f650a1600b8a3e849b005c5064243802e2cda108c0171635083600b8b3e83ff005c58341e5802e0dc20e9c0171901066e266825a832706240c3882a831f0a142cc413d8e0a1b6c2a3872927f24722059c445205500b621980170d0200b4059813d0306149c01f812902aa063c1b9819301e21f8401586010046055c224856f10460ca40ad82610726041c15e84ae832700b4215813d030601e40ab8210831f04a429b852d0a66149c186413d805a01e44b74121802e1eba059c017083a00b40c18681086604a421581210cc61af4a14838f294604f41dd815f02aa02cc4c341218a7214b4299852702b204843389244830710cc2f241218a7214b4299852702b219c4471410d86520e4a016c02d0d021892016c433005a173425380c9212d00b600b8433084a10c429d802d0fa60dea035d41326fd018600b8182808f011c00b8a0d166e150c4e0808100c20bc458d810d032612642ea815f00d62e4400b81d280d7005c4e0806f0a1a0bc458d8c27141a2cdc2a18919024a4cb48b1806b1722009423191f31665043600b8061024214344e0806f184e2464506808100920004306819b07260ca40868b35024a4cb4166410d802e2704506818f166d018600b8a0d00c2440c0f2839280c3005c117815f0bbe020459b8475141a270462086c500c22ccc08691a70092056c24882d515ea0cca0cdc017166e440c6208a0d138202040c7c15f002e0bc458d84fd1ab621ac4318c2922fe01242ea81928243005c506818f166e150c0ff815e821b005c6208d5b10d620dc434883d141a150c48d8917045e1b148d390650832106c20184050c2217744bc83ad0756043436b815e808f005c5068b3713820204a378047031e083400b8a0d008e150c48c87a302be2cfc38292ab166a142c2a9824302422a9436a85d50bbe567c263822f072e047403784990335090e00b891908c611d4599822f260201bc91186ad1b960ed2106c017141a02044e08047031e2364306801711b2283459b854302be1ecc2ed8b9112b20d5c58d41ff802e270459b808122060bc458d81ff11b2183483941ff802e0bc458d81930baa2e440e9c81b08c6022c5b08b328327005c24c850d00de0bc41218c8d24ce0ae40c9820d1665063e00b8919166e2704040854d0726044c0af87af0a0a0794286806f0932063c61382f11636074c59984630c362e4404585d50335074e00b84990e2e0ebc0e983b4831f005c4e0806f0a1a2cdc0af8505123251bca1083270dba042c0c7949316662e848f98c5f0baa256405d8122831f21a4435880f10c60a9438e818f0baa0e320f2c01702be2cdc040822f17a221ac431920116360bc4a3786dd2a85068600b9392829b005c546800f1901020600b8c610c0a214a023c017004606ac023814d02b60c8c04081e5173a452c98191490c9e320463383430cba005c3f78c2d0e1a3cec04f930318ce057c2c687d118e2462c0d092b90baa0ceca95822e83cb005c04086e8837b005c3744081802e008c0a6832302b6011c20a81ab001e05d439a8081037a012423c81e5166a154c5c9835906a21b54084815f27ee2c6a0f2d0f702bd06f6037850d09320cec422808b0d8603e42a98b612262135c21f86088103005c11785030e6a105419a91a710d62cd4431855300e6157442286d50d1a02040af414d802e011c0a6800f02ea06f459f81e5045e057c19a886b10c61c148cb41e5802e10540d5850d00de000424c827b08c62ccc2d09301075e178c1a4942107ea130c94841bd802e0b6c011873b03ca14340378001065a1264620827b037a118c0998715139e2cca0f2c017082a08bc281833510d6218c0f283570aba2c6c36a84fb02bd07961a08c40829b005c0a6414f80de08ba023c01700460e4c1938047029b07fc0af891322962cda023c01703ca008c1c983270356003c0ba8047167e057c28286dd049a52a490d814d29260cd4599822f069a16a4980414d802e1b74435886309f624a2023c175064e0bd4023822f093209ec2b388bb02bd011e00b8327049e1ca4007891b122e0bb42a684750a060cd413d886710d212448b0883d103e2ccc3a6874b0a3a481488e884b0c1e186436c814f029a196c023838685eb01bc11784750d2d07960118393064e079417a4393802e0e4a17ac017009207fc000864102ea01bc59f8b3d045e140c17a41e5802e01240118455000201bc0f2869781ee09ea22ac017064e452c22a414b82961a561fb822e831b15f40c3858f0df20632349c5230a6a0c92346c01706ae04243d983508cff11a4ac8406b8a1201ac8e04675802e31aa2d6c409062f484c117422184420c5a2a2c5450d6e17a2266d429264a171c2d680ec87e313348bb423b853208ec1b4432d8f461cbc88881ab07e10a1e00b82171501033600b8223019902de143808b016e0cb2339c5b30c8d05fe00b817e87831964234845910c2222c2889161157508be00b83c1045e55920e8c01703a2402c3da43c1802e314a1a0c3bd082a0e141e083408c2f1acc35a86168ccb0afc15083c5066d195607985148c9f005c5e9800f147d192e00b87b50001) (q (ReplayFast.packedGroup 6 0x14ac04b815f01e60ff43438c4080ab005c150800502d204e4008805327ba1794003808f010a015411783a7067a03cc04e405589321652008c053000a05a400b813927ba0a842f286b90e7e133c94180f9011e4aa40088025078e01540af8687069a05942869131024a4cb20b2c537045e0e9c1c08c410a16190a09cc129071a1ae4153405380a6001421f801700a6023c15080050bca05a410181390d721ab42678d350b06057c343816501e201bc0cd41658a6e507c6138dcb069a14349048c41070208ba09cc0530406005c04782a1000a17940b48007027205940798499045e02760af86870bbe0b2c146829b013a0b420b2c583067a372c8fc413982d2005c00282fd0bca03dc0378d35045e057c34385df069a090c23482d480a7005c15080050bca05a400380530e7e0664340813901ee01bc117833703de0d841444139802e0a84029819d0aea1a040cc873f02d20cf407986b1092e0bc440e935f270d014e00b82a102d20014094807b0136125c02982a702d2001400b82a1025201ec04d849700a61ab40168bbb0bca17341bd82b501e204e412f81bb025a051c25a928b05d2405a09cc5c716a2405a029c129005e15b435e4017869e04bc2b280170066119c0b480050bca09d495f8053033e53c489192c90a1a124c09c81650d5a4a2c1ef83e9229a15cc230878f0a2e0484905836a82cb0b5407782ca8273448c24985e5033e175435e8af904a6118416088a11145014e0978467026a019c11780530d72070c04ac5df02bd014e0298165057d014e07780e50501005e2338169002e00fc01d8053025e0d3a029d1cf045e017c0af85df05a21ae40e2401788ce05a41a78017025e09d404a8c370322014c35c81a280a705a4002813900a61af44268635045d04e63eb813884eb004c03b81348347068c13a42a78056398407c42a182d20014019803d071a00ac09486b91cc22ec210dc21b0251070e16580e3053505a60b4828b069d0646278846682d30014003804102d2057c34385db03220b441c68279059603cc137829b04060274146419181ee09e20b4c19102d200140af85ed0d0e0a94325872f03860cbc86385c7008e023c24a84dd0055070e3438555008d064603785ec82d317b403794e902d200f439f8bbf2b9e187c04285c51132231a0b4c00503221394152864b0056171c15b90c72462137c0b44191825e070c47a8005025200ac730819102de0bac3c7931c83870c5417981c3060506462b28d9b027654a46574005800a064214cc5db02bd00be01782c106b9058e0b3809b0ca219341c4854f0ea640fa002c0050302058c07b806f051608bc2ee85ed02be0b54343847f04850a2e8a582a482c7058c79d834e82c700149a18163100a3244322811284eb0afc07582a0838b19940d1c0ef01d20a9a0c8d34302c7058c9e2802a82c74d0c1c64005a6861acc002816301e20e320b1c00500ee1acc9a1846702c603bc075830306020b2c15080330096448c28682c103120504a7795cb0a2e47ac2df41638d6e058c15f416581c60c82002c6ab0d661adc0b1934306060c0415f8281059603942338bb101f20b040c4804d000a082403d885b0526068c25a400585020394233831d08761a2c14585150b7a221c3e482fb0009058e35b86b30d564d0c1c68163038a0b54077819108cd058e3599343071a00bc35b86ab05660c241b480ef009a119c078829904521aac9a183090d6e0acc14c843b08ce1acc1ad8163060e09d410441638532119c34585bd110e1f24002868702ca0c1416e81b302c619d213ad34305324fcc1228b9d060a059415a834c83234d0c017868b01e203740e2831b05360d740c4827503220ddc011836180f603f213ac22904ea08244008d0d05190cde15f82cb07860cda1a5c6170a89044619b81111f590cf61fb85e9045d0c9e24c822e826b04d43344317849a0bee343815e85cb0dc4237830c85870ebc117415d88be11dc18b40b786c21cec09d816f097e0d2c05b40b1808202c42a0800f02ea0e1c023841d0726057440b82f1011e115437e802306520b940c882c282bb01040078175008e10741c984970a8608bc80591e106c25494178834d0ca6008c234867f064e0afc0ae82fa85130cf414b83c507860a2414687470d6604a22a0c7ef0bde0932058c041229602c420e85ef008d02c605882db87260b6a058d14b008215043438211008e125c058858d10d6454c11740b18a0a4dac22f86870a8201041c3824d04221634117936f069a117c20492d1082a19dc0588cb700464aa40d6458d8d0e08443838387082a14340378817011e1154058802d07ee0fd4aab93728adf17bc0af41b98bbe18ea00bc0170371085e00b82168093005c0244195802e06520a2c0170289057600b815c80eb005c03a41e9802e07a20c2c0170309082e00b820a8447005c11140b1802e02c22b3c0170cf9157600b8602888f005c2234467802e119a2a6c01712a9151e00b89368a73005c4114537802e2cc2296c01711f50efe00b83be8a3b005c3df44fd802e318227dc0170add135e00b8bd2899b005c61644c3802e263a248c017167908ce00b823288eb005c9cd4463802e211a22ac017130d111600b879e8833005c9d14405802e45a2201c0170e9d0de600b837885ef005c17b43b5802e246a1d6c017122d0eae00b88ea870f) (ReplayFast.packedGroup 6 0x7ac06c83c50302206c11740198146117c2aa87630032166c08f8b4f10b60104947819c81b3067439580bf02ba159a051c55503d207ec0e181e903f615543b1827b01b2028a0fdc555169e149c079928883ef0a449af81f081b34d7c06c41c3838614f49af81a103f60dfa0f4c555169e057c343804683b7003c10c41a189460dfa0ccc21d0665063e1a98006801b076c0064161888a0a941dc411581d2037c724410583420832081c0dd069d031e286822e80b3065c31b8128807703b408a818e801b04a42bb857f0b16161c0fb803b001a005424e84d301f6016407b8113018d01660e5805904b615fc0b0887703ee03e402cc5770afe162c0068015025206642c3849d01f6134c01d8059018f48346cc40598b16161c094857f01f612740894015801a07dc2c3858b0afe04a400a8077033203cc02c84b7013600fc61086b30295016600a81f701e608d40e580b9001a058402082ab06ee4e2c1b28258802b00340e5836504b9003602c8041002a072c063800d046a0aac1bb400d83ee005400681cb0b160b3405c908b01f1031e02c857f217a04a202cc05902510056094801500b318ac31381e8802b04a42fc85870b1615fc00a80fb023e04a407d875d0ca2111a00ac1f7039604a4217800d007617ec2c5861d059a022c04280c7265a126a006c03b025217e42fd85870b1615fc00a800d095a016408182130b320a4c1418105213e00a4685884105f20a744be4105802a15fc0b081cb270e04a421a858b0afe161c02c81991b96155a081c5870b1615fc31584b7105d016607d8105105d00ee09485f90b1600ec02c80150206166202cc03b03ee072c2c584ff06ca00ec09485870b1615fc02c862701f604140b1c163023d01660e5803b0b1607dc224825b02c2161c2bf812902be1c640f48121093a0b34020908b00b242f42ed8cd51b6a553a0fbc1290bf2084c1a741f59cb2038c7db419999222014318416183960e82083ce292bea3c3a07ec12903b6017602e859d025201ec42e85e501f90176094807b00ba00fc04d84cb020e014c0fa405d820e07d4083805d02420c4a02ec16100ba001c08383bb22962ba42968329030a05d4196416180ba001c0f5810702c207dc1058199045e07c440d8112833306640fa420b82c215442fa41f7825201ec5a784210aa226120b0c10702c207d608981f083df05541a7416180ba001c0f5816103de0fdc24c8493169d07be083812900f616a437c94a30d9207bc0f34161845e0f241158161045e0666105831282c345ec083c05d000e17340948b250e6a2e040b081f5045e06640f583c90456041c37986ed2092168c2e18228820f04a403d873517020eec0b28027020e01020ccc199240e05920fac161025201ec2f281f7007e132c04d8041092a07d42b8873303ce436c22641f782c204a403d805d0b9a2c940fb80272732087c1fb82210de6168c559822983ea375c2f984450ebe262a110c05d000e05840fb812900f6009c02081eb0e6a2e041dd81078a0e12c41378106843f04a403d8027169e03cc10f82c706164b642b78046843f07c42e6875f02be0a942f787e5008d07de39a85cd164a059437986ed03ee108c24a821ba7be0d3a0fbc1290e6a156c2aa85cd0bca2eec21b83f71166157c3cd85c111c60a920b0c1290e6a017400385e503ee00b4254852103d61bcc376820b045e41dc24981610a1e1e6a105c3c9078a08ac35c853c83ef04a403d805d000e2d3c04d803f03d607dc105421982ea011a105c05d000e04a403d809b007e07ac5a7853d078a1b8411741f7893208bc1e4822b0d7207c20fac2a503e107ae1ce81fb03d507be201812103e107ae1ce81f71e0104461e4811103da07ec7ba41c587960f0c70d81f51bd906de058815e830b1244194824c813b3ea41e48fb0805723d415290db0309001e003809d007e10cc2d886e7169e20b404d816700f201f40d1802b2505068e3268815041e082a015c007013a1d0c2198499005505a61fc822e826b1944123844f01f210bc30e881d01361d4c5b48134813b02740b4419d8a3a13f42328340832300f4941809a813b0274003834b045e12640b081b7067a4efc189409d88ce068c4c0800680571adc04e4007800e119c278802b007a001c391402b871a001c310802b0b3a0dec2e6819108ce171c02f8b1f271608bc17183ea833714a459283748323001c0d184668023083c0b24007800e06740cd804104f200440f581908387001c15f853d03de4d7c14b419b833a066c0168005062606de39f833c833b05a424b819b800a0c4c9af8290833300fc84d821a83231cfc0944169800a00020b2c555065d04e62d386b5092a3792070c555095d0316249822e813b119c0fc824f062603842fb8218812f1cbc1974053805a023a017c2bb01890046008869d0d1e0c72008c011057d005e0d7812080231a4418f4005802e05a400285e50542014c00880f101ee018c02a809d012e04e435693a7005e4f7411641398d7a0c7418c93890441025e32986bd0a2a4e2410f85eb047606dc11482a280ab04bc09a401180a6005c15080050bca05a409c93dd0022015400a812d1b96025c04791f9067a03cc3588655026a027629c8284812f1a0441784970679015600b82a1000a05a409c8011298a014c9ee85e500aa0664340845b0fbe0bc4574833d22c6)))) (q (q (ReplayFast.packedGroup 6 0x270c0908019069e023c0234061834a01840a6846b0e1a0d1c2338267014a03d40af40a59086029432986f681eb01842358467029a04bc00783af091a16842b0850d01ea04441a484ab139e2ac407d41119a9e006c93340fb80320cec8a091b70cd6148c29a920b065d03d61338347034a085416d81210f020ccc25394bd1e51030e010822f01860f342b7914b008d03ce2a382108187026c1a0821701d1008601080c3037a008406c80c3013603a60db834e81b3030c0e9817504190086064877d0136008406c806108d6119c0af8547042a033206cc56f0486140c06c80e18432037e00c817a81b308441a3870d04861df410a81e50136008416d871f008e0d3c22f8409011e4de40c281b5034a0d52064c341042e05d41a640c3a2960532054c347068a0832052c09f014a4174143409b8152452c04d80a9029a2ae40af40b98032023a054c56f015102b61948006812f00642aa8645012d02a604d82430a86011c054815e813b023c00c809c81531c1c121868b079e56541a7822f069a02a403788430a1a0ebc84983f50b5642a2054c269091612541a683c1045d02760c28006813713342a38175042101e600c820f01f60cba029c233004100e635e82b0806b158c38984f8803700e400d85b923f24d5c881833e803700e400c801b0b6a455c85b9103035600d43178194806b0064029401b803600d40a184c6803700e400c801b00a701bc28d401b82e246ca00cc01900f601e400d885c803301e40298033003604a400c8b4f186e1a042069077053d006602985b7013601e400d80190832027439780a8813b0a9404dc0530032026a03ec6b30625014e03c801b1306036402940318e8e139c064803129e2115c117807d03da157417f407d8a6614c46b48d6b078624fa03cc079003601f40f880f5169e109c10d407d80f201f400d8019013a1d740568b4f0202046c31f842727e60a942b1867b0d760c4416940ad803618b45a7409d8e6a01e400d80190b9a04a41bd809d0c0e07bc29d409d80f204a41bd85cd003212bc39a807d0036056404e8129069e20ac0aa83630e5a05b204ec37b0b9a04a40ac82a50cf60d940f7813e80f3006c5a7803d015a01f4003801b013a02e459280c30ea610bc61b8723024e01e40c080c907a21dfa061c09d000e078c00d846701d2027400381e3007a006c23380df0e4604da05cd2e510120642056c01b0f264d0c148407d803602e45a78793017201f4003801903c602b444b832e817301f4003805d00460c8c2e6801b08ce2d3c1a7830d005a498c9ef8287109e11c429e40ad8e7e18ec29a868120ee0444117409d80361e4a04dc735064901f631c805380362d3a01dc293213e00ea013c3f7045e009c029809d1bf5014e1e183cb1bf1009e1fb822f1f6237f41e28faa803701f400d8027025200f440e81290bca006439a84af033a1662013c01900fa01ec39a832f00364d7c04d802700ba00fc4c292cd02be079c3438b9d008d006e03e801b00ba0aec070401b811a021c03e85e50e6a006c402817d0159006e03e808d018603843cc837b0b9a179400d81ad00321cd407980f9129202e4415879b02b210dc2bf92cd00a61f32079c007011a01f404385e501e605f44be8323062d030e03e801902522024257401b811a0064256807d01c21e641bd801b03821cd4056c07d00320c940118601000901f600c80c300fa03dc01980ad0c721cd49a18117095a055c2bd90d7071601bc1e84117810e030c0dd40d9a686046a056c07d0066026c0b3934300320e242a7903f0ea6047a03ec0c3003201f411780ad00f620fc5ce80d9004e4d7c08b82b502be0c4c343875d04860d3429b8e851bba310208bc0c3015a03649af807b004e1cd441f85fd0032379440a875b0b4e16bc41582450492483490a844681b3030c056807b0e6a20fc003842f0c72010404680f90892092c2568157022e435ca2f80d90715030e080882c815b01f43a180ad018618e404d803d06261acc35b814a818701f43a1822f000e04e421780c300fa08bc02081390236057c2ec808d003210bc0cd92e50c7e1d0c3ae81350572057c34380071d0a310439f851303da09340ad8e7282730104056807d000e026c40a803d045e057ca8685d91d8102b60058087015a4d0c0b140ada506021c03e8743045e001c00c86330d6e057c0e48597015a1a1c2fa813918820e142b34139803222e42758735207d01f609c84330dce00fc2d8882d0136059c03e8079250612640d141398326169c0dc807b0bfa20fc09c80f90e5a1cac2f9934301421acc15241b983261cfc08f811b0d661d220c9c3f7085e126440a92d7032607dc0dc8753041e16cc08f41b9885e00640fd80c9037107ee00c83890a9e20d440691ce83ef0fdc21792d700f6059c01391ce83d708d41bb83c3066e582c76841e9885251fa0e2c42b216d070e8178e2b0792406a0dcc03d25ca2c9441a419d855e1e620c8c019095d0606ac98409263d03662b08b2505ca0c8c1ac846f0579028e176847b0619006606c8555014600642a991f9032206740c0814f0aaa03640fb801926be06440af81b90009067622f800707ee08bc9af81c50c7506460c085550032028c3a3845f032106062aa8b4e81b34d0c00cc0a308be1554291801903e217940948b4f105e207442d807b004a001c07c859d007e) (q (ReplayFast.packedGroup 6 0xbe01790b8821f04cc020402f805e01160af85ef02e900be15d804723f244ec293812f008e47e409285b9008a026405281492512019c44c810f0552149401741878082044c112864a82630edc2904047a55202242dc804501c2061c0128131116e011c0a694c529a64182114c48508e60d02112c2db02be176c91342218c5237fa03dc07b0369077641281dc843f010408983b8801f003c17240a3801e028a0a2c00f028905fe007817e843b003c2a6421b801e13ea10cc00f0985085e0078462841b003c1d541dd801e0cc20edc00f06e10756007830c837b003c17a4193801e2a0a0bcc00f050905d6007824c82e70b6c0be81dc80ff003c0af854105ed01e62aa807f012e434c03c410d801e09ac14240e98e3a22743fe800f06e208fc14240e1818e142c0a640ad812e0a94195406f9ad635cc3478d76808f01b403380248043019c02a400f82be00842f79583001e038416d8243008e05e40a780ad011d003e0af8021001e03a406080bd013e038416d806f0a9217bc121834d26de219c434916120c6207c497931081d300840bc8172801f0084ac181bd01c20b6c0378549001e05d4074820d0e52043402090fd10d2418c40f910b02bd04360bc8175001e064c0408021116206ac1a68469011e04340ed40e982f205d400781930102075407441db800a09ea0eac0e105b6003c037854900421a2c87e886710d2458440f81d513d6023a0eac51906ca46641df91330699064e20a81db03a9038607081d482e705cc0c940e1801e038210ac5230a6a0cba0e4c131039101be03781d58042057c2f78193ab06090a037c00f00de142c523406f801e05d4620800f043205d41c381790aa20e6c047810d000e018c1628293000a0df40fc81d5062601ba010c0210c9e064a109c5b310ad043600c810c842311b42408340841710a404c41ff89ae008418641fb86520c320fbc433025107c6361804083df01ec9ce41ed889a1af4020413d827a006c09f41b9881206e2026c04d01b9079e44984f901ba03ea0f2c1ad0d29078e613802483a7006404741d18c7a01020e4c09d09f10716063814f0291070620e80408377029408b84c483730b0c22b40dd81ba20420dbc0dd082d055e06e8156836b037461b40d381ba034a06ac0dd01a9035e06e80d681f303e423341118222119a085c10b08cd06b61938466829f053c233408f811e119a046c08d08cd06ae24b8466834b122c23340f781ee119a060c0c108cd02f605e846681e303c423340bb8176119a05fc0bf08cd021604284668117022c2334087810e119a031c06308cd01a603484668347152c8ea419d8c16110a024c2490091066e28f819a8023056c00840838826020a0ccc03f038901fe00c807e815f00640574193804214e20c8c0191195063e00c87ec830b006432441818032063a0bec01906a505ee00c833882e300643d5416d80321eea0b3c0190c99036e00c80da82cb0064438416380321f620adc0190c89056600c833a82af0ef4250414d877a0e8a0a5c3bd073d04fe1fd822e827b0fcc117413987ea08ba09bc397045d04d6243822e82671234117412787c608ba08cc3e5045d045e1c7822e82231254117410b891e08ba084c3e7045d04161ee822e81f70f6411740f587ae08ba079c3d5045d037e2f0822e81b30e5411740c9872208ba061c5e3045d02e61ed822e816f0fa411740b187de08ba054c3e1045d029e1f6822e80cf019c117406d80da08ba052c509045d02761d9822e80e70ec4117406f80320e62024c451187100862b780a9013a07fc03782db048601241a6802102be074428288bb041901be03780a901bd01be2b780a90432090a035c10900321cd439e80730d1a103c07640618d16044a024c04900420d7c030404980920d3c0359137004101ae10a8049087202a406b4061869e0126058800f043202c40078049008205d41c3846f0cb2008403082db00d608bc4bd845880d704cc037850d102e0524538815f02163522030c4390092085403586830592018401080190e5e19141ab811902c901ae030952500410186058800f009201040ba865908720854342806b045e018405c821880c3003c106804108de0b6c014936720521254030406b809201040588175001e083421c82150d0a0ed41d6846f0a8619648fb83a926de19fc4bd949510ce1c2c384916119c24ffc3c18407044a1a8c35285d710ea21f403580291f9101ae3a080190c450126024806b037a02dc010406b80921a2c0db404981b202c42a18049045e4dbc4338ce122c211a41d484390cba11049ff8a27014e1464030806b092e0292058c1bd01531fbc0104049804201240af85ef2c4d012602482db0032003c0478218814b089411882371f6a3d4c3bd8f228093012404dc14d02090126024819901361b1c011809d85e2008204dc7290cba003c0ba84d1070e205c030404980920362030c6050a6d012632e874102be048428086db0e0a581409e88c10c16218c8f8952a8043026c02480210092003c1a7402182be02c42b780f30e0e01242a1800f004202a410684d9292a14dc117806f013901262b780f3004208541b9824300c2074c1a380491182230c43187ff0482119c0af9201045e164417b40618ade452c12140498cba55fa010c09b0092008411780c3019215bc286821501e6069403081e50152) (ReplayFast.packedGroup 6 0x1040d2811108be001c00c82db01be1854353888b112a4584437936d09ae0d040fd83a90cb210f428890e4800f175400281a50356044422f80150e8e001c00c804105b618540fd936d10da2244350865304320d941df4015800a005402e80f7030100ee0af811322f10016002803b00fa023c061885500e901f601d8005011e006416d80bd0082185406f80831f66058c2d6807c8107023c01d8041041a00640028087011a02640078163037202ec4ab817280fb037c05a403b800a023c00c82db011a02f4041807d0082185406f82bf1ad635b47d9817d0b4e058c06d8165086a4fcc0688fb5007602ec054407d81c21d1c03e853c81c3006416d800703f605e49b6886719c2057c2f781750fde013c2a38a6f0135034600c82db0c2a037c7d9816319e602d60548fb4810700140478083016a03e43a3807580fa01d205ac08f010e02344028181041a04cc05d8956810702f4020847f03fd001605e808f000a010406f801905b6185404180d1086602d2068c0bd011e021c06893f30dbe07b206fc26502f10346047801905b600140208615010602f40bc826503d64d0c05ac5dd1f710016047802d017a021c0468005004e09840bc4005816a00140be820d00c6255a041c08f010600b40a781e4810702f40bf80830866053c0134083817a023c043808d03da01d436f88550522434c1648153010602ec0dc40bd808a02de05e8b9a816b1b0c1098312815f2ba410b409983aa11fc2d6800e802b169c03e8185015e005203ac01900ba05f40b98041000a0c4a039c63d0d7d016e2e185e6806b0bc4011401b807e010c01581ed005e003401a801b0ba20b3c017802b006a003400d81a700e6010c06880e100b501ce59282f680b7010c01580d1006a1604017800d0036069c02d85cf0ba220a202dc02f095a129c39c80568037010c017882b00b607b400d858501a201ca00dc15b003501ce00b83b90d82010202dc04303da034401785d300e602640fb863d02b6044c2b480f2806b010c01581ed01a200bc00680351a7a20ac02d80e10286050403a84a7040e063c0c6407589f2079c07d93fb01320304679405b81a2016c16f87112abe03b202dc0d105ee050c5ad80ed1826060c6484035808600ac0f680d1005e00340c480ed006a13cc3888877059d00d60178043005600d402d80d1001a06240768041095607b406881610772091408982a500ae1bac9ab80b51d0a12e46c2405b808213bc592816105ba0bda01ac04301a200bc006818901da00ac0f686c10c7a056485b8099014a016c01a85630241016e279871110ee04fa01ac043005607b431e80d1216e026405286c102b200bc006818901da12ac6c282dd01b20482015c04301a200bc006803f006a4d8485b8099094e042407a802b00b606240768075163e062425388812b4e158c592802305ee0b6436984c1032a048203ac49f0d9e1b242dd84bd22760bda02dc0f5021200bc0068cd701424efc2f2812901da01d40ec805b09f2005c3649357065d016e66b84f7039207ca015c03f0086034401a90b7094e02649b0802f0b0a171c06f8cd701420a94934802b02261e2c9ab80fe806b00fc02180d1006a20845ac814d0b86576c253807f011e2c94108805f000603840a081e6806b00bc0fb81d9030600fc02180d1001a042405b80f5004a00d42f380ed0c7a1afc0478425086201d40f0805b0aca040a02dc4f90a76005c36484de806b03d405b8109030600bc0fb803f008603442e380df01420a9401581130f16155401a402589d612b4255802501da06a402d80df0142092c015411581be010201ac1d9049625940f0803481e700a408a40d9835e248a068c5b10b5607b2054c1790cb2076a042c6c90df1015e37381288087048c0938119005e20ac091811900ae010c83d80d08087010c02b86b70291010e0178123024e015c020827300860a6476a4043824604640938057008209cc02182991bf9010e0178123015203cc08c812719aa015c0208273010a052c006842b071a010c0e38e7d053a052401185b10c8e440c0cc40859ade344c0e38cda8087010c02b8123024e03cc08c80a9005e20ac0a48cd503d2129c042405780ae048c08c8127005e20aa02bc12300ae04dc06c84a70316042c08881ad024e03cc08c80a9005e06cc006812520824d5c323822e8367052c2b285632b7e014c10d84751b4904962538cd5010b16fc09282f680af062c09181ad0222049c08c8057010a514c0c340858316048c08880570086514c26f818920f60214344804480af048c0cc820b0aea06cc02b81c48317048c08885b503165272105c2e10389062e091811120fa06b40938119015200bc116818b295a2c7c0e2418b85b6010408992650c2602020a5c5bf2979048e215803f04560894091802f041605240a584a720d6062c07b882b0a1633749068dcb0be20092117c4c7030d08b637a8404845700bc01f820b025100760db815701960f4a005c01d0016004c115422580160892115c0550205048e0918043044b021410581488247010c1058149008610ac04c857920d6082c01780f71056048c1bc82d92961048e017882b008602642be812903ae052c25c84a70246197ca5e4149805e10ac0a4420b8b62082a0f7c1790cae026a0a4c129007e07ba099c1d508d2076a08ad25d07720102068c11501a1))) (q (ReplayFast.packedGroup 6 0x12140308fb6800f001402f800305b602a40828211000d00460018001005a00bc02081f703be048400b9074801701dc0da400382b6000c056815b000200440f6800b00061554080807f05de005421b80250d25005603f800b0dea006402381d700ad0046001810100fe00542e0801102260eda008c15b0aaa0404000832f003e004200ac00b00060064000815b01221554002802b086e085420494c5027e09cc114807f051e056c00c8001082a3bfc76988331f51002e0bd807f000200640ad80910006002c00a85c30b82057ca62816d0ea2046c0e686d5000a043403785c5229a175459280f501d20d0c3d084db27be086a00ac15b0aaa12bc00180ff0017000c0ad8555020201fc00c800103da002c03c83b70816072c02384368017056c00081ed000600140868015001649e40af4015800619e4012816c8017172c2e480190002000c002810d011202440808229020635ac06385728007001400580a90002056c03f8101000607b405580a7076e05ea001c0190002056c03f80910aaa007400c800102b601fc0488b250aaa001407e8015014e170c08a81490036017c1088437000614bc01d401582b6040403f80010091002e00c800102b601fc0488b250202002c00a802101fa010c024c131003e083a021c001000a170c08a814900be08440018d6b0077051c03e4021803200040ad807f0122155400e4015803200040ad807f0122155400a801d808e10dca628214802b002c0ad81c10aaa040403f800502da12bc06886f50ea2044400a83b7022a08440ab40158032077c08d400b8002056c0f881ed03820064080807f000a002c09980ab014e0edc098820f042a04ac0cb8059019201241088eaa8017001400c800102b607b4080807f05e24f0c0058027008e20aa005c103028605048c19521033d0006002800b012200540548001018a01fc04a8021009a00740698f2505e2023200ec16d0039008600e80050002031402f8015015202d40698e02803b001400080c500be035400a80a905b6007401080951bf9008600280150002035408184611e7500762ea80648003001400a80a9085e10b4021801d05b600840a6803b0162018400080ff01c217d490d403b8016001400a80a9003a00840298563029a031c2178091008600ec0b484f509e6139c657882b298a054a01dc0050042053400e803a804300740028015015204d409f8074803b008409a813f003a008409a85dd000a005405480251f7d0076010813500fe10bc2f2800b0122001404b813f0dda026405a82770206007406e402180fe2c94002800b002a02a421785e5085a0244044814d018e008405a80ad021203ec089809901fe4eb40ac872f01da07849458965026e035a0acc02504663f22010c10308c200820abc179043a07fc0c981db1a42026a021c00b00850006345800080a71a2c02940758d1601d2039c68b043d01060398040815b1a2c056401d8d1600720a9c68b030d04c6098804080f31a2c03c41518d1606da0a6c68b02ad052e34593b480631a2c0184149abb6010209fc68b16b1030e0618040818b031402041378d160a2a099d5110081016602c8040805b00b4020412d86260102094c68b0ce5039e0738040824f1a2c0fe41258d160642091c68b02cd04660ac804081b71a2c06d41138d16436a088c4ed008104263458a9c820b562402040ff8d16431a07dc68b11e903e6345933a81eb1a2c70840f38d161c9a076c68b0749038e34594a681c31a2c5cb40df8d16366206ac4890081034e35c804081a31ab402040bd8d52010205dc671008102e633780408157199c02040a78cda010202dc6bf008100a63598040804b1a2c1524015885e002c0028415002a00a43a0807f051e02d4012868b018a1ae402f824f014e38aa012c015005202d45ac8015005202d403f8b25001610bc2f28091085a022406380b9015a436c04c90c700b6171ca6280ab014200943a881e109f102d603f80b500820a64002800b085e179404880890086217c0638169013a078a05ac07f051e1d04217800b000a105434580c500be02541688e27014f07742b54029800a005416d80290912031404a806580be117c003402980160b6c002842f085a010c020827302be044c2ed80011f7e16a447a8b970bea1bea000c0011f8a1d147e54015802a0b6c002817102050056005801503ae02aa00ac741002a002c04880050406029c026825b04ae019401486b1037e057c2ef80e31f7d00a63a0804104e617747df87910051029e3a0803b800a0314058804104e600ea00ac42f0bca002c048842d011200140cf939f29e2012c09680dd04fa031409a80a7020a010406984f902a2005408985ff040102a6133817881331bcc03f408fa44e0942046c2230205014e014805280a34414547805101a9021e081800480a7014cac3407d9126037202ec6dd02bd002e0058037000900562748014806f560c081400b806e00f4217800b00ba060201bc03700f6001201bc42f085a16dc0058019000a020c0c081b5164a01dc81f82950e76087424480290521002e03e80370015020e131817880fb1f74055400b800a06d4402800a80eb01040af811319a100562778b66800b074c002400783b607541f8936c800b0b6c00281ab0226001c00281ab00820444215808f085e03dc30a81c2800f023c2ea80050356) (q (ReplayFast.packedGroup 6 0x1402885fb009a00bc2d9803f001a0b6c00b80010572003a000c02b0992138427180a502be0054018800100b6177c818805f01821172001c0050b6600ac01f8002800b001c00e8005007e005408380f70081001e00e860b05b6004400c854b004a001a00ec02702bd006600c8010801f01740114005809a082400282db00ba0032002c023000a00ac2d8800d002e02bc16d400585b600442a5803f001a01343058017000a0064007801d107a106c25d838307fe10040ed82c308ba00b40b480a5042d00760088019003d003e0088019001e20f4446803d02bd003e00880190092106c0c9838315d10016008804d0c160b6c00b808b001e001400e883d00922ba40c9401d8022007400fc54b0065003e16d80110a9600fc026801f03b6003c20084bb107a00ce4348032803f042c0014007800e22544378032801b003444f801e8067002c0ea401f8072057a006c033009a082440f883d0c160b6c00b80370022068c00f804f08be00741c1814f0d2a010c0e5800d0bf6014c1a8809327a6089a027c54b083d00de00880190042068a00bc0370b521b5402b801700aa486c2e382bb029e00540504037809e005401b404f82be009c02782f705760054083403782be009c16d82f1006e0184817404f8daa013c02ac02500c9013e031806901e2013c02a804480cb0b6c0af8011004e1c74010801922e6001a030c0210021000e039800280bf07bc001400180020544001405b800600040a54059800204f202bc13f0005014e0ae800280a3000c0008128809f000c0008126801f003c001404d8002048c001404ba336000a024d5e50005011e45580028087000407c80028083408c001403f80060004079403da1fe000a01dcc29000500e6a8b8002806f000c00080e28067000c00087bc8063000c00080de805b0004648402b800600049c74029a1fa000a013c5db0005009613980028043184c001401f88ca000a00ec4770005006e23c8002803311f40014017a182000a00ac06100050046000808080131a9400140078d4e000e000801101360204003800903b6000c0de82e7002605e2004c0150012043c0ea8007002e05e40bb817502be000c06681bc802f033c02240158002028c00340098002004404d8081000e004c0bc801503b6087432e951310ce07540049492802b00040ea80150a06020429f80070206004c0bc80110136057c382801705b6046400c81bd068e4a343298af70071006600081d501020cd44349063041a01ac8af81450045005e000809b02be1c140ea8081066a21a4831886719c204bc0bc87410cc229bc8c688e10242064c0de823d047236b472c850b1e82104406581b0802b000404081d5002605e4008809b0586005c98c886719c2005400182db14de06f200bc00903a9005600080c70102075429f8011013604f40af85d52749004e01b8006802300440228007119e02e402783670e7613540284011800e040c0aa812f06de05aa005c559001314140af40078002000c04081bd03aa001c0ed856f02ea002404d8e57016e05e2004c56f229605d2003c045025e02fc8c1400580020c3a001c7ef008900060008007000600540e8801d03e1000e0018001001600b4003869500ce0014036820d0206201402a4003801600b40038001000a000c0be8011066d000e001800b005a001c00080050012004c013833703f6081410681030066219c09792a919c212940bc827f0a8e29bc04d807106ce1622009c005002300dc0414009800a002400981b48007000c16d400b800a09c400584830002004429e803d00f60682005c005002e00fc03d8017000200440028271034208a401f8001000a002c0dc40178002001c008800504e200640ce80171f890066000800504e2001c013803300f50046000800504e2001c2198027006601ec008811f002f000c03040118002001413880070866009c0198427086a036c092819b006217e481f81b4800f000c16d8005002a001c008801d010e005c2b280ef01ca170405e8d7d1c92006c6bc80330096037400c401d800604848a58086802f004400380150002001407780e5008220147244011802a000c0088121002e00040028fb704da010200bc007028e05040008005002a040c2b28003002204846d6928b1af202f47db81f5177602a412a816a8023001400a81030022073c06891d28023001c6808005041a040c008803317c100460008005015202347914007802e005400380290bca021c06880030242000400281550e760d9c16b8011218a017c0614017802a000c003812101a2021c8e982f70052179416d8005002e02a40aa873b06ce0b5c00882ad0186017c1104011800241d400885a4802f005400380290bca021c068800302420014082836f0422045406193f101b1001e0af801500060b6c2ea8001000a001c00b801d0daa1c7444e8ce100b6194c8de801f01d63eda00fc0a90176026a00ec00500060b6c00080eb0165006e7e581f90e8a3f1200bc1d10e7e039a003c01500060b6c00280070b3e12cc0e84007800e031c00a80c3022a339c043812f0aca000400b8139013a00640e8889701cd0066061800102562eec00c8551073606ec2fa903f023a1f0a00cc00320f21bf437c8c990576163c0968592802f000c08b80851101001e00a80870baa001c7014015800a09cc001800103aa) (ReplayFast.packedGroup 3 0x8a00440ea80070006026c1b691d3027605bc0028653013e4af40ed84530001001e00881d5003614fc0de815f0a0a57744358863007500063ce80bf0152194c2258007018e004400d853f02be0004aee82db10da016444885d50011001e008853f005221b4448804b02bd001600881d5003614fc8b088670015000e00980450022075400d853f02f2000c462886f0015000e02387ef0a8d00063a080030baa000416d801702be005400881d50042152c00d8b91206e06f436e80348007000400b815f05b6009c00a808e8003003416d82170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37159 : (runProg 6 (evenMask 217) (s37159,get4 s37159 0) p37159).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h32 h64 h70 h76 h78 h84 h88 h92 h93 h112 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37159 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z7791,(R u1 Z4 1)⟩,⟨Z1126,(R Z4897 u112 112),Z1126,Z1126⟩,⟨(R u45 Z1892 45),(R Z5620 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),(R Z6827 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1283,(R (R Z5150 u32 32) u78 78),Z1283,Z1283⟩,⟨Z2067,(R (R Z5782 u32 32) u112 112),Z2067,Z2067⟩,⟨Z2835,(R Z7236 u88 88),Z2835,Z2835⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4180 u78 78) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1497 93),Z5233,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u43 Z2245 43),(R Z6188 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R Z2998 u124 124),Z7470,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4588 u32 32),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5431,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2512 113),Z6500,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3234 u64 64),Z7628,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3599,Z7835,(R u65 Z31 65)⟩,⟨Z1154,(R Z5088 u78 78),Z1154,Z1154⟩,⟨(R Z1969 u6 6),Z5648,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2758,Z6871,Z2758,Z2758⟩⟩,⟨⟨Z308,Z3860,Z308,Z308⟩,⟨Z1326,(R Z5168 u78 78),Z1326,Z1326⟩,⟨(R Z2100 u112 112),(R Z5818 u112 112),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R Z2861 u64 64),(R Z7289 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),Z4224,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1519,Z5251,Z1519,Z1519⟩,⟨(R u109 Z2314 109),Z6325,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3076 u28 28),(R Z7504 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z934,(R Z4754 u78 78),Z934,Z934⟩,⟨Z1780,(R Z5471 u32 32),Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6598 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3263,(R Z7662 u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1173,(R Z5106 u78 78),Z1173,Z1173⟩,⟨Z2020,Z5697,Z2020,Z2020⟩,⟨Z2778,(R Z7106 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z336,Z3883,Z336,Z336⟩,⟨Z1351,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1351,Z1351⟩,⟨Z2201,(R Z5857 u124 124),Z2201,Z2201⟩,⟨(R Z2891 u88 88),Z7418,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4404 u112 112),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R Z1571 u78 78),Z5279,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u45 Z2332 45),Z6394,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z7556 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u20 Z999 20),(R Z4774 u32 32),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1843,Z5515,Z1843,Z1843⟩,⟨(R u113 Z2602 113),(R Z6710 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3325,(R Z7682 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3733,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u20 Z1202 20),(R Z5123 u78 78),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z2050,(R (R Z5763 u32 32) u112 112),Z2050,Z2050⟩,⟨Z2813,Z7191,Z2813,Z2813⟩⟩,⟨⟨Z359,(R Z4136 u78 78),Z359,Z359⟩,⟨(R u92 Z1394 92),Z5216,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2228 107),Z6006,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2961,Z7438,Z2961,Z2961⟩⟩,⟨⟨(R u16 Z729 16),(R Z4560 u32 32),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1611 93),(R Z5298 u112 112),(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6448 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3197,Z7598,Z3197,Z3197⟩⟩,⟨⟨Z1078,(R Z4844 u112 112),Z1078,Z1078⟩,⟨Z1874,(R Z5572 u112 112),Z1874,Z1874⟩,⟨Z2660,Z6800,Z2660,Z2660⟩,⟨Z3473,Z7771,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,(R Z7796 u64 64),(R u65 Z19 65)⟩,⟨(R u70 Z1131 70),(R Z5060 u78 78),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u109 Z1918 109),Z5626,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2731,Z6849,Z2731,Z2731⟩⟩,⟨⟨(R u70 Z283 70),Z3825,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u93 Z1293 93),(R (R (R Z5154 u32 32) u78 78) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2078,(R (R Z5787 u32 32) u124 124),Z2078,Z2078⟩,⟨Z2839,Z7244,Z2839,Z2839⟩⟩,⟨⟨Z455,Z4196,Z455,Z455⟩,⟨(R u93 Z1501 93),Z5238,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u107 Z2270 107),(R Z6230 u64 64),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3011 43),Z7477,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4684 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1754,(R Z5440 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2516 113),(R Z6532 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3239,(R Z7632 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7841 u64 64),(R u1 Z37 1)⟩,⟨Z1158,(R Z5093 u78 78),Z1158,Z1158⟩,⟨Z1981,(R Z5665 u32 32),Z1981,Z1981⟩,⟨Z2763,(R Z6877 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z321,Z3864,Z321,Z321⟩,⟨(R u92 Z1335 92),(R Z5172 u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5829 u112 112) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7402,Z2867,Z2867⟩⟩,⟨⟨(R Z510 u78 78),(R Z4236 u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1539,(R Z5255 u124 124),Z1539,Z1539⟩,⟨(R u109 Z2319 109),Z6336,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3108 45),(R (R Z7511 u64 64) u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z981,(R Z4760 u78 78),Z981,Z981⟩,⟨(R u43 Z1789 43),(R Z5476 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),(R Z6628 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3305,(R Z7667 u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1187,(R (R Z5110 u78 78) u112 112),Z1187,Z1187⟩,⟨Z2028,(R Z5701 u112 112),Z2028,Z2028⟩,⟨Z2782,(R (R Z7117 u64 64) u88 88),Z2782,Z2782⟩⟩,⟨⟨Z343,(R Z3979 u78 78),Z343,Z343⟩,⟨Z1360,(R Z5188 u78 78),Z1360,Z1360⟩,⟨Z2205,(R Z5865 u112 112),Z2205,Z2205⟩,⟨(R u113 Z2921 113),(R Z7422 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4450 u112 112),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1591,Z5283,Z1591,Z1591⟩,⟨(R u45 Z2336 45),(R Z6404 u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3180 u64 64),(R Z7566 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4781 u124 124),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1853,(R Z5527 u112 112),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z6747 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3388,(R (R Z7686 u64 64) u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3759,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u20 Z1208 20),(R (R Z5128 u32 32) u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2054,(R Z5770 u32 32),Z2054,Z2054⟩,⟨Z2818,Z7200,Z2818,Z2818⟩⟩,⟨⟨(R u16 Z370 16),(R (R Z4149 u32 32) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1399,Z5220,Z1399,Z1399⟩,⟨(R u107 Z2233 107),(R Z6028 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2972,Z7453,Z2972,Z2972⟩⟩,⟨⟨(R Z772 u80 80),(R Z4568 u32 32),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1615,Z5302,Z1615,Z1615⟩,⟨(R Z2456 u64 64),(R Z6466 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3201,Z7602,Z3201,Z3201⟩⟩,⟨⟨Z1095,(R Z4861 u32 32),Z1095,Z1095⟩,⟨Z1879,(R Z5579 u112 112),Z1879,Z1879⟩,⟨(R Z2677 u84 84),(R Z6806 u88 88),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3495,Z7776,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,(R Z7814 u64 64),(R u65 Z23 65)⟩,⟨(R u70 Z1141 70),(R Z5065 u78 78),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨(R u109 Z1931 109),(R Z5638 u112 112),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2746,Z6854,Z2746,Z2746⟩⟩,⟨⟨(R u70 Z292 70),Z3829,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨Z1312,(R (R Z5160 u78 78) u112 112),Z1312,Z1312⟩,⟨Z2085,Z5792,Z2085,Z2085⟩,⟨Z2844,Z7261,Z2844,Z2844⟩⟩,⟨⟨Z478,Z4204,Z478,Z478⟩,⟨(R u93 Z1509 93),(R Z5242 u112 112),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u45 Z2299 45),Z6300,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3041 107),Z7484,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4700 u112 112) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1769,(R Z5451 u124 124),Z1769,Z1769⟩,⟨(R u113 Z2520 113),Z6580,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3246,(R Z7652 u88 88),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3639,(R Z7847 u64 64),(R u1 Z45 1)⟩,⟨Z1162,(R (R Z5097 u78 78) u112 112),Z1162,Z1162⟩,⟨(R u70 Z1987 70),(R (R Z5669 u32 32) u124 124),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2770,(R Z7052 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨Z1343,(R Z5176 u78 78),Z1343,Z1343⟩,⟨Z2175,(R Z5843 u112 112),Z2175,Z2175⟩,⟨Z2874,Z7409,Z2874,Z2874⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4252,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1545 u32 32),(R Z5269 u32 32),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 Z2323 109),(R Z6346 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 Z3137 109),Z7536,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4764 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u107 Z1818 107),(R Z5485 u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2554 113),Z6676,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R Z3314 u112 112),(R Z7673 u88 88),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3710,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,(R Z5114 u78 78),Z1192,Z1192⟩,⟨Z2038,(R Z5755 u32 32),Z2038,Z2038⟩,⟨Z2786,Z7141,Z2786,Z2786⟩⟩,⟨⟨Z347,Z3996,Z347,Z347⟩,⟨(R Z1383 u28 28),(R Z5192 u78 78),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2213 43),(R Z5869 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),(R Z7427 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4476 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1601 93),Z5288,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 Z2360 109),Z6422,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3185,(R Z7571 u88 88),Z3185,Z3185⟩⟩,⟨⟨(R Z1064 u29 29),(R Z4808 u112 112),(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1862,(R Z5545 u32 32),Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6781 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3451,(R Z7704 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3763,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1217,(R Z5132 u78 78),Z1217,Z1217⟩,⟨Z2058,(R (R Z5774 u32 32) u112 112),Z2058,Z2058⟩,⟨Z2822,Z7218,Z2822,Z2822⟩⟩,⟨⟨(R u70 Z380 70),(R Z4156 u78 78),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R Z5225 u32 32),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨(R u107 Z2237 107),Z6136,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2989,Z7457,Z2989,Z2989⟩⟩,⟨⟨Z776,(R (R Z4572 u32 32) u112 112),Z776,Z776⟩,⟨Z1623,(R Z5306 u112 112),Z1623,Z1623⟩,⟨(R u49 Z2502 49),(R Z6476 u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3205,Z7610,Z3205,Z3205⟩⟩,⟨⟨Z1100,(R (R Z4865 u32 32) u124 124),Z1100,Z1100⟩,⟨Z1883,Z5597,Z1883,Z1883⟩,⟨(R u49 Z2682 49),Z6814,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3519,Z7782,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R Z7826 u64 64),(R u65 Z27 65)⟩,⟨Z1150,(R Z5069 u78 78),Z1150,Z1150⟩,⟨(R Z1965 u6 6),(R (R Z5644 u112 112) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2751,Z6863,Z2751,Z2751⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3845,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨Z1316,(R Z5164 u78 78),Z1316,Z1316⟩,⟨Z2094,(R Z5807 u112 112),Z2094,Z2094⟩,⟨Z2852,Z7281,Z2852,Z2852⟩⟩,⟨⟨(R Z485 u12 12),(R Z4214 u32 32),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u93 Z1515 93),Z5246,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2309 45),Z6308,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3047 u124 124),(R Z7489 u88 88),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4708 u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1774,(R Z5467 u32 32),Z1774,Z1774⟩,⟨(R u49 Z2525 49),Z6592,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3258,(R Z7656 u88 88),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3656,(R Z7852 u64 64),(R u65 Z65 65)⟩,⟨Z1166,(R Z5101 u78 78),Z1166,Z1166⟩,⟨Z1996,(R Z5682 u112 112),Z1996,Z1996⟩,⟨Z2774,Z7086,Z2774,Z2774⟩⟩,⟨⟨Z332,Z3878,Z332,Z332⟩,⟨(R u92 Z1347 92),(R (R Z5180 u78 78) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2196,(R Z5853 u112 112),Z2196,Z2196⟩,⟨Z2883,Z7414,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z556 107),(R Z4352 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1550 93),(R Z5273 u32 32),(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u109 Z2327 109),Z6366,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3145 109),Z7543,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u20 Z992 20),Z4769,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u107 Z1830 107),(R (R Z5500 u112 112) u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2558 113),Z6692,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3318,(R Z7678 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),(R Z5119 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2046,(R Z5759 u32 32),Z2046,Z2046⟩,⟨Z2797,(R Z7162 u64 64),Z2797,Z2797⟩⟩,⟨⟨Z351,(R Z4032 u112 112),Z351,Z351⟩,⟨(R u92 Z1388 92),(R Z5212 u32 32),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2224 43),Z5978,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2953,(R Z7431 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4506,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,(R Z5293 u112 112),Z1606,Z1606⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6436,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3191,(R Z7575 u88 88),Z3191,Z3191⟩⟩,⟨⟨Z1071,(R Z4828 u32 32),Z1071,Z1071⟩,⟨Z1867,(R Z5549 u32 32),Z1867,Z1867⟩,⟨Z2645,Z6789,Z2645,Z2645⟩,⟨Z3458,Z7728,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3773,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1275 u29 29),(R Z5136 u78 78),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2063,(R Z5778 u32 32),Z2063,Z2063⟩,⟨Z2830,(R Z7227 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4168 u78 78),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1493 93),Z5229,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u107 Z2241 107),Z6176,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2993 u124 124),Z7463,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4580 u32 32) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z5311 u124 124),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨(R u113 Z2508 113),(R Z6484 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,Z7618,Z3209,Z3209⟩⟩,⟨⟨Z1108,(R Z4889 u112 112),Z1108,Z1108⟩,⟨Z1887,(R (R Z5612 u32 32) u112 112),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z6822 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3525,Z7787,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,Z7792,(R u1 Z5 1)⟩,⟨(R u70 Z1127 70),(R Z4902 u124 124),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u45 Z1898 45),Z5621,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2720 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3820,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1286 93),(R (R Z5151 u32 32) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2068,(R (R Z5783 u32 32) u124 124),Z2068,Z2068⟩,⟨Z2836,(R (R Z7237 u64 64) u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1498 93),Z5234,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u43 Z2247 43),Z6200,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R Z7473 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1731,Z5434,Z1731,Z1731⟩,⟨(R u113 Z2513 113),Z6520,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3235 u64 64),(R Z7629 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,(R Z7836 u64 64),(R u65 Z32 65)⟩,⟨Z1155,(R Z5089 u78 78),Z1155,Z1155⟩,⟨(R u70 Z1973 70),(R Z5650 u124 124),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2759,Z6872,Z2759,Z2759⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨Z1327,(R (R Z5169 u78 78) u124 124),Z1327,Z1327⟩,⟨(R Z2101 u112 112),Z5819,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R Z2864 u64 64),(R Z7292 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z500 76),Z4228,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1536,Z5252,Z1536,Z1536⟩,⟨(R u109 Z2315 109),Z6328,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7506 u88 88),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z936,(R Z4755 u78 78),Z936,Z936⟩,⟨Z1781,(R Z5472 u32 32),Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6600 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3292,(R Z7663 u88 88),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1174,(R Z5107 u78 78),Z1174,Z1174⟩,⟨Z2021,(R Z5698 u112 112),Z2021,Z2021⟩,⟨Z2779,(R Z7109 u88 88),Z2779,Z2779⟩⟩,⟨⟨Z340,Z3884,Z340,Z340⟩,⟨Z1352,(R (R Z5185 u78 78) u112 112),Z1352,Z1352⟩,⟨Z2202,Z5858,Z2202,Z2202⟩,⟨(R Z2892 u88 88),Z7419,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z4430 u32 32),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1572,(R Z5280 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2333 45),Z6396,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3175,Z7559,Z3175,Z3175⟩⟩,⟨⟨(R u20 Z1001 20),Z4778,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1849,(R Z5516 u112 112),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6712 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R Z7683 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3735,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1204,(R (R Z5124 u78 78) u124 124),Z1204,Z1204⟩,⟨Z2051,(R Z5764 u32 32),Z2051,Z2051⟩,⟨Z2815,Z7193,Z2815,Z2815⟩⟩,⟨⟨(R u16 Z361 16),(R Z4138 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R u92 Z1395 92),(R Z5217 u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u107 Z2229 107),Z6008,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2962,Z7440,Z2962,Z2962⟩⟩,⟨⟨(R u16 Z730 16),(R Z4562 u32 32),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨(R u93 Z1612 93),Z5299,(R u93 Z1612 93),(R u93 Z1612 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6458 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3198,Z7599,Z3198,Z3198⟩⟩,⟨⟨(R u93 Z1082 93),Z4848,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1875,Z5575,Z1875,Z1875⟩,⟨Z2666,Z6801,Z2666,Z2666⟩,⟨Z3488,Z7772,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,Z7798,(R u65 Z20 65)⟩,⟨(R u70 Z1138 70),(R Z5061 u78 78),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u109 Z1924 109),(R Z5627 u112 112),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2734,Z6850,Z2734,Z2734⟩⟩,⟨⟨(R u70 Z285 70),Z3826,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u93 Z1299 93),(R (R Z5155 u32 32) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2079,(R Z5788 u32 32),Z2079,Z2079⟩,⟨Z2840,Z7246,Z2840,Z2840⟩⟩,⟨⟨Z459,Z4198,Z459,Z459⟩,⟨(R u93 Z1503 93),Z5239,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6232 u64 64),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u43 Z3016 43),(R Z7478 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4688,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1755,Z5441,Z1755,Z1755⟩,⟨(R u113 Z2517 113),Z6572,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3241,(R Z7639 u88 88),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z7842 u64 64),(R u1 Z39 1)⟩,⟨Z1159,(R Z5094 u78 78),Z1159,Z1159⟩,⟨(R u70 Z1982 70),(R Z5666 u32 32),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2764,(R Z6880 u64 64),Z2764,Z2764⟩⟩,⟨⟨Z323,Z3866,Z323,Z323⟩,⟨(R u92 Z1336 92),(R (R Z5173 u78 78) u112 112),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5830 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2868,Z7405,Z2868,Z2868⟩⟩,⟨⟨(R u43 Z531 43),Z4240,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1540 u29 29) u32 32),Z5256,(R (R Z1540 u29 29) u32 32),(R (R Z1540 u29 29) u32 32)⟩,⟨(R u109 Z2320 109),Z6340,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3117 45),Z7531,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z982,(R Z4761 u78 78),Z982,Z982⟩,⟨(R u43 Z1792 43),(R Z5478 u124 124),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),Z6634,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7668 u88 88),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1188,(R Z5111 u78 78),Z1188,Z1188⟩,⟨Z2032,Z5707,Z2032,Z2032⟩,⟨Z2783,(R Z7127 u64 64),Z2783,Z2783⟩⟩,⟨⟨Z344,(R Z3980 u78 78),Z344,Z344⟩,⟨Z1371,(R Z5189 u78 78),Z1371,Z1371⟩,⟨Z2206,(R (R Z5866 u112 112) u124 124),Z2206,Z2206⟩,⟨(R u113 Z2924 113),(R Z7423 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4452 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1592,Z5284,Z1592,Z1592⟩,⟨(R u45 Z2337 45),Z6406,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3181 u64 64),(R Z7567 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R u20 Z1014 20) u28 28),Z4782,(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1856,(R Z5542 u32 32),Z1856,Z1856⟩,⟨(R u113 Z2613 113),Z6758,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3412,(R (R Z7687 u64 64) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z180,Z3760,Z180,Z180⟩,⟨Z1211,(R Z5129 u78 78),Z1211,Z1211⟩,⟨Z2055,(R (R Z5771 u32 32) u124 124),Z2055,Z2055⟩,⟨Z2819,(R Z7201 u64 64),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z371 16),(R (R Z4150 u32 32) u78 78),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1404,Z5221,Z1404,Z1404⟩,⟨(R u107 Z2234 107),Z6112,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2978,Z7454,Z2978,Z2978⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4569 u32 32) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1616,(R Z5303 u112 112),Z1616,Z1616⟩,⟨(R u49 Z2491 49),(R Z6470 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3202,Z7603,Z3202,Z3202⟩⟩,⟨⟨Z1096,(R Z4862 u32 32),Z1096,Z1096⟩,⟨Z1880,(R Z5580 u112 112),Z1880,Z1880⟩,⟨(R (R Z2678 u84 84) u124 124),Z6809,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3496,Z7777,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3570,Z7815,(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),(R Z5066 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1939,Z5639,Z1939,Z1939⟩,⟨Z2748,(R Z6855 u64 64),Z2748,Z2748⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3830,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨Z1313,(R Z5161 u78 78),Z1313,Z1313⟩,⟨Z2087,(R Z5797 u112 112),Z2087,Z2087⟩,⟨Z2846,Z7263,Z2846,Z2846⟩⟩,⟨⟨(R Z480 u12 12),Z4206,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1510 93),Z5243,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2300 45),(R Z6302 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7485 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u20 Z898 20),(R Z4702 u112 112),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1770,(R Z5464 u32 32),Z1770,Z1770⟩,⟨(R u113 Z2521 113),Z6582,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3248,(R Z7653 u88 88),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3641,(R Z7848 u64 64),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1163,(R Z5098 u78 78),Z1163,Z1163⟩,⟨(R u70 Z1988 70),(R Z5670 u32 32),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2771,(R Z7070 u88 88),Z2771,Z2771⟩⟩,⟨⟨Z329,Z3875,Z329,Z329⟩,⟨(R u92 Z1344 92),(R Z5177 u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2176,(R (R Z5844 u112 112) u124 124),Z2176,Z2176⟩,⟨Z2877,(R Z7410 u64 64),Z2877,Z2877⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4330 u32 32),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u93 Z1546 93),(R Z5270 u32 32),(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u109 Z2324 109),(R Z6348 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3139 109),Z7537,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4765 u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u107 Z1819 107),(R Z5489 u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2555 113),Z6682,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R (R Z3315 u112 112) u124 124),(R Z7674 u88 88),(R (R Z3315 u112 112) u124 124),(R (R Z3315 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,(R Z5115 u78 78),Z1193,Z1193⟩,⟨Z2041,(R (R Z5756 u32 32) u112 112),Z2041,Z2041⟩,⟨Z2787,Z7142,Z2787,Z2787⟩⟩,⟨⟨Z348,(R Z4010 u32 32),Z348,Z348⟩,⟨(R Z1384 u28 28),Z5208,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u43 Z2214 43),(R Z5872 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R Z7428 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),(R Z4494 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1602 93),(R Z5289 u124 124),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 Z2361 109),Z6426,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3186,(R Z7572 u88 88),Z3186,Z3186⟩⟩,⟨⟨Z1065,(R Z4816 u32 32),Z1065,Z1065⟩,⟨Z1863,(R (R Z5546 u32 32) u112 112),Z1863,Z1863⟩,⟨Z2626,Z6784,Z2626,Z2626⟩,⟨Z3452,(R Z7711 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨(R u20 Z1220 20),(R (R Z5133 u78 78) u112 112),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2059,(R Z5775 u32 32),Z2059,Z2059⟩,⟨Z2823,Z7222,Z2823,Z2823⟩⟩,⟨⟨(R u70 Z383 70),(R Z4160 u78 78),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5226,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨(R u107 Z2238 107),Z6156,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2990,Z7458,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z779 16),(R Z4574 u32 32),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u92 Z1652 92),(R Z5307 u124 124),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2505 49),(R Z6478 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3206,(R Z7611 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z1102,(R Z4866 u32 32),Z1102,Z1102⟩,⟨Z1884,(R Z5608 u32 32),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z6817 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3521,Z7783,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3578,(R Z7829 u64 64),(R u65 Z28 65)⟩,⟨Z1151,(R (R Z5070 u78 78) u124 124),Z1151,Z1151⟩,⟨(R Z1966 u6 6),(R Z5645 u112 112),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2754,Z6865,Z2754,Z2754⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3854,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨Z1317,(R Z5165 u78 78),Z1317,Z1317⟩,⟨(R Z2096 u112 112),(R (R Z5808 u112 112) u124 124),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2853,(R Z7282 u64 64),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z488 76),(R Z4215 u32 32),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1516 93),(R Z5248 u32 32),(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2311 45),Z6314,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3073 u64 64),Z7492,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4724 u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1775,(R (R Z5468 u32 32) u112 112),Z1775,Z1775⟩,⟨(R u49 Z2527 49),Z6594,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3260,(R Z7657 u88 88),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3671,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1167,(R Z5102 u78 78),Z1167,Z1167⟩,⟨Z2006,Z5685,Z2006,Z2006⟩,⟨Z2775,(R Z7094 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z333,Z3880,Z333,Z333⟩,⟨(R u92 Z1348 92),(R Z5181 u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2197,(R (R Z5854 u112 112) u124 124),Z2197,Z2197⟩,⟨(R Z2888 u88 88),Z7415,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4382 u32 32),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1552 93),(R (R Z5274 u32 32) u124 124),(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨(R u109 Z2328 109),Z6368,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u20 Z993 20),Z4770,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1833,(R Z5501 u112 112),Z1833,Z1833⟩,⟨Z2574,Z6694,Z2574,Z2574⟩,⟨Z3321,(R Z7679 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z139,Z3718,Z139,Z139⟩,⟨(R Z1197 u88 88),(R Z5120 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2047,(R Z5760 u32 32),Z2047,Z2047⟩,⟨Z2804,(R Z7166 u64 64),Z2804,Z2804⟩⟩,⟨⟨Z352,(R Z4124 u78 78),Z352,Z352⟩,⟨(R u92 Z1389 92),Z5213,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2225 43),(R Z5982 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2958,(R Z7432 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u16 Z683 16),(R Z4554 u32 32),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1607,Z5294,Z1607,Z1607⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6440,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3193,(R Z7576 u88 88),Z3193,Z3193⟩⟩,⟨⟨Z1072,(R Z4833 u112 112),Z1072,Z1072⟩,⟨Z1869,(R Z5550 u32 32),Z1869,Z1869⟩,⟨(R u20 Z2646 20),(R Z6792 u64 64),(R u20 Z2646 20),(R u20 Z2646 20)⟩,⟨Z3460,(R Z7729 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3810,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1276 u29 29),(R Z5137 u78 78),(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨Z2064,(R (R Z5779 u32 32) u112 112),Z2064,Z2064⟩,⟨Z2831,(R Z7229 u88 88),Z2831,Z2831⟩⟩,⟨⟨Z406,(R (R Z4170 u78 78) u112 112),Z406,Z406⟩,⟨(R u93 Z1494 93),(R Z5230 u112 112),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨(R Z2994 u124 124),Z7464,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u16 (R Z798 u12 12) 16) u32 32),(R Z4582 u32 32),(R (R u16 (R Z798 u12 12) 16) u32 32),(R (R u16 (R Z798 u12 12) 16) u32 32)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5312,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6486 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3210,Z7619,Z3210,Z3210⟩⟩,⟨⟨Z1110,(R Z4894 u112 112),Z1110,Z1110⟩,⟨Z1888,(R (R Z5614 u32 32) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z6823 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3531,Z7788,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R Z7793 u64 64),(R u1 Z8 1)⟩,⟨Z1128,(R Z5058 u78 78),Z1128,Z1128⟩,⟨(R u45 Z1899 45),(R Z5622 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2725 113),Z6833,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3823,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u93 Z1287 93),(R (R (R Z5152 u32 32) u78 78) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2069,(R Z5785 u32 32),Z2069,Z2069⟩,⟨Z2837,Z7239,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z446 65),(R Z4188 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1499 93),Z5235,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u43 Z2248 43),Z6214,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),Z7474,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4656 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1742,Z5435,Z1742,Z1742⟩,⟨(R u113 Z2514 113),Z6528,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3236 u64 64),Z7630,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3602,Z7837,(R u65 Z34 65)⟩,⟨Z1156,(R Z5090 u78 78),Z1156,Z1156⟩,⟨(R u70 Z1976 70),(R Z5663 u32 32),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2760,(R Z6873 u64 64),Z2760,Z2760⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨(R Z1333 u28 28),(R Z5170 u78 78),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5823 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2865 u64 64),Z7398,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u76 Z501 76),Z4232,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1537,(R Z5253 u112 112),Z1537,Z1537⟩,⟨(R u109 Z2316 109),Z6332,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7507 u88 88),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4756 u78 78),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1782,Z5473,Z1782,Z1782⟩,⟨(R u49 Z2532 49),Z6620,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3294,(R Z7665 u88 88),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3682,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1185,(R Z5108 u78 78),Z1185,Z1185⟩,⟨Z2022,(R (R Z5699 u112 112) u124 124),Z2022,Z2022⟩,⟨Z2780,(R Z7113 u88 88),Z2780,Z2780⟩⟩,⟨⟨Z341,Z3885,Z341,Z341⟩,⟨Z1353,(R (R Z5186 u78 78) u112 112),Z1353,Z1353⟩,⟨Z2203,(R (R Z5863 u112 112) u124 124),Z2203,Z2203⟩,⟨Z2893,Z7420,Z2893,Z2893⟩⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R Z4432 u32 32),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1589,Z5281,Z1589,Z1589⟩,⟨(R u45 Z2334 45),(R Z6400 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3176,(R Z7560 u64 64),Z3176,Z3176⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4779 u112 112),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1850,Z5519,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z6739,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3337,(R (R Z7684 u64 64) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z174,Z3756,Z174,Z174⟩,⟨Z1205,(R Z5125 u78 78),Z1205,Z1205⟩,⟨Z2052,(R Z5768 u32 32),Z2052,Z2052⟩,⟨Z2816,Z7196,Z2816,Z2816⟩⟩,⟨⟨(R u16 Z362 16),(R Z4140 u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1397,Z5218,Z1397,Z1397⟩,⟨(R u107 Z2230 107),Z6012,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2965,Z7442,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z732 16),(R Z4564 u32 32),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u93 Z1613 93),(R Z5300 u124 124),(R u93 Z1613 93),(R u93 Z1613 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6460 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3199,Z7600,Z3199,Z3199⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4859 u32 32),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1876,(R Z5577 u112 112),Z1876,Z1876⟩,⟨(R Z2675 u124 124),Z6804,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3491,Z7774,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,Z7810,(R u65 Z21 65)⟩,⟨Z1139,(R (R Z5063 u32 32) u78 78),Z1139,Z1139⟩,⟨(R u109 Z1925 109),Z5630,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2737,Z6851,Z2737,Z2737⟩⟩,⟨⟨(R u70 Z286 70),Z3827,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1304,(R (R Z5156 u32 32) u78 78),Z1304,Z1304⟩,⟨Z2081,Z5789,Z2081,Z2081⟩,⟨Z2841,(R Z7247 u64 64),Z2841,Z2841⟩⟩,⟨⟨Z466,Z4200,Z466,Z466⟩,⟨(R u93 Z1506 93),Z5240,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6296,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u43 Z3018 43),Z7479,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4696 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1756,(R Z5444 u32 32),Z1756,Z1756⟩,⟨(R u113 Z2518 113),Z6576,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3242,(R Z7641 u88 88),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,Z7843,(R u1 Z43 1)⟩,⟨Z1160,(R Z5095 u78 78),Z1160,Z1160⟩,⟨(R u70 Z1984 70),(R (R Z5667 u32 32) u112 112),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨Z2768,(R Z6883 u64 64),Z2768,Z2768⟩⟩,⟨⟨Z324,Z3868,Z324,Z324⟩,⟨(R u92 Z1337 92),(R Z5174 u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5831 u112 112),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2871,Z7406,Z2871,Z2871⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4244 u124 124),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1541 u29 29) u32 32),Z5257,(R (R Z1541 u29 29) u32 32),(R (R Z1541 u29 29) u32 32)⟩,⟨(R u109 Z2321 109),Z6342,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3119 45),Z7534,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z983 u84 84),(R Z4762 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u43 Z1793 43),Z5481,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R Z6670 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3312 u124 124),(R Z7669 u88 88),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1190,(R (R Z5112 u78 78) u124 124),Z1190,Z1190⟩,⟨Z2034,(R Z5753 u32 32),Z2034,Z2034⟩,⟨Z2784,Z7139,Z2784,Z2784⟩⟩,⟨⟨Z345,Z3983,Z345,Z345⟩,⟨(R Z1381 u28 28),(R (R Z5190 u78 78) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2210 43),(R (R Z5867 u112 112) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2928 113),(R Z7425 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4460 u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u93 Z1599 93),Z5286,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u45 Z2338 45),Z6414,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3182 u64 64),(R Z7569 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1042,Z4783,Z1042,Z1042⟩,⟨Z1858,(R Z5543 u32 32),Z1858,Z1858⟩,⟨(R u113 Z2614 113),Z6779,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3415,Z7701,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3761,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u20 Z1213 20),(R Z5130 u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2056,(R Z5772 u32 32),Z2056,Z2056⟩,⟨Z2820,(R Z7214 u64 64),Z2820,Z2820⟩⟩,⟨⟨Z372,(R (R Z4151 u32 32) u78 78),Z372,Z372⟩,⟨Z1412,Z5222,Z1412,Z1412⟩,⟨(R u107 Z2235 107),Z6118,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2979,Z7455,Z2979,Z2979⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4570 u32 32) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,(R (R Z5304 u112 112) u124 124),Z1617,Z1617⟩,⟨(R u49 Z2492 49),(R Z6472 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3203,(R Z7604 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z1097,(R (R Z4863 u32 32) u112 112),Z1097,Z1097⟩,⟨Z1881,(R Z5593 u112 112),Z1881,Z1881⟩,⟨(R (R Z2679 u84 84) u124 124),Z6811,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3512,Z7778,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R Z7817 u64 64),(R u65 Z25 65)⟩,⟨Z1148,(R Z5067 u78 78),Z1148,Z1148⟩,⟨Z1943,Z5641,Z1943,Z1943⟩,⟨Z2749,Z6857,Z2749,Z2749⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3831,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨Z1314,(R (R Z5162 u78 78) u124 124),Z1314,Z1314⟩,⟨Z2088,Z5798,Z2088,Z2088⟩,⟨Z2847,(R Z7264 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R Z481 u12 12),Z4208,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1513 93),(R Z5244 u124 124),(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2301 45),(R Z6304 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3044 107),(R Z7487 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z908,(R Z4704 u112 112),Z908,Z908⟩,⟨Z1771,(R Z5465 u32 32),Z1771,Z1771⟩,⟨Z2522,Z6586,Z2522,Z2522⟩,⟨Z3250,(R Z7654 u88 88),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3653,(R Z7850 u64 64),(R u65 Z63 65)⟩,⟨Z1164,(R (R Z5099 u78 78) u124 124),Z1164,Z1164⟩,⟨(R u70 Z1989 70),(R Z5671 u32 32),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2772,Z7073,Z2772,Z2772⟩⟩,⟨⟨Z330,Z3876,Z330,Z330⟩,⟨(R u92 Z1345 92),(R (R Z5178 u78 78) u112 112),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2177,(R Z5845 u112 112),Z2177,Z2177⟩,⟨Z2878,(R Z7411 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z551 107),(R Z4332 u32 32),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1547 93),(R Z5271 u32 32),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u109 Z2325 109),Z6350,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7538 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z988,(R Z4766 u78 78),Z988,Z988⟩,⟨(R u107 Z1827 107),(R Z5494 u112 112),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2556 113),(R Z6686 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R (R Z3316 u112 112) u124 124),(R Z7675 u88 88),(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1194,(R (R Z5117 u32 32) u78 78),Z1194,Z1194⟩,⟨Z2043,(R Z5757 u32 32),Z2043,Z2043⟩,⟨Z2795,(R Z7144 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z349,(R Z4012 u32 32),Z349,Z349⟩,⟨(R Z1385 u28 28),Z5209,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2222 43),Z5972,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2946,(R Z7429 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4496 u112 112),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1603,Z5290,Z1603,Z1603⟩,⟨(R u109 Z2363 109),Z6430,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3188,(R Z7573 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R Z1068 u29 29),(R Z4821 u112 112),(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1864,(R Z5547 u32 32),Z1864,Z1864⟩,⟨Z2628,Z6787,Z2628,Z2628⟩,⟨Z3454,Z7721,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3769,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1225 u32 32),(R Z5134 u78 78),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2060,(R (R Z5776 u32 32) u124 124),Z2060,Z2060⟩,⟨Z2827,Z7223,Z2827,Z2827⟩⟩,⟨⟨Z386,(R Z4164 u78 78),Z386,Z386⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5227,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨(R u107 Z2239 107),Z6162,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2991,Z7459,Z2991,Z2991⟩⟩,⟨⟨(R u16 Z781 16),(R Z4576 u32 32),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u92 Z1658 92),Z5308,(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2506 113),(R Z6480 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3207,Z7614,Z3207,Z3207⟩⟩,⟨⟨Z1104,(R Z4867 u32 32),Z1104,Z1104⟩,⟨Z1885,(R Z5610 u32 32),Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z6820 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3522,Z7784,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3579,Z7833,(R u65 Z29 65)⟩,⟨Z1152,(R Z5071 u78 78),Z1152,Z1152⟩,⟨(R Z1967 u6 6),(R Z5646 u112 112),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2756,Z6869,Z2756,Z2756⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3858,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨Z1324,(R Z5166 u78 78),Z1324,Z1324⟩,⟨(R Z2097 u112 112),(R Z5809 u112 112),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2856,(R Z7286 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u76 Z489 76),(R Z4216 u32 32),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1517 93),Z5249,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2312 45),Z6316,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7499,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R Z932 u84 84),(R Z4751 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1778,(R Z5469 u32 32),Z1778,Z1778⟩,⟨(R u49 Z2528 49),Z6596,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3261,(R Z7658 u88 88),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3672,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1168,(R Z5103 u78 78),Z1168,Z1168⟩,⟨Z2017,(R Z5688 u112 112),Z2017,Z2017⟩,⟨Z2776,(R Z7095 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z334,Z3881,Z334,Z334⟩,⟨(R u92 Z1349 92),(R Z5182 u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2199,(R Z5855 u112 112),Z2199,Z2199⟩,⟨(R Z2889 u88 88),Z7416,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4384 u32 32),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1554 93),(R Z5275 u32 32),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 Z2330 45),Z6384,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7552,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u20 Z995 20),Z4771,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1837,(R Z5502 u112 112),Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6696,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3322,(R Z7680 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨(R Z1198 u88 88),(R Z5121 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2048,(R Z5761 u32 32),Z2048,Z2048⟩,⟨Z2807,Z7189,Z2807,Z2807⟩⟩,⟨⟨Z353,(R Z4130 u78 78),Z353,Z353⟩,⟨(R u92 Z1391 92),Z5214,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2226 107),(R Z5984 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2959,(R (R Z7433 u64 64) u88 88),Z2959,Z2959⟩⟩,⟨⟨(R Z696 u6 6),(R Z4556 u32 32),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R u93 Z1609 93),(R Z5295 u124 124),(R u93 Z1609 93),(R u93 Z1609 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6442,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3195,(R (R Z7577 u64 64) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u93 Z1076 93),Z4837,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1870,(R Z5561 u112 112),Z1870,Z1870⟩,⟨(R u20 Z2647 20),(R Z6794 u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩,⟨Z3464,(R Z7732 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3813,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1279 u29 29),(R (R Z5148 u32 32) u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2065,(R (R (R Z5780 u32 32) u112 112) u124 124),Z2065,Z2065⟩,⟨Z2833,(R Z7233 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4172 u78 78) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1495 93),Z5231,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u43 Z2243 43),Z6182,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2995 u124 124),(R Z7467 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u16 (R Z803 u12 12) 16) u32 32),(R Z4584 u32 32),(R (R u16 (R Z803 u12 12) 16) u32 32),(R (R u16 (R Z803 u12 12) 16) u32 32)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5421 u32 32),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,(R Z7622 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z1113,(R (R Z4895 u112 112) u124 124),Z1113,Z1113⟩,⟨Z1889,(R Z5615 u32 32),Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z6824 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3536,Z7789,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3550,(R Z7795 u64 64),(R u1 Z18 1)⟩,⟨(R u70 Z1129 70),(R Z5059 u78 78),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨(R u45 Z1904 45),Z5623,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2726 113),Z6848,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3824,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u93 Z1292 93),(R (R Z5153 u32 32) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2076,(R (R Z5786 u32 32) u124 124),Z2076,Z2076⟩,⟨Z2838,Z7242,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z449 65),Z4194,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u93 Z1500 93),(R Z5237 u32 32),(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u43 Z2250 43),Z6216,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3009 43),Z7475,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4676 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1744,(R Z5438 u112 112),Z1744,Z1744⟩,⟨(R u113 Z2515 113),(R Z6530 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3238,(R Z7631 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z35,Z3603,(R Z7839 u64 64),Z35⟩,⟨Z1157,(R (R Z5092 u32 32) u78 78),Z1157,Z1157⟩,⟨(R u70 Z1979 70),(R Z5664 u32 32),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2762,Z6874,Z2762,Z2762⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨(R u92 Z1334 92),(R Z5171 u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5828 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),(R Z7399 u88 88),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z505,(R Z4234 u112 112),Z505,Z505⟩,⟨Z1538,Z5254,Z1538,Z1538⟩,⟨(R u109 Z2317 109),Z6334,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R Z7510 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z980,(R (R Z4758 u32 32) u78 78),Z980,Z980⟩,⟨Z1784,Z5474,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6626 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3299,(R (R Z7666 u64 64) u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3683,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1186,(R Z5109 u78 78),Z1186,Z1186⟩,⟨Z2026,(R Z5700 u112 112),Z2026,Z2026⟩,⟨Z2781,(R Z7114 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z342,Z3886,Z342,Z342⟩,⟨Z1358,(R (R Z5187 u78 78) u124 124),Z1358,Z1358⟩,⟨Z2204,(R Z5864 u112 112),Z2204,Z2204⟩,⟨(R u49 Z2902 49),Z7421,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u92 (R u76 Z611 76) 92),Z4448,(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1590,(R Z5282 u124 124),Z1590,Z1590⟩,⟨(R u45 Z2335 45),(R Z6402 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3179 u64 64),Z7564,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u20 Z1005 20),Z4780,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1852,(R Z5522 u32 32),Z1852,Z1852⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3353,(R Z7685 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3758,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨(R u20 Z1207 20),(R Z5126 u78 78),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2053,(R (R Z5769 u32 32) u112 112),Z2053,Z2053⟩,⟨Z2817,Z7198,Z2817,Z2817⟩⟩,⟨⟨Z363,(R Z4144 u78 78),Z363,Z363⟩,⟨Z1398,(R Z5219 u124 124),Z1398,Z1398⟩,⟨(R u107 Z2232 107),(R Z6026 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2971,(R Z7443 u64 64),Z2971,Z2971⟩⟩,⟨⟨Z750,(R Z4566 u32 32),Z750,Z750⟩,⟨(R u93 Z1614 93),Z5301,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u16 Z2453 16),(R Z6464 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3200,Z7601,Z3200,Z3200⟩⟩,⟨⟨Z1091,(R Z4860 u32 32),Z1091,Z1091⟩,⟨Z1877,(R (R Z5578 u112 112) u124 124),Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6805 u64 64),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3493,(R Z7775 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3564,(R Z7811 u64 64),(R u65 Z22 65)⟩,⟨(R u70 Z1140 70),(R Z5064 u78 78),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u109 Z1930 109),(R Z5633 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2742,Z6852,Z2742,Z2742⟩⟩,⟨⟨(R u70 Z289 70),Z3828,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1307,(R Z5159 u78 78),Z1307,Z1307⟩,⟨Z2082,(R Z5791 u112 112),Z2082,Z2082⟩,⟨Z2843,Z7257,Z2843,Z2843⟩⟩,⟨⟨Z477,Z4202,Z477,Z477⟩,⟨(R u93 Z1507 93),Z5241,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2298 45),Z6298,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3037 107),(R Z7482 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z883,(R (R Z4698 u112 112) u124 124),Z883,Z883⟩,⟨Z1768,(R Z5449 u112 112),Z1768,Z1768⟩,⟨(R u113 Z2519 113),Z6578,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3244,(R (R Z7642 u64 64) u88 88),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3637,(R Z7845 u64 64),(R u1 Z44 1)⟩,⟨Z1161,(R Z5096 u78 78),Z1161,Z1161⟩,⟨(R u70 Z1985 70),(R Z5668 u32 32),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2769,(R Z7041 u88 88),Z2769,Z2769⟩⟩,⟨⟨Z325,Z3873,Z325,Z325⟩,⟨Z1342,(R (R Z5175 u78 78) u124 124),Z1342,Z1342⟩,⟨Z2155,(R Z5838 u112 112),Z2155,Z2155⟩,⟨Z2872,Z7407,Z2872,Z2872⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4248,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1543 u29 29) u32 32),(R Z5268 u32 32),(R (R Z1543 u29 29) u32 32),(R (R Z1543 u29 29) u32 32)⟩,⟨(R u109 Z2322 109),Z6344,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 Z3134 109),Z7535,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4763 u78 78) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u107 Z1815 107),(R Z5483 u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2553 113),Z6674,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R (R Z3313 u112 112) u124 124),(R (R Z7672 u64 64) u88 88),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3708,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1191,(R Z5113 u78 78),Z1191,Z1191⟩,⟨Z2035,(R Z5754 u32 32),Z2035,Z2035⟩,⟨Z2785,Z7140,Z2785,Z2785⟩⟩,⟨⟨Z346,Z3984,Z346,Z346⟩,⟨(R Z1382 u28 28),(R (R Z5191 u78 78) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2212 43),(R Z5868 u112 112),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R Z7426 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z627 45),Z4464,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u93 Z1600 93),(R Z5287 u112 112),(R u93 Z1600 93),(R u93 Z1600 93)⟩,⟨(R u45 Z2339 45),Z6416,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3184 u64 64),(R Z7570 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R Z1063 u29 29),(R Z4803 u32 32),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1861,(R Z5544 u32 32),Z1861,Z1861⟩,⟨(R u113 Z2616 113),Z6780,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3417,Z7703,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3762,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u20 Z1214 20),(R Z5131 u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2057,(R Z5773 u32 32),Z2057,Z2057⟩,⟨Z2821,(R Z7215 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z373 16),(R (R Z4152 u32 32) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u92 Z1440 92),Z5223,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2236 107),Z6120,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2982,Z7456,Z2982,Z2982⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4571 u32 32) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1618,(R Z5305 u112 112),Z1618,Z1618⟩,⟨(R u49 Z2499 49),(R Z6474 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3204,Z7608,Z3204,Z3204⟩⟩,⟨⟨Z1099,(R Z4864 u32 32),Z1099,Z1099⟩,⟨Z1882,(R Z5595 u124 124),Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u124 124),Z6812,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3517,(R Z7781 u64 64),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,Z7819,(R u65 Z26 65)⟩,⟨Z1149,(R (R Z5068 u78 78) u112 112),Z1149,Z1149⟩,⟨Z1955,(R Z5643 u112 112),Z1955,Z1955⟩,⟨Z2750,(R Z6862 u64 64),Z2750,Z2750⟩⟩,⟨⟨(R u70 Z296 70),Z3842,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨Z1315,(R Z5163 u78 78),Z1315,Z1315⟩,⟨Z2091,(R Z5802 u112 112),Z2091,Z2091⟩,⟨Z2850,(R Z7271 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R Z483 u12 12),(R Z4213 u32 32),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1514 93),Z5245,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2307 45),Z6306,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3045 107),(R Z7488 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z927,(R Z4706 u112 112),Z927,Z927⟩,⟨Z1772,(R Z5466 u32 32),Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z6588,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3255,(R Z7655 u88 88),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3654,(R Z7851 u64 64),(R u65 Z64 65)⟩,⟨Z1165,(R Z5100 u78 78),Z1165,Z1165⟩,⟨Z1990,(R Z5675 u112 112),Z1990,Z1990⟩,⟨Z2773,(R Z7081 u64 64),Z2773,Z2773⟩⟩,⟨⟨Z331,Z3877,Z331,Z331⟩,⟨(R u92 Z1346 92),(R Z5179 u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2178,(R Z5846 u112 112),Z2178,Z2178⟩,⟨Z2880,Z7412,Z2880,Z2880⟩⟩,⟨⟨(R u107 Z554 107),(R Z4350 u112 112),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u93 Z1549 93),(R (R Z5272 u32 32) u112 112),(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 Z2326 109),(R Z6356 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3143 109),Z7540,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u20 Z990 20),(R Z4767 u78 78),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u107 Z1828 107),(R Z5499 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2557 113),(R Z6688 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3317,(R (R Z7677 u64 64) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R Z5118 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2044,(R (R Z5758 u32 32) u124 124),Z2044,Z2044⟩,⟨Z2796,(R Z7151 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z350,(R Z4031 u112 112),Z350,Z350⟩,⟨(R u92 Z1387 92),Z5210,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u43 Z2223 43),Z5976,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2949,(R Z7430 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4502 u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1605,Z5291,Z1605,Z1605⟩,⟨(R (R Z2381 u78 78) u112 112),Z6434,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3189,(R Z7574 u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u93 Z1070 93),Z4825,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1866,(R (R Z5548 u32 32) u124 124),Z1866,Z1866⟩,⟨Z2640,Z6788,Z2640,Z2640⟩,⟨Z3455,(R Z7722 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3771,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1254,(R (R Z5135 u78 78) u124 124),Z1254,Z1254⟩,⟨Z2061,(R Z5777 u32 32),Z2061,Z2061⟩,⟨Z2828,(R Z7226 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u70 Z392 70),(R Z4166 u78 78),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z5228,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2240 107),Z6174,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2992,(R Z7460 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4578 u32 32) u124 124),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u92 Z1664 92),(R Z5310 u124 124),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨(R u113 Z2507 113),(R Z6482 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3208,(R Z7617 u64 64),Z3208,Z3208⟩⟩,⟨⟨Z1106,Z4881,Z1106,Z1106⟩,⟨Z1886,(R Z5611 u32 32),Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z6821 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3524,(R Z7786 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3598,Z7834,(R u65 Z30 65)⟩,⟨Z1153,(R Z5072 u78 78),Z1153,Z1153⟩,⟨(R Z1968 u6 6),(R Z5647 u124 124),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2757,Z6870,Z2757,Z2757⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1325,(R (R Z5167 u78 78) u112 112),Z1325,Z1325⟩,⟨(R Z2099 u112 112),(R Z5810 u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2859,Z7288,Z2859,Z2859⟩⟩,⟨⟨Z495,Z4220,Z495,Z495⟩,⟨(R u93 Z1518 93),Z5250,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 Z2313 109),Z6320,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7503 u88 88),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z933 u84 84),(R Z4753 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1779,(R (R Z5470 u32 32) u124 124),Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6597 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3262,(R (R Z7659 u64 64) u88 88),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3675,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1172,(R (R Z5105 u32 32) u78 78),Z1172,Z1172⟩,⟨Z2018,(R Z5693 u112 112),Z2018,Z2018⟩,⟨Z2777,Z7098,Z2777,Z2777⟩⟩,⟨⟨Z335,Z3882,Z335,Z335⟩,⟨Z1350,(R (R Z5183 u78 78) u112 112),Z1350,Z1350⟩,⟨Z2200,(R Z5856 u112 112),Z2200,Z2200⟩,⟨(R Z2890 u88 88),Z7417,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R Z4402 u112 112),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1560,(R Z5276 u32 32),Z1560,Z1560⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7555,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u20 Z996 20),Z4772,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1838,(R Z5507 u124 124),Z1838,Z1838⟩,⟨(R u49 Z2588 49),(R Z6700 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3324,(R (R Z7681 u64 64) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3722,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1199 u88 88),(R (R Z5122 u78 78) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2049,(R Z5762 u32 32),Z2049,Z2049⟩,⟨Z2810,(R Z7190 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u16 Z358 16),(R Z4134 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1393 92),Z5215,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u107 Z2227 107),Z5994,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2960,Z7435,Z2960,Z2960⟩⟩,⟨⟨Z724,(R Z4558 u32 32),Z724,Z724⟩,⟨(R u93 Z1610 93),Z5296,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3196,Z7584,Z3196,Z3196⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4839 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1873,(R Z5567 u112 112),Z1873,Z1873⟩,⟨(R u20 Z2648 20),Z6797,(R u20 Z2648 20),(R u20 Z2648 20)⟩,⟨Z3465,Z7770,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3814,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1281 93),(R (R Z5149 u32 32) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2066,(R (R Z5781 u32 32) u112 112),Z2066,Z2066⟩,⟨Z2834,(R Z7234 u88 88),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z434 65),(R Z4176 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1496 93),(R Z5232 u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u43 Z2244 43),(R Z6186 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z2996 u124 124),Z7468,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4586 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5426 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2511 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3232 u64 64),Z7623,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z1121 u6 6),(R Z4896 u112 112),(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1890,(R Z5616 u32 32),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R Z6825 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3540,(R Z7790 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37159 ok37159)
