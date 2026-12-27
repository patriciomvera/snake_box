import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s21057 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123155503644696) (lf 90117) (lf 90117)) (node (lf 15906218149) (lf 138551887888456) (lf 15906218149) (lf 15906218149)) (lf 1876163) (lf 3522845)) (node (node (lf 2885787659) (lf 1116985074618007580) (lf 2885787659) (lf 2885787659)) (node (lf 1581247) (lf 8855446067257749012544) (lf 1581247) (lf 1581247)) (lf 9150634525732254580904) (lf 3375457)) (node (node (lf 1677910023) (lf 7822176178857304195102) (lf 1677910023) (lf 1677910023)) (node (lf 12322920481182758551622) (lf 130851279847436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1085498367919587536) (lf 116553870237724)) (node (node (lf 1351843) (lf 100066832859176) (lf 1351843) (lf 1351843)) (node (lf 1630359) (lf 107764085456946) (lf 1630359) (lf 1630359)) (lf 136905708437720) (lf 1144021520621748288))) (node (node (node (lf 1597587) (lf 9298023787849274884120) (lf 1597587) (lf 1597587)) (node (lf 7852154901) (lf 138552693194836) (lf 7852154901) (lf 7852154901)) (lf 6778560549) (lf 3244331)) (node (node (lf 9887797121270128132100) (lf 17046683676) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1026937276696404162) (lf 9371954905720602493000) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1941613) (lf 3457393)) (node (node (lf 1261021641035644936) (lf 116558836432926) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 53331750412365) (lf 129752305074196) (lf 53331750412365) (lf 53331750412365)) (lf 7852679253) (lf 954852741804097566)) (node (node (lf 10847144904496058220550) (lf 9372062974519473537064) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16711885013) (lf 129757942218856) (lf 16711885013) (lf 16711885013)) (lf 2056427) (lf 1080987068958376032))) (node (node (node (lf 13221666949) (lf 9150539907251877609496) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 9298023804341949300790) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257863) (lf 3547567)) (node (node (lf 13892837519) (lf 1135012667535654940) (lf 13892837519) (lf 13892837519)) (node (lf 57729259986953) (lf 9372063014101892137072) (lf 57729259986953) (lf 57729259986953)) (lf 1135039063399415980) (lf 3506557)) (node (node (lf 10671579283) (lf 7600923336363444011038) (lf 10671579283) (lf 10671579283)) (node (lf 15101206729) (lf 8707628904894762926116) (lf 15101206729) (lf 15101206729)) (lf 1135043461982863588) (lf 13423370312)) (node (node (lf 92919941079177) (lf 7600959372857044434988) (lf 92919941079177) (lf 92919941079177)) (node (lf 2056413) (lf 129756331606096) (lf 2056413) (lf 2056413)) (lf 1720444884832141374) (lf 1116976278524887064))) (node (node (node (lf 40133852209157) (lf 86866519113756) (lf 40133852209157) (lf 40133852209157)) (node (lf 1564735) (lf 7822320312737077985344) (lf 1564735) (lf 1564735)) (lf 132506789404873) (lf 3440975)) (node (node (lf 1946361877) (lf 1117009263874179100) (lf 1946361877) (lf 1946361877)) (node (lf 5302231115) (lf 129751499767816) (lf 5302231115) (lf 5302231115)) (lf 1144046262788374734) (lf 954870333587488792)) (node (node (lf 12819095703) (lf 7822347315643144585246) (lf 12819095703) (lf 12819095703)) (node (lf 1098999269854716100) (lf 127554489745446) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 17114783987) (lf 16913031292)) (node (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (lf 15101305045) (lf 3178765) (lf 6715371531134182948888)))) (node (node (node (node (lf 1138821) (lf 139648178307096) (lf 1138821) (lf 1138821)) (node (lf 4362444841) (lf 16643981388) (lf 4362444841) (lf 4362444841)) (lf 1990891) (lf 3473695)) (node (node (lf 11476770955) (lf 94563100622876) (lf 11476770955) (lf 11476770955)) (node (lf 1614019) (lf 9298276011418640646208) (lf 1614019) (lf 1614019)) (lf 7315742795) (lf 3490145)) (node (node (lf 3691241495) (lf 9371702681051725103134) (lf 3691241495) (lf 3691241495)) (node (lf 12322920480632667160590) (lf 1163278) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 132506990739664) (lf 131954482479132)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 6510288981) (lf 134152364916786) (lf 6510288981) (lf 6510288981)) (lf 8523849851) (lf 1080973874818842696))) (node (node (node (lf 1409392645) (lf 9298059816646293913624) (lf 1409392645) (lf 1409392645)) (node (lf 169332575600660) (lf 138553498501216) (lf 169332575600660) (lf 169332575600660)) (lf 15638241445) (lf 3391797)) (node (node (lf 11610988683) (lf 954863182198259740) (lf 11610988683) (lf 11610988683)) (node (lf 1630279) (lf 1135030259721961548) (lf 1630279) (lf 1630279)) (lf 68727060930605) (lf 3375481)) (node (node (lf 1261056275853246472) (lf 138549069316126) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 62128917192783) (lf 7674728321559367811092) (lf 62128917192783) (lf 62128917192783)) (lf 8121131109) (lf 1080950779504255006)) (node (node (lf 1035927981128999074) (lf 109962706092076) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15101272217) (lf 134156257230956) (lf 15101272217) (lf 15101272217)) (lf 1711436586065756268) (lf 1144037463741677664))) (node (node (node (lf 2617368583) (lf 9298167903037351002136) (lf 2617368583) (lf 2617368583)) (node (lf 1466539) (lf 9371846809433940754486) (lf 1466539) (lf 1466539)) (lf 16040911015) (lf 3342661)) (node (node (lf 14026924169) (lf 1135017065582231580) (lf 14026924169) (lf 14026924169)) (node (lf 99135164195684672269221896) (lf 6125057697579801018376) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 69826572574827) (lf 3408255)) (node (node (lf 1269899) (lf 9150449838557864919070) (lf 1269899) (lf 1269899)) (node (lf 1744981) (lf 127554355527716) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 14228414548)) (node (node (lf 92919873962120) (lf 1008900880974053420) (lf 92919873962120) (lf 92919873962120)) (node (lf 137453719077018) (lf 134155988795496) (lf 137453719077018) (lf 137453719077018)) (lf 140204310388927) (lf 6715326495137909162008))) (node (node (node (lf 11342520455) (lf 1080950779503951900) (lf 11342520455) (lf 11342520455)) (node (lf 69823216672799) (lf 9371846814931498893376) (lf 69823216672799) (lf 69823216672799)) (lf 136905372803301) (lf 3391829)) (node (node (lf 5704491029) (lf 1135030259721961500) (lf 5704491029) (lf 5704491029)) (node (lf 1053955576127045770) (lf 90169349013516) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 62129856946281) (lf 286748)) (node (node (lf 12953313433) (lf 9371873817837565493278) (lf 12953313433) (lf 12953313433)) (node (lf 1098999269653250196) (lf 114360350015526) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577781943) (lf 107214598144054)) (node (node (lf 59926403964965) (lf 139650191573046) (lf 59926403964965) (lf 59926403964965)) (lf 1843297) (lf 3293455) (lf 94568200896536)))) (node (node (node (node (lf 1138823) (lf 8264961083723387158552) (lf 1138823) (lf 1138823)) (node (lf 1369155863667114024) (lf 123159127523406) (lf 1369155863667114024) (lf 1369155863667114024)) (lf 8929278100447367282850) (lf 3195173)) (node (node (lf 13624500363) (lf 12214255644) (lf 13624500363) (lf 13624500363)) (node (lf 46734412161093) (lf 1080973869248512072) (lf 46734412161093) (lf 46734412161093)) (lf 16846266603) (lf 3195235)) (node (node (lf 12282175639) (lf 8855211861385427648542) (lf 12282175639) (lf 12282175639)) (node (lf 131405532717199) (lf 91269397528596) (lf 131405532717199) (lf 131405532717199)) (lf 16846332147) (lf 138546787147804)) (node (node (lf 774711505958748292) (lf 9371765736944066543656) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 6510288969) (lf 129754318340146) (lf 6510288969) (lf 6510288969)) (lf 17114833147) (lf 138551552344140))) (node (node (node (lf 4630814725) (lf 1116976278525280280) (lf 4630814725) (lf 4630814725)) (node (lf 11437512784544503480342) (lf 138555109113976) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 16443547845) (lf 3359031)) (node (node (lf 43432789794827) (lf 1144014369366392860) (lf 43432789794827) (lf 43432789794827)) (node (lf 15503794375) (lf 8855392031758801862734) (lf 15503794375) (lf 15503794375)) (lf 110016824868412175078228012) (lf 3506553)) (node (node (lf 14563877013) (lf 819741998700740638) (lf 14563877013) (lf 14563877013)) (node (lf 62128917192777) (lf 127553281785876) (lf 62128917192777) (lf 62128917192777)) (lf 7852564565) (lf 107213658619944)) (node (node (lf 1384489) (lf 131952938975276) (lf 1384489) (lf 1384489)) (node (lf 761931) (lf 114361960628286) (lf 761931) (lf 761931)) (lf 1711436585663037532) (lf 10200776728))) (node (node (node (lf 13355786375) (lf 9372026936926361485336) (lf 13355786375) (lf 13355786375)) (node (lf 2056363) (lf 8265096208204882935862) (lf 2056363) (lf 2056363)) (lf 66528037642343) (lf 3457353)) (node (node (lf 1712265) (lf 136347495530524) (lf 1712265) (lf 1712265)) (node (lf 128107668906181) (lf 91268592222216) (lf 128107668906181) (lf 128107668906181)) (lf 140203907735787) (lf 3539327)) (node (node (lf 1279072873654468620) (lf 7822320294045380313118) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 12544308438262711230484) (lf 1343524) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 7986896951) (lf 16107044899)) (node (node (lf 127554691563656) (lf 9371900847131911159852) (lf 127554691563656) (lf 127554691563656)) (lf 8389402717) (lf 140204243271870) (lf 7600770210677578252312))) (node (node (node (lf 110512261111941) (lf 11274616860) (lf 110512261111941) (lf 110512261111941)) (node (lf 140200686117047) (lf 7822347334334842257472) (lf 140200686117047) (lf 140200686117047)) (lf 128108474212521) (lf 3539285)) (node (node (lf 954846693886673028) (lf 1144046255204073500) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 59928820162573) (lf 97865930522636) (lf 59928820162573) (lf 59928820162573)) (lf 7584194665) (lf 100059182293020)) (node (node (lf 1581209) (lf 9371900839435329765406) (lf 1581209) (lf 1581209)) (node (lf 974919) (lf 127554758180906) (lf 974919) (lf 974919)) (lf 1693419988264583256) (lf 1135014320695902262)) (node (node (lf 7315234829) (lf 116561118134336) (lf 7315234829) (lf 7315234829)) (lf 193520556802128) (lf 3473689) (lf 9150359763266782461976)))) (node (node (node (node (lf 1204363) (lf 864774696439644184) (lf 1204363) (lf 1204363)) (node (lf 16308953267) (lf 139651802185806) (lf 16308953267) (lf 16308953267)) (lf 7047258149) (lf 3211559)) (node (node (lf 42333143932933) (lf 15033171996) (lf 42333143932933) (lf 42333143932933)) (node (lf 97926681115941660810297348) (lf 8855392028460266979400) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16040943819) (lf 3342697)) (node (node (lf 12282224791) (lf 105563719991326) (lf 12282224791) (lf 12282224791)) (node (lf 1071971074416623758) (lf 104463537258516) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2007157) (lf 13087522846)) (node (node (lf 1026915284114751620) (lf 9298113868637915480104) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286937) (lf 127557308317776) (lf 5973286937) (lf 5973286937)) (lf 17114816755) (lf 1008922877850550356))) (node (node (node (lf 10000375941) (lf 8855364980474223640600) (lf 10000375941) (lf 10000375941)) (node (lf 1107989974220161190) (lf 864791189114060854) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047274535) (lf 3408193)) (node (node (lf 10671480971) (lf 954868679756480540) (lf 10671480971) (lf 10671480971)) (node (lf 8486430125394151096454) (lf 9371954912317672259668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507057823917) (lf 3375485)) (node (node (lf 1946378259) (lf 9297978755151535980574) (lf 1946378259) (lf 1946378259)) (node (lf 132506252353743) (lf 91270471270436) (lf 132506252353743) (lf 132506252353743)) (lf 139104933028069) (lf 12214362166)) (node (node (lf 7046766631) (lf 7379517379178834346028) (lf 7046766631) (lf 7046766631)) (node (lf 614427) (lf 114362363281476) (lf 614427) (lf 614427)) (lf 16980484317) (lf 83567984214040))) (node (node (node (lf 13356032135) (lf 10603446300) (lf 13356032135) (lf 13356032135)) (node (lf 1581229) (lf 9371954895824997842998) (lf 1581229) (lf 1581229)) (lf 66527500509225) (lf 3457357)) (node (node (lf 12013707411) (lf 1117005965339246620) (lf 12013707411) (lf 12013707411)) (node (lf 8560262138234951729288) (lf 104462731952136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 878301993096364056)) (node (node (lf 1288063580369010710) (lf 9371846796239801221150) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 134705007206597) (lf 129753378816036) (lf 134705007206597) (lf 134705007206597)) (lf 16712130803) (lf 16643981379)) (node (node (lf 11611234443) (lf 109963377180726) (lf 11611234443) (lf 11611234443)) (lf 6241820701) (lf 3326211) (lf 9150296712871999160344))) (node (node (node (lf 110512261243017) (lf 92364077334556) (lf 110512261243017) (lf 110512261243017)) (node (lf 140200551833759) (lf 9371873836529263165504) (lf 140200551833759) (lf 140200551833759)) (lf 136904835670185) (lf 3359067)) (node (node (lf 116558434312324) (lf 92369580261406) (lf 116558434312324) (lf 116558434312324)) (node (lf 1695823) (lf 104463000387596) (lf 1695823) (lf 1695823)) (lf 132507192107241) (lf 109964249595932)) (node (node (lf 303139) (lf 9298239963929923944478) (lf 303139) (lf 303139)) (node (lf 1777863) (lf 104465013653546) (lf 1777863) (lf 1777863)) (lf 136905775554793) (lf 954870336271843392)) (node (node (lf 130303739125925) (lf 138551351017536) (lf 130303739125925) (lf 130303739125925)) (lf 106994141370981130044981282) (lf 3391773) (lf 109961363914776))))) (node (node (node (node (node (lf 90119) (lf 131951596797976) (lf 90119) (lf 90119)) (node (lf 130303739076749) (lf 139651399532616) (lf 130303739076749) (lf 130303739076749)) (lf 1925351) (lf 3359007)) (node (node (lf 2885804043) (lf 1134999473395925020) (lf 2885804043) (lf 2885804043)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (lf 9150666052579047833768) (lf 3408225)) (node (node (lf 3691192343) (lf 8264898036627138740254) (lf 3691192343) (lf 3691192343)) (node (lf 12322785372643846045710) (lf 134149814779916) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 132507124990184) (lf 116561319460892)) (node (node (lf 1368227) (lf 105564391079976) (lf 1368227) (lf 1368227)) (node (lf 2023575) (lf 114361155321906) (lf 2023575) (lf 2023575)) (lf 1121531563521933528) (lf 109964249628744))) (node (node (node (lf 7158066364012550996100) (lf 9371810764144247308312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7852040213) (lf 139652204838996) (lf 7852040213) (lf 7852040213)) (lf 15906709733) (lf 3309867)) (node (node (lf 9887797121271134789642) (lf 900819985864507420) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1026930679425286276) (lf 1008919572671742028) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 68726792478797) (lf 3482023)) (node (node (lf 1261056275853262868) (lf 123155906297886) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 62127843434573) (lf 130851816718356) (lf 62127843434573) (lf 62127843434573)) (lf 68727597867109) (lf 954870333990141982)) (node (node (lf 100616656707719) (lf 9372080988917983051816) (lf 100616656707719) (lf 100616656707719)) (node (lf 14564368537) (lf 130857453863016) (lf 14564368537) (lf 14564368537)) (lf 2072701) (lf 1135030259721961507))) (node (node (node (lf 13221798021) (lf 9298113859841822457880) (lf 13221798021) (lf 13221798021)) (node (lf 1564851) (lf 9371810780636921724982) (lf 1564851) (lf 1564851)) (lf 15638257831) (lf 3178821)) (node (node (lf 1171597) (lf 1144019866924613660) (lf 1171597) (lf 1171597)) (node (lf 44535120437257) (lf 9372081028500401651824) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930598572) (lf 3539325)) (node (node (lf 10671579275) (lf 7822284265248361283614) (lf 10671579275) (lf 10671579275)) (node (lf 16174948553) (lf 93469494558756) (lf 16174948553) (lf 16174948553)) (lf 1135043461982863572) (lf 1597516)) (node (node (lf 128104447402149) (lf 8265042159511796252716) (lf 128104447402149) (lf 128104447402149)) (node (lf 1810587) (lf 130855843250256) (lf 1810587) (lf 1810587)) (lf 1720444884832075838) (lf 1134990677302804504))) (node (node (node (lf 40134926082057) (lf 927828389891653660) (lf 40134926082057) (lf 40134926082057)) (node (lf 35738356211743) (lf 8265042170506912530496) (lf 35738356211743) (lf 35738356211743)) (lf 132506789404841) (lf 3457359)) (node (node (lf 46731190542357) (lf 1135023662652096540) (lf 46731190542357) (lf 46731190542357)) (node (lf 15772278987) (lf 134149546344456) (lf 15772278987) (lf 15772278987)) (lf 1144046262788341966) (lf 1080971123154092056)) (node (node (lf 12819095695) (lf 8265069173412979130398) (lf 12819095695) (lf 12819095695)) (node (lf 990910679573102740) (lf 129753513033766) (lf 990910679573102740) (lf 990910679573102740)) (lf 16577880247) (lf 17047249022)) (node (node (lf 3020251173) (lf 131953610063926) (lf 3020251173) (lf 3020251173)) (lf 16980386013) (lf 3244301) (lf 9150341748868272947224)))) (node (node (node (node (lf 1204357) (lf 7084369463003828371480) (lf 1204357) (lf 1204357)) (node (lf 7583834157) (lf 16912449612) (lf 7583834157) (lf 7583834157)) (lf 1925315) (lf 3490079)) (node (node (lf 13624254603) (lf 1080958476085461020) (lf 13624254603) (lf 13624254603)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (lf 7315742763) (lf 3514795)) (node (node (lf 10268893331) (lf 94568603549726) (lf 10268893331) (lf 10268893331)) (node (lf 131405666967755) (lf 104463134605326) (lf 131405666967755) (lf 131405666967755)) (lf 1990771) (lf 136347495194652)) (node (node (lf 3020234789) (lf 139649252048936) (lf 3020234789) (lf 3020234789)) (node (lf 5973385289) (lf 1458226) (lf 5973385289) (lf 5973385289)) (lf 8389615723) (lf 1144024269602144328))) (node (node (node (lf 2483134469) (lf 9371846792941266337816) (lf 2483134469) (lf 2483134469)) (node (lf 1499191) (lf 139653010145376) (lf 1499191) (lf 1499191)) (lf 16443613413) (lf 3424565)) (node (node (lf 11610988677) (lf 1008906378532012060) (lf 11610988677) (lf 11610988677)) (node (lf 5302198343) (lf 1144037459110920268) (lf 5302198343) (lf 5302198343)) (lf 68726792429645) (lf 3408249)) (node (node (lf 10268893333) (lf 139648580960286) (lf 10268893333) (lf 10268893333)) (node (lf 53331750395977) (lf 107762072190996) (lf 53331750395977) (lf 53331750395977)) (lf 8121131093) (lf 1144003926154002462)) (node (node (lf 1035920284480454790) (lf 11543347244) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 16711885001) (lf 1933420) (lf 16711885001) (lf 16711885001)) (lf 1711436586065756252) (lf 1144046259834699888))) (node (node (node (lf 4765048839) (lf 9371954879332323426328) (lf 4765048839) (lf 4765048839)) (node (lf 1466523) (lf 1008906378532192310) (lf 1466523) (lf 1466523)) (lf 16577781927) (lf 3342663)) (node (node (lf 1712271) (lf 1144024264971190300) (lf 1712271) (lf 1712271)) (node (lf 99135754527527676485877768) (lf 90169080578056) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 69826572574799) (lf 3441023)) (node (node (lf 1279038238836817932) (lf 9298023791147809767454) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 64327135043605) (lf 129753378816036) (lf 64327135043605) (lf 64327135043605)) (lf 8523817079) (lf 14227767363)) (node (node (lf 127554691580068) (lf 8265069181109560524844) (lf 127554691580068) (lf 127554691580068)) (node (lf 1810525) (lf 130857722298476) (lf 1810525) (lf 1810525)) (lf 140204511772910) (lf 7084261376612771282968))) (node (node (node (lf 92919001325703) (lf 1116979577059786780) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953575607) (lf 1116998268757835840) (lf 12953575607) (lf 12953575607)) (lf 132506789388489) (lf 3424597)) (node (node (lf 117108257235091) (lf 1144037459110920220) (lf 117108257235091) (lf 117108257235091)) (node (lf 59928551710733) (lf 90169349013516) (lf 59928551710733) (lf 59928551710733)) (lf 7584211053) (lf 1335324)) (node (node (lf 15100797081) (lf 8265096195010743402526) (lf 15100797081) (lf 15100797081)) (node (lf 729159) (lf 127554489745446) (lf 729159) (lf 729159)) (lf 2039929) (lf 954870335600754742)) (node (node (lf 59926403964941) (lf 109964048269376) (lf 59926403964941) (lf 59926403964941)) (lf 1585320401323098192) (lf 3375385) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204359) (lf 9297978751853001097240) (lf 1204359) (lf 1204359)) (node (lf 167133283975208) (lf 131955220676686) (lf 167133283975208) (lf 167133283975208)) (lf 7315726437) (lf 3309861)) (node (node (lf 7453250302387237781643) (lf 12885426204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 55530505183301) (lf 8265069196502723313736) (lf 55530505183301) (lf 55530505183301)) (lf 15906726091) (lf 3309923)) (node (node (lf 10671546515) (lf 9150359766565317345310) (lf 10671546515) (lf 10671546515)) (node (lf 1071971074416656582) (lf 93468420816916) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 16443662515) (lf 138551552344092)) (node (node (lf 1026915284316102818) (lf 9298023796645367906344) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8120967257) (lf 127556503011396) (lf 8120967257) (lf 8120967257)) (lf 16980599027) (lf 139651063988300))) (node (node (node (lf 10000343173) (lf 1134990677303197720) (lf 10000343173) (lf 10000343173)) (node (lf 135801968418983) (lf 139654620758136) (lf 135801968418983) (lf 135801968418983)) (lf 16443547813) (lf 3424567)) (node (node (lf 43432789794823) (lf 900825483422728220) (lf 43432789794823) (lf 43432789794823)) (node (lf 13490512007) (lf 8855446074954330406990) (lf 13490512007) (lf 13490512007)) (lf 139104396091627) (lf 3539321)) (node (node (lf 972861642219094152) (lf 7600878300367170224158) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 123709085573321) (lf 129752305074196) (lf 123709085573321) (lf 123709085573321)) (lf 139104933028083) (lf 1144021519011135528)) (node (node (lf 2751782949) (lf 136350985551916) (lf 2751782949) (lf 2751782949)) (node (lf 1007709) (lf 129755123646526) (lf 1007709) (lf 1007709)) (lf 16980599021) (lf 819738698689249304))) (node (node (node (lf 11208351879) (lf 9372062965723380514840) (lf 11208351879) (lf 11208351879)) (node (lf 12819194011) (lf 9298113876334496874550) (lf 12819194011) (lf 12819194011)) (lf 66528037642313) (lf 3539273)) (node (node (lf 114358739894408) (lf 138546787221532) (lf 114358739894408) (lf 114358739894408)) (node (lf 8560262142083443769540) (lf 8560036922513145774088) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192090831) (lf 107213658325027)) (node (node (lf 1279072873654419468) (lf 8265042151815214858270) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 12544308436063486509076) (lf 104464611000356) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 8523800679) (lf 16107044931)) (node (node (lf 1342096881098178570) (lf 9371954890327439704108) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 6510321693) (lf 1148555360443678910) (lf 7822131139562495524888))) (node (node (node (lf 11342651529) (lf 819747494782369820) (lf 11342651529) (lf 11342651529)) (node (lf 12819292319) (lf 8265069192104676802624) (lf 12819292319) (lf 12819292319)) (lf 136905372803273) (lf 3359063)) (node (node (lf 116558434312338) (lf 1135043453861691420) (lf 116558434312338) (lf 116558434312338)) (node (lf 59928551661581) (lf 127552744914956) (lf 59928551661581) (lf 59928551661581)) (lf 7584194641) (lf 100060054863900)) (node (node (lf 1843353) (lf 9150593953745941037086) (lf 1843353) (lf 1843353)) (node (lf 581655) (lf 129753781469226) (lf 581655) (lf 581655)) (lf 13872496543863466164312) (lf 1144014371850010678)) (node (node (lf 59926403915789) (lf 123158187999296) (lf 59926403915789) (lf 59926403915789)) (lf 193520556769360) (lf 3490073) (lf 9371720692151699734552)))) (node (node (node (node (lf 1335435) (lf 7822284261949826400280) (lf 1335435) (lf 1335435)) (node (lf 1089971177395601554) (lf 123159530176596) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 7852630117) (lf 3326247)) (node (node (lf 42334217805837) (lf 16107044892) (lf 42334217805837) (lf 42334217805837)) (node (lf 97926681115943859833552900) (lf 9298113886230101524552) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040943787) (lf 3178861)) (node (node (lf 12282159239) (lf 109961766567966) (lf 12282159239) (lf 12282159239)) (node (lf 1071970524325265550) (lf 107762072190996) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 68727597867123) (lf 819744752982736926)) (node (node (lf 1368103) (lf 9298167911833444024360) (lf 1368103) (lf 1368103)) (node (lf 8120901657) (lf 129756331606096) (lf 8120901657) (lf 8120901657)) (lf 17114816747) (lf 1144030862041055267))) (node (node (node (lf 11074117765) (lf 9371873814539030609944) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220161174) (lf 7600923349557583544374) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7449927719) (lf 3440961)) (node (node (lf 13892706443) (lf 1008911876090232860) (lf 13892706443) (lf 13892706443)) (node (lf 1646665) (lf 9298239993616737894484) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 3391869)) (node (node (lf 1946378251) (lf 9371765731446508404766) (lf 1946378251) (lf 1946378251)) (node (lf 15101206735) (lf 8560036937906308562980) (lf 15101206735) (lf 15101206735)) (lf 139104933028053) (lf 13087719478)) (node (node (lf 2751766537) (lf 8264961094718503436332) (lf 2751766537) (lf 2751766537)) (node (lf 1007643) (lf 127556503011396) (lf 1007643) (lf 1007643)) (lf 1139548161054703836) (lf 927825091356753944))) (node (node (node (lf 7305658333200028598407) (lf 819741997224149020) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 2072769) (lf 9372080996614564446262) (lf 2072769) (lf 2072769)) (lf 108807751488355205487820840) (lf 3490125)) (node (node (lf 12013723795) (lf 1135020364117164060) (lf 12013723795) (lf 12013723795)) (node (lf 8560262142083443769480) (lf 7674728314962298044424) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9372026984762366017742) (lf 878307490654584856)) (node (node (lf 1288063580369010702) (lf 1080950779504328734) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 121510330671253) (lf 134151425392676) (lf 121510330671253) (lf 121510330671253)) (lf 17114800375) (lf 16644595832)) (node (node (lf 15772000427) (lf 12214435894) (lf 15772000427) (lf 15772000427)) (lf 8389369933) (lf 3350935) (lf 9297870665461944008728))) (node (node (node (lf 7379454317793297612932) (lf 954855485616750620) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1144019871287656606) (lf 9150539929242110165056) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 9150666052579048063176) (lf 3391835)) (node (node (lf 1237015) (lf 6715371534432717832222) (lf 1237015) (lf 1237015)) (node (lf 61028331806735) (lf 107761535320076) (lf 61028331806735) (lf 61028331806735)) (lf 132507192107217) (lf 13086851100)) (node (node (lf 319523) (lf 9372026940224896368670) (lf 319523) (lf 319523)) (node (lf 2023641) (lf 107763548586026) (lf 2023641) (lf 2023641)) (lf 136905641238745) (lf 1008913531800387648)) (node (node (lf 11611234445) (lf 139650862661696) (lf 11611234445) (lf 11611234445)) (lf 1892581) (lf 3440925) (lf 10201169944))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136349643374616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906218125) (lf 14227767372) (lf 15906218125) (lf 15906218125)) (lf 1990887) (lf 3408159)) (node (node (lf 9597722763) (lf 1144006672784883740) (lf 9597722763) (lf 9597722763)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (lf 9150666052578913616040) (lf 3440993)) (node (node (lf 2080563219) (lf 8855193846986918133790) (lf 2080563219) (lf 2080563219)) (node (lf 12322920481182758551566) (lf 90169483231246) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 132507124990160) (lf 131948911812636)) (node (node (lf 1400995) (lf 116559507521576) (lf 1400995) (lf 1400995)) (node (lf 135254427353238) (lf 127555295051826) (lf 135254427353238) (lf 135254427353238)) (lf 136905708339416) (lf 927851487487967304))) (node (node (node (lf 872488965) (lf 7822320290746845429784) (lf 872488965) (lf 872488965)) (node (lf 169328146415636) (lf 131956428636256) (lf 169328146415636) (lf 169328146415636)) (lf 16443580645) (lf 3326251)) (node (node (lf 81000834017453136196747268) (lf 100060658843676) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8412670170696942895236) (lf 1080977167783411788) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 62129722662989) (lf 3506545)) (node (node (lf 10330573011789929414664) (lf 131951999451166) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 53331750412361) (lf 134150351650836) (lf 53331750412361) (lf 53331750412361)) (lf 68727597867093) (lf 1008895937332641822)) (node (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101272265) (lf 134155988795496) (lf 15101272265) (lf 15101272265)) (lf 68727732084845) (lf 1135030259721961539))) (node (node (node (lf 7231862348606289805445) (lf 9371900836136794882072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564843) (lf 8265042165009354391606) (lf 1564843) (lf 1564843)) (lf 16577847527) (lf 3227973)) (node (node (lf 14026924173) (lf 1080973869248479260) (lf 14026924173) (lf 14026924173)) (node (lf 57729259970569) (lf 81372987424776) (lf 57729259970569) (lf 57729259970569)) (lf 1135039063399366828) (lf 3359103)) (node (node (lf 1302683) (lf 8265006123018195828766) (lf 1302683) (lf 1302683)) (node (lf 16175079633) (lf 97867541135396) (lf 16175079633) (lf 16175079633)) (lf 1135041812513980628) (lf 13826023502)) (node (node (lf 128104447402121) (lf 9371846803936382615596) (lf 128104447402121) (lf 128104447402121)) (node (lf 2056395) (lf 134154378182736) (lf 2056395) (lf 2056395)) (lf 1720444884563640382) (lf 1143997876691763224))) (node (node (node (lf 9740061028098481635332) (lf 954849988058529820) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 69823350956087) (lf 8855337980866691924032) (lf 69823350956087) (lf 69823350956087)) (lf 136904835915945) (lf 3539279)) (node (node (lf 5704458261) (lf 1144030862041055260) (lf 5704458261) (lf 5704458261)) (node (lf 13893197963) (lf 7674512144379207122956) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758) (lf 1135014318682636312)) (node (node (lf 855771350710796430) (lf 8855364983772758523934) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1098999269854716052) (lf 134151559610406) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 17114783975) (lf 878307492667850806)) (node (node (lf 3020251149) (lf 136351656640566) (lf 3020251149) (lf 3020251149)) (lf 16980353237) (lf 3293453) (lf 9297915701458217795608)))) (node (node (node (node (lf 1335429) (lf 819738700165857304) (lf 1335429) (lf 1335429)) (node (lf 7583834153) (lf 17046683724) (lf 7583834153) (lf 7583834153)) (lf 1925283) (lf 3522847)) (node (node (lf 13624270987) (lf 1116987273641295900) (lf 13624270987) (lf 13624270987)) (node (lf 1663171) (lf 927851479636213832) (lf 1663171) (lf 1663171)) (lf 7449960491) (lf 3539297)) (node (node (lf 10671562903) (lf 774706002426953758) (lf 10671562903) (lf 10671562903)) (node (lf 131405666967695) (lf 90169885884436) (lf 131405666967695) (lf 131405666967695)) (lf 7852679219) (lf 136347495456796)) (node (node (lf 88255274378863047984037892) (lf 7084369471799921393704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8120901717) (lf 114361155321906) (lf 8120901717) (lf 8120901717)) (lf 8523833459) (lf 113262784528460))) (node (node (node (lf 4630618117) (lf 927825091357147160) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 138554572243056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15906676933) (lf 3506485)) (node (node (lf 94567463469188) (lf 1116992771199516700) (lf 94567463469188) (lf 94567463469188)) (node (lf 98531217785703672605851654) (lf 1117024657037197388) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68726792233005) (lf 3424633)) (node (node (lf 84122774184073) (lf 7084369466302363254814) (lf 84122774184073) (lf 84122774184073)) (node (lf 62127843418185) (lf 8707800032884510294036) (lf 62127843418185) (lf 62127843418185)) (lf 8389566565) (lf 13087604776)) (node (node (lf 8486322021408760414342) (lf 113261241024556) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270233) (lf 1949806) (lf 14564270233) (lf 14564270233)) (lf 1711436586065690716) (lf 1144052856904466556))) (node (node (node (lf 10134560903) (lf 9150666008041444212760) (lf 10134560903) (lf 10134560903)) (node (lf 2056371) (lf 1144014369366573110) (lf 2056371) (lf 2056371)) (lf 15503777959) (lf 3408201)) (node (node (lf 1155209) (lf 116553870311452) (lf 1155209) (lf 1155209)) (node (lf 128106595147973) (lf 8560027915313891016712) (lf 128106595147973) (lf 128106595147973)) (lf 69826438324303) (lf 3473791)) (node (node (lf 10478164980977407000588) (lf 9371810767442782191646) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12544308438262711230532) (lf 130852890460196) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 8121147447) (lf 14228676692)) (node (node (lf 1044928033423917192) (lf 8265096202707324796972) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510321749) (lf 134156257230956) (lf 6510321749) (lf 6510321749)) (lf 140204511772862) (lf 7379409281792660979736))) (node (node (node (lf 10268778629) (lf 1134993975837704220) (lf 10268778629) (lf 10268778629)) (node (lf 17114341567) (lf 1135012667535753280) (lf 17114341567) (lf 17114341567)) (lf 132506789388457) (lf 3473749)) (node (node (lf 117108257235077) (lf 1117024657037197340) (lf 117108257235077) (lf 117108257235077)) (node (lf 59928820162629) (lf 91268860657676) (lf 59928820162629) (lf 59928820162629)) (lf 7584211049) (lf 548892)) (node (node (lf 1581215) (lf 8855392005370522796062) (lf 1581215) (lf 1581215)) (node (lf 974937) (lf 134151559610406) (lf 974937) (lf 974937)) (lf 13872496543863466164312) (lf 1008913531129298998)) (node (node (lf 3020201997) (lf 12885524544) (lf 3020201997) (lf 3020201997)) (lf 1585320401323098192) (lf 3408153) (lf 7822194189957278826520)))) (node (node (node (node (lf 1335431) (lf 9371765728147973521432) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 136353267253326) (lf 1466419) (lf 1466419)) (lf 7852597349) (lf 3326245)) (node (node (lf 1155085) (lf 622620) (lf 1155085) (lf 1155085)) (node (lf 46734412128261) (lf 8855365006862502707272) (lf 46734412128261) (lf 46734412128261)) (lf 15906726059) (lf 3342691)) (node (node (lf 12282159251) (lf 9371720695450234617886) (lf 12282159251) (lf 12282159251)) (node (lf 936862535504150670) (lf 93468420816916) (lf 936862535504150670) (lf 936862535504150670)) (lf 16577880243) (lf 139651063988252)) (node (node (lf 8412490009117514285188) (lf 9371810772940340330536) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6510288921) (lf 134153572876356) (lf 6510288921) (lf 6510288921)) (lf 16980599019) (lf 1008922871206674467))) (node (node (node (lf 11074084997) (lf 1143997876692156440) (lf 11074084997) (lf 11074084997)) (node (lf 105015642742935) (lf 139654889193596) (lf 105015642742935) (lf 105015642742935)) (lf 15369543845) (lf 3350935)) (node (node (lf 1215988393071165446) (lf 105558217064476) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 15503843527) (lf 9150593983432754987092) (lf 15503843527) (lf 15503843527)) (lf 132507057873069) (lf 3187075)) (node (node (lf 1269787) (lf 7822239229252087496734) (lf 1269787) (lf 1269787)) (node (lf 132505178595529) (lf 130851816718356) (lf 132505178595529) (lf 132505178595529)) (lf 136905641320661) (lf 12214255651)) (node (node (lf 57727112241189) (lf 138550008840236) (lf 57727112241189) (lf 57727112241189)) (node (lf 761883) (lf 130854635290686) (lf 761883) (lf 761883)) (lf 16980549869) (lf 864774695634042904))) (node (node (node (lf 13355835527) (lf 9372080980121890029592) (lf 13355835527) (lf 13355835527)) (node (lf 16845889707) (lf 9371900852629469298742) (lf 16845889707) (lf 16845889707)) (lf 66528037642281) (lf 3375437)) (node (node (lf 10134659219) (lf 139646433067036) (lf 10134659219) (lf 10134659219)) (node (lf 7969930299079227113608) (lf 127552476479496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203907735783) (lf 1597475)) (node (node (lf 1302559) (lf 8855337962174994251806) (lf 1302559) (lf 1302559)) (node (lf 12544308438262509764628) (lf 107763145932836) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 8523800631) (lf 16107724912)) (node (node (lf 10994736873683535806474) (lf 9372062976718496792620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 6241820749) (lf 3227907) (lf 8264852997332330070040))) (node (node (node (lf 13490135177) (lf 864783491727163420) (lf 13490135177) (lf 13490135177)) (node (lf 17114325175) (lf 8855365002464456196160) (lf 17114325175) (lf 17114325175)) (lf 136905372803241) (lf 3424599)) (node (node (lf 954846693886673028) (lf 1144050653250650140) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 100344827939109294114947140) (lf 129751768203276) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7584161873) (lf 107214597963804)) (node (node (lf 1843393) (lf 9298167906335885885470) (lf 1843393) (lf 1843393)) (node (lf 974871) (lf 134151828045866) (lf 974871) (lf 974871)) (lf 1693419988264484952) (lf 900827140743299136)) (node (node (lf 11611234469) (lf 131954281152576) (lf 11611234469) (lf 11611234469)) (lf 15101272273) (lf 3522841) (lf 100065759117336)))) (node (node (node (node (lf 1597579) (lf 8855301930079440338968) (lf 1597579) (lf 1597579)) (node (lf 3422855189) (lf 131955623329876) (lf 3422855189) (lf 3422855189)) (lf 7315693637) (lf 3162411)) (node (node (lf 9887652997285959254020) (lf 16643981340) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 125908377215173) (lf 9371900862525073948744) (lf 125908377215173) (lf 125908377215173)) (lf 15772246187) (lf 3342701)) (node (node (lf 6715326495144419672198) (lf 10603823134) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1712209) (lf 114359142055956) (lf 1712209) (lf 1712209)) (lf 8121131123) (lf 900809546275553310)) (node (node (lf 10846928731713944436742) (lf 9371954888128416448552) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 15101272277) (lf 134154378182736) (lf 15101272277) (lf 15101272277)) (lf 2089211) (lf 1144030862041055299))) (node (node (node (lf 13221601413) (lf 8265096191712208519192) (lf 13221601413) (lf 13221601413)) (node (lf 1107986125593821334) (lf 8265006136212335362102) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6912794663) (lf 3506497)) (node (node (lf 10671480967) (lf 1080969471201902620) (lf 10671480967) (lf 10671480967)) (node (lf 57729259987013) (lf 9372026969911710318676) (lf 57729259987013) (lf 57729259987013)) (lf 1135039063399416036) (lf 3416479)) (node (node (lf 2080595987) (lf 7379562407478526738462) (lf 2080595987) (lf 2080595987)) (node (lf 16174948559) (lf 91270471270436) (lf 16174948559) (lf 16174948559)) (lf 136905641205973) (lf 12886237248)) (node (node (lf 7046766629) (lf 9371765739143089799212) (lf 7046766629) (lf 7046766629)) (node (lf 1558312547454107674) (lf 129755526299716) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 2089087) (lf 954846689523630104))) (node (node (node (lf 1122313) (lf 864777994168942620) (lf 1122313) (lf 1122313)) (node (lf 2072749) (lf 900825483691229248) (lf 2072749) (lf 2072749)) (lf 108807456308923179341512744) (lf 3359055)) (node (node (lf 801725406134829203) (lf 1144027563506122780) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 8560262142083443753096) (lf 8707800026287440527368) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144046262788374758) (lf 900827138058944536)) (node (node (lf 1288063580368977934) (lf 1134993975838081054) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 134705007206549) (lf 97867675353126) (lf 134705007206549) (lf 134705007206549)) (lf 16712130791) (lf 16912449571)) (node (node (lf 15771984011) (lf 113261912113206) (lf 15771984011) (lf 15771984011)) (lf 6241755165) (lf 3547567) (lf 9371657641756916432920))) (node (node (node (lf 1138699) (lf 1008898681950502940) (lf 1138699) (lf 1138699)) (node (lf 1581121) (lf 9298113881832055013440) (lf 1581121) (lf 1581121)) (lf 9150666052579048063144) (lf 3440987)) (node (node (lf 1677910035) (lf 7084306415907579953182) (lf 1677910035) (lf 1677910035)) (node (lf 61028197556239) (lf 114358605185036) (lf 61028197556239) (lf 61028197556239)) (lf 132507192074449) (lf 116553869975580)) (node (node (lf 352291) (lf 9372080983420424912926) (lf 352291) (lf 352291)) (node (lf 1777815) (lf 114360618450986) (lf 1777815) (lf 1777815)) (lf 1121531563521933528) (lf 1080971125838446656)) (node (node (lf 15906218155) (lf 116561655005256) (lf 15906218155) (lf 15906218155)) (lf 1925349) (lf 3473693) (lf 113259898847256))))) (node (node (node (node (node (lf 1106053) (lf 138548666662936) (lf 1106053) (lf 1106053)) (node (lf 1062944631225090188) (lf 15033172044) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1892547) (lf 3440927)) (node (node (lf 10403029131) (lf 11543085084) (lf 10403029131) (lf 10403029131)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (lf 7449976939) (lf 3473761)) (node (node (lf 2080563207) (lf 9297915704756752678942) (lf 2080563207) (lf 2080563207)) (node (lf 12322920481182758518798) (lf 90169483231246) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 132507124957392) (lf 131948912074780)) (node (node (lf 1466531) (lf 123156577386536) (lf 1466531) (lf 1466531)) (node (lf 1777753) (lf 129754318340146) (lf 1777753) (lf 1777753)) (lf 136905574121688) (lf 954873085252239432))) (node (node (node (lf 1409359877) (lf 8265042148516679974936) (lf 1409359877) (lf 1409359877)) (node (lf 169332575715348) (lf 136354475212896) (lf 169332575715348) (lf 169332575715348)) (lf 15638241477) (lf 3211569)) (node (node (lf 9887797121271134789636) (lf 927841584031383580) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1026937276495052932) (lf 1080987063388209228) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 68727060930637) (lf 3252619)) (node (node (lf 1261056275853262856) (lf 136350046027806) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 62127843434569) (lf 1212436) (lf 62127843434569) (lf 62127843434569)) (lf 8389599349) (lf 1080950779503992862)) (node (node (lf 819747502366670982) (lf 105564659515436) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 16711950553) (lf 1900648) (lf 16711950553) (lf 16711950553)) (lf 14020088513050675347548) (lf 1135030264486920288))) (node (node (node (lf 1006706695) (lf 9150593950447406153752) (lf 1006706695) (lf 1006706695)) (node (lf 1564827) (lf 9298059833138968330294) (lf 1564827) (lf 1564827)) (lf 16040911047) (lf 3293509)) (node (node (lf 1171593) (lf 1117002666804314140) (lf 1171593) (lf 1171593)) (node (lf 99135754527527676485877828) (lf 81372987424776) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1957999) (lf 3383707)) (node (node (lf 1269907) (lf 8855301933377975222302) (lf 1269907) (lf 1269907)) (node (lf 1080987069898670280) (lf 114360215797796) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1135043461982748884) (lf 14227767331)) (node (node (lf 128104447385737) (lf 927836086473424940) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663131) (lf 130857453863016) (lf 1663131) (lf 1663131)) (lf 14093884496544902529086) (lf 86871619387416))) (node (node (node (lf 10268778631) (lf 1008893184392282140) (lf 10268778631) (lf 10268778631)) (node (lf 69823350956063) (lf 9150485886046581620800) (lf 69823350956063) (lf 69823350956063)) (lf 128108608430249) (lf 3375445)) (node (node (lf 1946329093) (lf 1117015860944044060) (lf 1946329093) (lf 1946329093)) (node (lf 15772246155) (lf 81373255860236) (lf 15772246155) (lf 15772246155)) (lf 1974385) (lf 1144021517937393688)) (node (node (lf 1302681) (lf 9298086841542593069086) (lf 1302681) (lf 1302681)) (node (lf 1098997070629994644) (lf 1359910) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114783927) (lf 900827140072210486)) (node (node (lf 7315234859) (lf 138550679928886) (lf 7315234859) (lf 7315234859)) (lf 138553499295956) (lf 3244303) (lf 9371702677753190219800)))) (node (node (node (node (lf 1597573) (lf 7822239225953552613400) (lf 1597573) (lf 1597573)) (node (lf 167130062749736) (lf 116562057658446) (lf 167130062749736) (lf 167130062749736)) (lf 1990851) (lf 3178789)) (node (node (lf 11476885643) (lf 1144008871808172060) (lf 11476885643) (lf 11476885643)) (node (lf 1613893) (lf 1008916274136842312) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3162467)) (node (node (lf 10268893319) (lf 7822194193255813709854) (lf 10268893319) (lf 10268893319)) (node (lf 131405532717255) (lf 90169885884436) (lf 131405532717255) (lf 131405532717255)) (lf 16577896691) (lf 138546786885660)) (node (node (lf 95119098552453) (lf 7822239234749645635624) (lf 95119098552453) (lf 95119098552453)) (node (lf 5973385241) (lf 127555295051826) (lf 5973385241) (lf 5973385241)) (lf 8523833451) (lf 116561319460940))) (node (node (node (lf 4630683653) (lf 1080947480969445400) (lf 4630683653) (lf 4630683653)) (node (lf 11437512780695877238806) (lf 139654083887216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15906676901) (lf 3522869)) (node (node (lf 1171471) (lf 1135007169977434140) (lf 1171471) (lf 1171471)) (node (lf 13893181639) (lf 1144050653250650188) (lf 13893181639) (lf 13893181639)) (lf 110016382146554406048989228) (lf 3449251)) (node (node (lf 10268876937) (lf 7379517371482252951582) (lf 10268876937) (lf 10268876937)) (node (lf 62128917192781) (lf 114359142055956) (lf 62128917192781) (lf 62128917192781)) (lf 8389566549) (lf 900827139132686376)) (node (node (lf 1035927981061849222) (lf 123156845821996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16711884953) (lf 1998964) (lf 16711884953) (lf 16711884953)) (lf 14020088513050675347548) (lf 711652306021744664))) (node (node (node (lf 11208302727) (lf 9298239960631389061144) (lf 11208302727) (lf 11208302727)) (node (lf 1400987) (lf 9371873831031705026614) (lf 1400987) (lf 1400987)) (lf 1908841) (lf 3424585)) (node (node (lf 1712269) (lf 131948912148508) (lf 1712269) (lf 1712269)) (node (lf 128107132035269) (lf 90169080578056) (lf 128107132035269) (lf 128107132035269)) (lf 69826438291535) (lf 3506559)) (node (node (lf 1279072873654468628) (lf 7600959365160463040542) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12544200349672429617172) (lf 134151425392676) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 8523800691) (lf 15033983072)) (node (node (lf 127554691580040) (lf 9150539918246993887276) (lf 127554691580040) (lf 127554691580040)) (lf 6510321741) (lf 140204511707326) (lf 711652309108768792))) (node (node (node (lf 11342520453) (lf 1144001175226662940) (lf 11342520453) (lf 11342520453)) (node (lf 106115691372703) (lf 1144019866924712000) (lf 106115691372703) (lf 106115691372703)) (lf 136904835899561) (lf 3490133)) (node (node (lf 83572884127876) (lf 1135039055815114780) (lf 83572884127876) (lf 83572884127876)) (node (lf 44535388872717) (lf 93467883945996) (lf 44535388872717) (lf 44535388872717)) (lf 7584211025) (lf 1597468)) (node (node (lf 1843359) (lf 9298113863140357341214) (lf 1843359) (lf 1843359)) (node (lf 729111) (lf 97867943788586) (lf 729111) (lf 729111)) (lf 1693419988264583272) (lf 1080971125167358006)) (node (node (lf 7315234853) (lf 113262583201856) (lf 7315234853) (lf 7315234853)) (lf 193520556802136) (lf 3424537) (lf 8264916047727113371672)))) (node (node (node (node (lf 1597575) (lf 7379562404179991855128) (lf 1597575) (lf 1597575)) (node (lf 12282388627) (lf 138552290541646) (lf 12282388627) (lf 12282388627)) (lf 7047258181) (lf 3162407)) (node (node (lf 42333143932939) (lf 14227767324) (lf 42333143932939) (lf 42333143932939)) (node (lf 97926681079912863791333380) (lf 9371873840927309676616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846282987) (lf 3211625)) (node (node (lf 10671546503) (lf 100066161770526) (lf 10671546503) (lf 10671546503)) (node (lf 1071971074416656526) (lf 97866467393556) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 1126035163149394098) (lf 10940039198)) (node (node (lf 1026913085091496068) (lf 1144006672785178664) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8120901705) (lf 1605700) (lf 8120901705) (lf 8120901705)) (lf 2072827) (lf 1008922871206674499))) (node (node (node (lf 13221568645) (lf 7822347312344609701912) (lf 13221568645) (lf 13221568645)) (node (lf 855784546461073558) (lf 7379562420672666271798) (lf 855784546461073558) (lf 855784546461073558)) (lf 7449944167) (lf 3375425)) (node (node (lf 1216014781350232070) (lf 927847081589604380) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 13893165191) (lf 9298167936022699835476) (lf 13893165191) (lf 13893165191)) (lf 139104396091621) (lf 3219847)) (node (node (lf 2080612379) (lf 8264961087021922041886) (lf 2080612379) (lf 2080612379)) (node (lf 14027448521) (lf 134150351650836) (lf 14027448521) (lf 14027448521)) (lf 139104664576213) (lf 12215148598)) (node (node (lf 2751782921) (lf 139649520484396) (lf 2751782921) (lf 2751782921)) (node (lf 1007691) (lf 8707800059272789360708) (lf 1007691) (lf 1007691)) (lf 16980549853) (lf 900803493189877784))) (node (node (node (lf 11208417415) (lf 756691601501437980) (lf 11208417415) (lf 11208417415)) (node (lf 1126004372394033306) (lf 9298167919530025418806) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 62129453998121) (lf 3391821)) (node (node (lf 10403094675) (lf 954876376337989660) (lf 10403094675) (lf 10403094675)) (node (lf 8560226109437932765320) (lf 1114120) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735759) (lf 13087473688)) (node (node (lf 1288046537603203086) (lf 9298059819944828796958) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 134704738771093) (lf 114360215797796) (lf 134704738771093) (lf 134704738771093)) (lf 7986798647) (lf 16643981347)) (node (node (lf 1342130965958639626) (lf 105565330604086) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 8389369941) (lf 3293443) (lf 8855148807692109463576))) (node (node (node (lf 13490266249) (lf 900812289282998300) (lf 13490266249) (lf 13490266249)) (node (lf 17114325151) (lf 9150512907644345892928) (lf 17114325151) (lf 17114325151)) (lf 132506789159081) (lf 3539287)) (node (node (lf 116558232961156) (lf 1144052852273938460) (lf 116558232961156) (lf 116558232961156)) (node (lf 100344827939109294114947084) (lf 1146892) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13577312605488510992464) (lf 107215269134364)) (node (node (lf 123158188507288) (lf 9371954882630858309662) (lf 123158188507288) (lf 123158188507288)) (node (lf 1540295949652901910) (lf 1392682) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 1693419988130267224) (lf 107215269232704)) (node (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (lf 123709823844560) (lf 3375389) (lf 105563317338136)))) (node (node (node (node (lf 1335443) (lf 9150449835259330035736) (lf 1335443) (lf 1335443)) (node (lf 7852154917) (lf 136353669906516) (lf 7852154917) (lf 7852154917)) (lf 7852564549) (lf 3195179)) (node (node (lf 9887797112474035109892) (lf 16912449564) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 117111478853765) (lf 8855446071655795523656) (lf 117111478853765) (lf 117111478853765)) (lf 9224444023324234301610) (lf 3375473)) (node (node (lf 1253401) (lf 113260301500446) (lf 1253401) (lf 1253401)) (node (lf 44535523156041) (lf 127553281785876) (lf 44535523156041) (lf 44535523156041)) (lf 8389566579) (lf 927831144039825438)) (node (node (lf 10847144912192706764834) (lf 9298275998224501112872) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14564368585) (lf 1704016) (lf 14564368585) (lf 14564368585)) (lf 2056435) (lf 1144030866671910996))) (node (node (node (lf 11074183301) (lf 8855392002071987912728) (lf 11074183301) (lf 11074183301)) (node (lf 1107989974220062870) (lf 9150449851752004452406) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 16040927463) (lf 3522881)) (node (node (lf 13892706439) (lf 1116998268757737500) (lf 13892706439) (lf 13892706439)) (node (lf 40136939708425) (lf 9372081019704308629600) (lf 40136939708425) (lf 40136939708425)) (lf 1080994218402152620) (lf 3441021)) (node (node (lf 2080595979) (lf 864777994974527518) (lf 2080595979) (lf 2080595979)) (node (lf 132506252353737) (lf 93469494558756) (lf 132506252353737) (lf 132506252353737)) (lf 139104664461525) (lf 13087801408)) (node (node (lf 7046766601) (lf 900814488574951468) (lf 7046766601) (lf 7046766601)) (node (lf 1810635) (lf 130855037943876) (lf 1810635) (lf 1810635)) (lf 1720444884832141422) (lf 1080947480969052184))) (node (node (node (lf 40133852209159) (lf 900806791724777500) (lf 40133852209159) (lf 40133852209159)) (node (lf 16913006764) (lf 7600959383852160712768) (lf 16913006764) (lf 16913006764)) (lf 136905372803303) (lf 3408207)) (node (node (lf 1220629) (lf 1080980466318344220) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 114358336749576) (lf 1663051) (lf 1663051)) (lf 1080995317913796814) (lf 107212584878104)) (node (node (lf 10671546511) (lf 1144001175227039774) (lf 10671546511) (lf 10671546511)) (node (lf 134704470204565) (lf 114360350015526) (lf 134704470204565) (lf 134704470204565)) (lf 16712130743) (lf 16912769148)) (node (node (lf 1053936882281627786) (lf 116560447045686) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8389369885) (lf 3227913) (lf 92369177608216))) (node (node (node (lf 1006739467) (lf 1080956277062172700) (lf 1006739467) (lf 1006739467)) (node (lf 21475369022) (lf 9371900858127027437632) (lf 21475369022) (lf 21475369022)) (lf 8855486620552901755048) (lf 3318163)) (node (node (lf 2080579607) (lf 756691603917439006) (lf 2080579607) (lf 2080579607)) (node (lf 61028197523471) (lf 129751768203276) (lf 61028197523471) (lf 61028197523471)) (lf 132507057856721) (lf 116559171977244)) (node (node (lf 417827) (lf 94569274638376) (lf 417827) (lf 417827)) (node (lf 2023623) (lf 134151828045866) (lf 2023623) (lf 2023623)) (lf 136905708437736) (lf 1135014321366990912)) (node (node (lf 11611185293) (lf 123158724870216) (lf 11611185293) (lf 11611185293)) (lf 1990885) (lf 3490077) (lf 116558433779736))))))
set_option maxRecDepth 524288 in
private def p21057 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a826a9c37d070616026a8c3c919ea0ba26a7c55d08be15f26a6c0e11a97040c6754d49853a0d826a3c55b0b9933c629d8cf0936308344d84bf1934a09945f84d45871e34226a1c6c70d5217ac2ba81bf024d35066588d0497e3333c3f44335866a2fc25f5cbeb02b134fe071814e8d7715c411cc2390d7534f664686389a770f7c69cc0e11999348669085709a6f162468d4d2581c6349269ac1191a6705140b24d1b8a4e346a698c38106fe08ea697c537082134b61c98bd90a563192362c6030d8a0564695c3bb0b8108e635e86aa846f08dc1c182388bff17fc34586c09a53149c2d54be997d20562693c5671a19349629283509a4709d46254d2197fe1aaa68fc06d00ce008a68ec52b0ae1346e1c98c6f87a231ba68cc291069918c636386309a2f1aac2b846738d8e19cc1bb4d158ac215942084ca187763282689c3a306c9344619f8d0f874a0fda31fc6410c7d198e35186629a1b16442e64d0b86fe0b62684c0e3024533ce1348cf29a0f149c2b84d058726340e1e983ee9a030e5c67fc4530ae90fae1c8833107d533f619e831899f7157c2c04cf988d233d42084cf781c2053a67ac4b30b2a16ea65bc429032531460a78c51196d33ce2c48be797ce2f5a678c3e506c933be1e98c9c998f18dc31e86c70d16180c3448cc702b133b664e80ff0d1a0564306c6410c1933ae1e98395193a048c674c68519cf1abc2f74ce58aba15642084be797ce328262ecc5d02b1338e35e86bb0b5933862c48c9899bf0ddc2f586c70ce5337631b863d0d8e1a2c301868902b2336e1da83ee9933099464c8ca4999f0f4c6674cbd997a180a2cdc59b0b32104266cc03901de00640564cd78b32145a66ac59d04ee174a669c0c1062933463458688999f0e5465883ee999b048c665c14f18ce17b262ac13701fe31540ac4cc997d6048a636c46918d9331e1b783ee998b156c29985390b223302661c0e318e533062e58cbf89a213542084cbd8d8e1a0265dc3ef0d0232e63638cb78c061b1463c4c7b87be31ea65ac68b0bfe053a63fc38f18fd32ce5ec8cb184fe32be344868b0c7932b61c780ff01ca048c2f585ed0d8e1af4301866902b20ed41a84cab875611cc2c24ca98d02329e36386c4994b155413285c0994703a46434ca18aaa09a42e04c7b84ce31ea64fc4730a0d32761ca83ee9937170464cc6c50d8e325e31b827e992b099c649c3d118b2320435d836d0d7a1a0c1f74c918aaa09946404c8f855e0b6a646c6bd0d75322e35f866b06a13226337868b0d8216aa326c6690d7a1932335c6af0cd5321e1ec8c858712320e1a88c0117b132062c48c590b821aec35e86c898ff0d440918c7d8cd21af42f64c7b8b12316435d86bd0c0a1b2463ccbf502b131de2ce855b04da173263ac6690d7a1812639c3510cd61abc2fd814e98e310fc2e54c6f8b560fbc5fbcbf70d7531b62ad845f0822166c26885ca98d714cc29c84108c171a2c3054c6997f2053a633c6bd0bf131962b88c638d121a2c3584c6184c6317e5ef8c5d84fe180c363863698b704442b3823a98b316242d54c57826e2f7c62ac14f18a7180c628c6c70bed313e1d08580831b00c40c64c4d8736049a226c089181d112e226844b0709312e2ce8c498ace17322c3c183089a161a623c185049e19440ef4c45807202b22f9c68b0be5310e218835f0a8d3106211847c987f109423e4c25840a3092614c443185130f62da842b098530ee1c1813287eb0de41bd83f498730f841b24c378abe0eac23c8582984b00e40568c2504bd30d604380ac9867187430746478cfe191a618c6170c1d30be06c803901dd30b61598022983f0a141a582988423184460f821098570e7c1c24c0580820d7c07b458780b206b22bfc041180905262bf837b0b0d051e0a48147004530a602981ae984f10dc276845a984b16e42d9808697a706045e945f5824e17762ee85f4854f0a241534c2380b20e12610c181007607fc0c844c5891605f42624c1f8d6e189a34ec01301ed176e2ed869c8c2f1ad430b44c581020bcc26281d4983b06040218435032d12c620d8285005a0bcc14d852f09611a6e34d84ae8d2b0fe42ed8694983712f460cc49109260f2208dc11b047d305e28985408c33186430fc6b70c3d305624a81de8bc318742f04c138512010c21a82a28c3b1ad430e4c1186fa08fa2f2c67f0bc919162f186438d4e19120cac181008610d40ca40a58bc2190c05280e90535303e24d81de898b12bc30e86b50d35130626083fd0989303636386029817109c23d4c09885a16ea328c09107910fd61fa85cb078a0c4a242c6a30ca1120e24283fb09052b360dc81b315990b4616882cd0709301e27a84f317410b762d0859f0821050e5f181650286008a158c2b1056606ba16bc2dd06f20b5a602c28906be10c415344978932125c1e44c03875a04ca600c68317ff1af43344bfd8286024a0a6c14d17f719ac35785fa97f317e45fbc6bd0d052fd61ba85c097e70ccc5f8c2af06312fbe15783330629138e2ce85ce89c3138c20184e097db049c5f5c6030d8e17aa5f4c5c117cf182c34586ce97cb12741e44be3822605040b24be1884a11ea5efc13717b52f761cd857097b7098c5eb4bd987120f341f74bd7821205625eac39507d5021e043808b0791103620683fd17a700fc0cc4bd181b2086a5e7c1790319) (ReplayFast.packedGroup 6 0x16cc1e44d9587a60fbc09b8d938d0230340ab4d9180ee0eac23c8d728cdb0a441a782f50cb219b26c7c30b079136361a78bff0d060fb2326c3d5052219341a74d8b8226008a6c4c5890b81361e5f885aa9b0b10c4151454785222ca22a1c54707fe150a68bc38f0a4a0f5c1a88c7f17fe0dd468b421184222f3a6c1c2e1060536061dc830298030fb460083509aff044c06e4d7d892e137a6bdc5910b9d35e61ee80e31a8a0a4435a4d778bae19e2274c4e90601046e0d1811a990b129c27b4c738cea31cc642828f0a320da221ac043086a0662661cc6307e53216229857698e7193c33a8453058e0dc42ba4bd58b22172a566c2e106011b1e63384c48d7b0f4c5ea46b780820a8a35acc7d069d1abe26583008d5b11e416b45e3884e0a822eac5d50bc5014602883848d4f1464351c0df06cd1a661f083f68d270bd4180865d0ca9029614280a48d230f64639468f87b2330a33fc3cd190913161ef8cf683d707ac262418d8842063233ec3df18b119060db8acc833b05ec0ce41a182f606820cfc17b033d074e0be81d283ab05f40ea41d782fa075a14bc285052d0a66142829885370a1414d462f8c8218ba2eac6a70ba9177e35385de8cef1adc33b46118d6e184232cc6a30cb1176635785d88ceb1abc356462b8d5e18aa325c6bd0c95195e35e86568c531af431446358d8e19d2156c635055919ee31a86988c9318d432445e98cfe17a21fcc6b50d1e0fe233cc69307f119de34883f8877b19f41de46758cf20ef2325c67b07790dde33b83768bb319d41bb42ad8c960ab2002c5d9000917562ea800497bb15345ee4d4987ca35223f9c3af0fe530a60c18c28889b061422642b183060ac20ccc1810331065e0c0819685430a2415042a585120a920c9c181032506460c08190835b060c0d641af830606ba0d5c183035506a60c181a8834f060c0d342e9851a0ba2151c28905450ae614582b883bf06140ef421b830e086a5e8c18717a134d61398d349a8f16446a34cf98b0205246a7855919f135d62538baa9ae70abc19b82da9ae30e540938ce917a935b62fa868c9ac70eac6acc4730af9352629f8d4898e315946384d258a7e14dc65f4d098b2209e2319c0e50c65334e13981190475322e2978c8a989314bc624468b826e33ca32dc6c10d16196a645c3df1915333633786c0997704440994c8b8b5603a4645464d8c9a0b1a65bc39b07be3492624c3df18e52fb611c85aa8d77152c2c483df0a4e1aec2d54beb81fe05624eac181196d274e1cc806317d9165606f83648b2716542c984108c9f1abc32749d199d204824e4c4b7139117be2f786af0c7609fa300c6410c0127262598410937b0f8c68849b1863e27224d4ccbb06de0db45f447f38abe1612301c2af066e334a13cc27918910b464bf82d107c6269c30183a7139e26c2362c399199919a60708c54853b0d8414e84be8c07180c4d389b112fd180e4bf89a70cd226a416883e31a22273c1bd8387073a1b142cb860304c217343f989d513a21fb607f80e107b218ce2958c7e8c0726f409b860317d6348c3f989d10a5632b2301c13717b604242a686030c0e1b1c35785eb0cce18cc6ac82310fda06dc62646c585a20f8c36289cf868a0fda362c2d1073a19a44d486c5134d27360718c7e8d8b25fc13389bd0d8a1fa24dec7f1139e1fbe07083d918a919a60b982d085970aac16542d1935204dc33489a705a226f43f780ff13a6180c36385eb0bee34241c3838f139a14ec4e483dd1ac5274e09b8bdf02b226ec1338d2313a534266848123139a037c678c3a119e126f616889a9137a269a5f5c9b90fd6018c07f8beb024d26f66b389bd072a31843f98d699a4626924decd6707a604dc6b48d230fe603fc69c42d19352269c33482d1075e26f409b8c611376348c4e982670bf309fc62e863906ea1af464d85f917e10b4633489a7135235b41c4839105a135be1d7858085a30ebc6b38c61134a157c0888d23138a274429d83e506c20b442c14d6d8cd20ebc4d489a71ad2157c6918d6c8883161422083849adb0f4c09b8d670b02146429d89d118e703a46394d6b8ab616026b4cc611349359e1e9813704ce3596663827e9a8703a40a746698cd226ba362c2670a9603fc1cd8d430d89175e002867f0bad19a633489b29abf0f4c09b8cec981f06146074d1381fe048a344c3e51a2519a64d489a702aa05dc6af8d231a0a1a2434586b10d061af42fc839307a604dc33483a31ac614642b8854b136d357e68286810d8e180c6b246699a0a1a0c35e866907260f4c6af82671a81357e6af89d09acb2f7c4d24d6387ca0d9406f814e9ac309a45eb4d5f81d214ac1a849a9935205bc485466f8d1619ba60ac5eb0cbb1b1c32e4129830a3052090c12906de04824d4c9a91215355e2ad8cc519af15f466b8c6c935326a46ab4bf187760ecc0a749bd81be03a467889cc935326bc4bf89a7137a09cc69a80af02ce032c06083d313621fa44d6839501c2327467586810d061a141b986c70d7a1abc32e85f90bde053c09483b900c60c244d484c7193d26f64d3859702ce357c6a38bf10fe635344de4d5f97e209dc4db4d5d8246339c31d4d5792fe355c4d74d5b871a3566074852b07b20d426abc9b30726341434486850d161abc35885ef02ce1fa40708ceb02520dd40df85749aab038467546a18d46)) (q (ReplayFast.packedGroup 6 0x3ade2658a169d6b11240d44eb384ce09a44eb4eb1809e06aa757c04f034d3ab622181aa80cb011c0324ba58106075230fc48d03a9083e30f820e907b0ebc2c24645969e06f45d2429787560ebc03d412d825a20f204fc02d052e191404f42a380562f3a01bcc13054600dc0e84eab891a084c30fc61f03a90c0e155832506052e0e1948304846b0e0c2e585cd089208d40d74aa58a26086a54acb1d168e08745c14a91952a2a441928aa49d532d2c10e8b86951b0cbc5464a8f86460c9c5474a8d86520cc45464a9586420cac54a4ea7891e12f2064c31301920c6a71dc04d025a38ea752c3a107ca14ec1b04ea3884610ac2be4ea187220c941f64e9187223a4274fc39107e5014e02985d29d3b0ca426586cd0b7e0db41b883ed1b9e0c02366c6cd0d9e198c668830106d60fb274dc4cb0cda15546e34b9b973613c45cc41f783ee00ec05648c58d421a1a43bc8c508aa21da729c87f08a621da564c1bd037206fc5644e3b806601ea65ac1031c7530261c9832f1ca530061c48c0096c710cc0c9462f8a5618ba576cb3916c6080c5764b6596ba2d941108b108a7f0f9429f8c0906c1318e633814a8c5f356c07486710c5e08a25accaeb03e22d625a9cb7903c6079c0f28b531766080c57c462d98c615d2113c227196a18b25c4c01901ed2c5e5c48b1704462d120a9c42f032500e601c80f68297052c1da81529d330e4c1f74e9787ca12dc29f85ba9d2b173c2e885650b353a4e1e783ec9c9700fc1b44e21807e010c1b14cc3880e102c26f45d3835e159422485d28b2b04242a6839304d2392c71083ee845f19d4673859482ff0e4c1988cc319fd05ee0bd817f045d398673086829d230f441f64e8f8736048a2cac39b0b2a2f72746c3b7060116562ca81229d17144c744c42b0a813a161b08e8506c93a1e1b2836101b23a1602080ee878f112c0d7414397c63a0c0b28143078e0adc18a4e838702045c18a82e500450c6618c831707020f1c0b24e8189260ba273fc1df093612542824e7d807200f41b14e7b88a62f1a73cc06f00d2008a101c03b04051af635e8d449c3338645eb4e6580ee39926bfc52f0cfd320e1e68c82828305046bf42398ae208e42d84e7781fe355273ac3211ce70b841824e6981ca39a26c5c4cb0b891abe08b8d8a8cdb0cb417082ab0d5d13a619682e109d219b2664c0e3071e04dc6644e71871a0e5c4124e479c8e089a4e6c3d902062732737c13717d539b633a85749a4334841a64e3581ca38d2735c2e9079139a61eb8c7e999304246648bd6991332241a84b8d978a2e3410f8b569ccf12b42d64e6588ee398e1a182d6907b035408e46b3807e15ce219819886a701dc16b42bd872620f2092c2bd0cce19c45ff86730bba1aac09282c10ae50afe07f8cc917d50af61a982bf024a17ac2ee86730d660af215fc2bf058a19cc354857299530ecc1f74ab599520fb241ec38d073620f2413c389071e0e2c413484190820e5455a4e618cae0bda0bec17d03c60632101c42f0406066272fc1030245397629583d51b89396e148834e9cb3333462c4e578472316272ac54b0a9a2952729c57118c7318c1f64e51873619d4673857506ea048a727c00903bd38d61eb8e349c9b020c0e94e4b876a0ecc5f44e4983b61042723c62f0d65187e30f862697f30f4c1c98bf89bd30f4c6f44e4584c6042466e827e9c5b0f4c7168d049c87387c16944af8bb612ba720c0e1024538fe6738d4481f3157c65540f381f2002c0794e3d86a219c431782269c77038c6754e398a4a15c271bc3ab08e60b4a71ac1030a5e31fa719cbd90d062ffc6ad4e31888606ba717c3d917b238b63418c671bd138ae26786789c5308642a245ab991a16aa713c423029138962c48c8a98d3038c1ec813718d233ba711c08903bd388665086809c3f00dc1534e1d851a0f2215ec2bd0ae5386e26b83129c3332f45ec4e17887e166a70ac38302c9384e2cd85ca9c2330345eb4e0f893a02440ef4d6181fe03940918c7f0bd60ed46068d609c1b00ec0cc4e0b8a9615c2233c46708e21042704c42b091e1042703c4790b09192632486149c0b0d941b085bb01da380e21682a29c0304dc0ac4dff85720e126fec291177937ee2128be11bf310142a04df788620a825fccbf907dd37d666883ee9be714442a04df1896e0a8a6f2c3e50a7637926f7c6750ae137b63418d8798ce32346c34deb876e0bda6f4c137029d379e66883f080d701ac0878dd09bcb0ebc67c4de385562b326f0c3af1bbf11d42c24d8d879a0e2419582911b19377605f80228d3711d40a443f987f21a6a6edccbd07d937662c88dd78ab6172a6eac2190a2d374e23784109ba30ebc0994dcf8cc61a1a6e6c3211599372e24784be99d30a3c28c83608d7b33a435e4dc9820635126e3c6630d9a17126e2cd2106a1370e01e82a29b8317743614dbf8a320d326dec3d701ca14bc1a84dbb8cb217f26dcc47908de0a8a6dbc2771b6536d600980ee9b6716742e64db18a3216026d7c0e518fd36b62c485be9b57048c6d4c3750ae1369e1bf85849b4b31f40904da3876e16fa038c071053e0b52650cc0d194e32846b04699873a1a626d0c39b0d75367e2c48d9d8a9616fa6cdc01901dd1a5e2a585c08b2b14642ca4311892e0c441744677855e0c5222dc45b0cee1a5a042c085015936661d383f69b2f) (q (ReplayFast.packedGroup 6 0x31366fa863c8d533174736863a8aeb00fc0c842c181fe0e5c2a58ef704ce1aa42f58beb0aea313416086069f131a5c13f4f8784c6099c458469787261a5a7c2c10904c6057234bc6370c7a329c66886969f07061c0c182409f0318e46338bf0997b32f45ef45378a6e37527bfc0e511c93df607288969ef719d47864f79885a10ac1b04f7781be37a26f5c5271e1936ee2ff8f6f1b7637aa2ffc3df095a3dbc2ff85ac8d8f1b1c34146b18d6233447b34f75894207c47684c8987ae322271cc38d1c713dce2928f0c8d2f32a434b4989841a26227b8cd2314693dbe1ee809b02a133a6674827e8fd7026c3f5487b91be083443d4f3d894e3cf27a4c2f51e92169a7b6c3f509ae0ce41df83c106260dfc2e54f6b9a461fd27b4c1df04ad378e18f8de299b70e4c133854b01fe3bdc676868119b62fa27b3c3931ec9116622c856e9ecb0f441f74f6384c236ca7b0c26313cd3c0e293827f0c7619d46d48f03076a31726d4c36f1b5133a66748c5c9cdb0dd473643b787b616b41db82f49e9f0d0c2844def8a9236ca674c63b06de3d3a2bbcd2313cd14a617982c68a3b180433240e788a60e5c33a857706e2340204bc3dd026e152c1338def19d209fc64d851d0a52041408386370c7218ec2c78ca718ce19d42e2814f02a215d421b80e7012e35da7afc38d0a5604dc3484d838642360a7aec3931c893d6e148838d07aa0d327acc10f05653d5e51284d714213d562b382750ba13d4e21682a0854f0abc19b82a69bdf099c2a58efd04fe0dbc6f7863a9807044403c8c029ccf0f6c7334f5186721a6222ac4550add127624e82e89e9f19d46d44c39873a30e27a6c5271459390e1d282af06660b52616c28b18590b0616085d899d3152c77e4c8f86660abc1d28e43191d15de33a864f0aee33a416343f589ae0ce41fa83f69e97129c2d34f49851e14647724c8981ca32227a3c42308f53d160848c5c9e87099c1318a589e83289410589ae9e7f289410689869e7b09fc62e86390776338a1a9c26714550ade19b835280b70adc02d4df987f637e279dc401081e150223ec401080e11f2794c3fb1e513ce6200840708f53cde0e48c2903a13026203828b08160a346044dc5871a371279ac111047d3cce01f81969e6300fc6ee4c2b834e06a402b844a85670acc615406980d2068c0e44f2f83a2119c796c1d10392110c5f04f2b9e5610b41e485a109793cae216849309793ca620184bc9e4f0dec1be823a9e4b0ff420485409e473c747444f0783963c1c0e84f21975a13b45d34f0b8a263c2a78fc42b085a0da278ec3ff081212f2366c6cd0b893c6e2938f0e9d270c847494ddd885e066205dc0bb1bb93c6660e82d69e2f10cc0cb4f15855e30aa136c26d09c53196293854b18c93c4e2a18b249e2312d42084c1186f63042787c39307de1a1433a8ce71b550b9615782e49e1b15342b84f0b88661502784c4ad0b513c1e02781ae853b0e7c14e45c199da1702782c20b0fd13c0e13f8c5d0c720eec6468d289e03396c1ba8632991f0e941998c8e9dff099c64b8ef7981a329c77b4efd84ce31741dd8c9a9bd70ecc6f5463387aa18ca77dc5271df3129c2d44ef784ce1a5c1dd8bea9deb3034653815b07761a5a779c39b0ae929f6293852b14f9394e145838490ef21dc22c8e5287d70f3c1f54ef1815202ac0114eef972e2eac1798af681bb042c06e4eed821e016a734c187030608f2153c2db05aa109c1534d1d871a347272ec3d50c951bfe37f87030045129619684a505260bd22b7c56f06da15da690c39707aa0a442958d208cef0cdc33b45618ace158410d4e5b8736039472e4c0787aa396a5cdcc07173539062978e6899ff040c7204c01872233fa548ca8d15212a3e1948a8e90830f3460042ad857a2102038c39f00e10a1e14382ac98f704dc63d42a588620a9211ac589194904b602b8234809b013409641f7811207da738c39b1ce13bae1d38d6a9b7b0e3c6de418d82f206326e9c39d1ba538be1f18d989a930e7c6a44c8b89963a342e149a981d238ba2b2c58904ce26a2188c5650ac2166c65f85ce811b0f2404683108d270b843494c4998920eec6454ee985160ebc2ad83849dcf01cc23f4c898a5e3222772c39d07c20d82771c28d08160a2c203833b1dc501de144828b080e10041d2834105a60b5403b847c9dc713741894c0989ba0c6a59dc75509961d8a569c3cf18112b261a18ed48c832b243208b3b03762b4a770c37502b13b7e23a81ce84a7094c1e44edd83c607bc5b94edb87161a4276cc28b1daf159c764478d8b2e0f223c2c78d06420cac3c2478d8f1a0c943c14ed585120a2c03a83ad05a93b4e19e8ece9da32bd40f38aee9d9f0a341458e1a9c6f0a241458e369d9b0e841b14ecb875e0a2c2af8ec982220e12763c09b02953b1607483d918ad3b0e3bb82910ef13b063c9878b05221e7a75fc54b1a590b9605d82e50629193675384bd0922172a2d7cc67191a2fc42d744e985560f741cc829101c60d3c32686670cba13a26e9c3e106c50a961af82a48d1f11946e945b1871e1a3a2d4c5a9076616c2676c3b3077633b2755c4ef1d5500f601e842d054d1d7e3af8761082130c60de81ed12fd177e00881de838b177c310419d986206720d6c1c503593af603981769d77033409941eb883a07aa0d6c443009e06b275cc48b03a9) (ReplayFast.packedGroup 6 0x157c6ef50438ac6086411d41258a560492820c3a71bbd17562ea809ca07f04dc62e503d8646129c2c48fa309963fc435c4d1181ca344a218c3a71a220cfc2398cab07c205241bf8430a07738842b94e1f87d226aa0c1c1830302072a218c2d3200210c470f43b198460ec22d8c1370b6140e6239903898a704dc6f48c5302b140e61d7883d06fe052416982db0a7614e470f4be597ca095a5aecb39043a2d7281bc51317a12d7e2ae845f0b092d1e5af81b3168d38262848e090a0d2b2e56881b31595186e1f28ea50a7633c40a48c4f0512109c0208f970aba15642e584110b26186a67cc3e5074214ec67c5035802e008408e8e52a0670e842c25031837a2d8270bc55b1fca385c2e6502f872a33fa816c3df0cd1120620284809a7704dc07f8d3aa05704dc15f49c3868a1a621fac3f509ae0f046eb49bf81ca405a4d8c9bf064a26c24dfc9c3064226fa30dcc190b750bee2138dc283af020c17d861b03ad10a60f08428983f0e8c1b0402f805e307a814c1e1086910a62148e0ca04f00d40c850258b2e16ea811c4090a8940862da8f250985407e20484c29a2f038c68b4195832a0d9a117c103045d33761338cdc9c0f0eac2af8e068533108414c86498c92063280bd017180d392e0218e4a9993098c66446af8d5e0e1266bc55b19ad4076071834ea0370f94678853b1d4a16ec0208e02a033099c6af50178cce19746f150158ab636ca5f4c0ff026e099c5f4465b8cb616b2733cf6f0776399a78dc3df01c23c6a809c145079140461ec8f9aa01f156c6db500d87ca0f222b2c1370ac9402e6068e00a01304dc13381510bee30346538e0106ea3622803c0730265126624c82e8a00b0dbc7b25003884e15f2800c3ab05b53cce2198f328877061c0c18236834310ec24681a09fff108c25e45998b3214026d2c0e300c636924e8c9d107dd3ff62958dc49ff7037c61c4d1d830e061412b4051821e01424cfc52f133d29f653e8a890a5e29ea4d7c54b1a3926ae4d789ab02e61fa27fcc267026e162464d837518b926ae4d7888702ea269c0b7890b1356038462b8ff9134926ae1ee89aa9ff303847f08d23136d3fde0818cdf19fd3c661a184731e3219026a1c3d91a853fd61d78e069fe70f4c62b4ff18cba329c56683710b7d3fbe2af823a9f570f7c7d54fed822208ec7f5c3af19f61fcc2128e289fd30fec2218fe78a8a160a6fac0f7026534ae1b68df4998f15541328f8c98db01640d5459998da16646eb4ca98c6e32a46638ca706da34aa7f2c55b0ba13c7e78f836906ca0e7c6e14ba589162e9225fc1e1097d3f8e0408eb88c3702dc2f4862283ab186c31281a18342000c0ea4fe184ce3152687c3411a1d338e25383df0b1219b4671865e9b4b36946034fdf964e08745c54fdd884a15e42a042e385c60c6a6e3c4ed09e22f2a620c3231b8d23367948c40879b0f341e783d31199364e09b8d9307e13f6e0c0818303913f661ee83df155118b61c9862c9fab319c34183f09cc30e4c6ca461985c20c842538e6107e1067e0e98619033d3a5e01a8e158852065a6cbc5b91b2d34be1f28e971a5e16ea6b4cd5b01d219c4300814a822f023470a40538ba6014c08b8164936726bc6b489b29f73197465383049d9b0f5c7ea4dff8aba15642088c6b1f71368e26b8dd8961b151476685408d4b2d240dc8b388d3f2c341108b4e8763112c6ff436b8aaa08c2180c69f0d4a197466883f107e60ec41b583008b97035c0774305860e0c141b88da2883b16742e540a5883a0bcc05241f983f237727ebc55b1bc135a61c9825b136a3d9c2938d1b0d0a162433a89b71e1a35a2625c27118953f560718c5482b7099c0ad4e698222157c734415b994e30340ad4e8387a20fc26eac5631ba9301e1c58c069aa338746a84125873204926d5c39b1b5538161f28e04814b00b405245af87be16ba2b2c3d10ac9044e0898e829fa7040c69d4d79871e35e26b0c38f1ac113a619184e89fa3144c2a24bf787a22fda6d3c3791b4d3f3e13384cb19b93f361338a229f97098c1338a549f8332847e04fc988d2160a65cc2671971056e0ad815d07762fd27e3c0e510813f1623981488b57317413f83bb0b5618e266ecc0d194e170c2e283bb1dc132a613386370c7a33746538cd119522fd27e1c55d0b093f0634083f09f7f1a3c0e84fbd88522f4a7ddc42b0a893e8e2c485ac94eb17ac6738c0d0d0a3eea532cfa314ea29927d1c3311f45182e668860b1f7732741da8bea9f7311a40a44d8186e636027dbc0ff02b93ed61ca8f649f6702c42678d7685cb0cdc1724fb188a613da7d7c3d118b13eb62958f0c97ef2fdc2d64fab895216b27d4c5bf098e141a7d3c2dd0791386e19e8e1a9f4b033c2844ea181fe18ca54ac325152929d61988a749b9f373c7504fa38652297a7d0c2b50709371e2658dc715993e7e22784f69f3b132c45b4f9b81c60d427ccc0e31bd13e5e006801f01dd3e562c88e97062119860718d8c8bb319b415585d90cc13e4e1b28369073e304a188c3110b993e4672886849f1f0f34072852b1e1d29d61928a749f1b326c7c0cf8104fd3d1e1338a2e97c331c47a38be10b750a9602082a498e70cc41cb83e518e53c1678288029def0cc477b4f8b86620fca77bc6811d3d39b6133827e9b0b0d8c6c283649b9b0aac74f86810cba3732354c6a904fd)))) (q (q (ReplayFast.packedGroup 6 0x16f43be87091a0a1a0459d8cdc8167152c5f44017802e05bc38c40178e9e1c640b6801680f70a24007802101de3cec1b3401d81c6320a00bc71900f61d8c00b82ff003a0e7c144828b01660bd469a401d82ce005c17f801d0e810bfe1f29034803b1d1403083251d3e1a04653865d1b3a1a1433a8683191a152c03d840b080e1394377906d0dae1d541e98fa31de612842278502802f01ec03083930e8a005c3cf87931d261a0c5ff8d5b0e29005e030854b001e008400e801705fe34b437f42ff9c661d3216cc79f0f5a1c5468b86e68167102c207840708021d7c39f8ce10e7501ee059859d169e0f2c030839307de1a1433a807b1a461c4c6f586f480f7348c16c82ff0b3a2d3c1e5806107260fbc3428ce70cea1a0432e82890e9a01ec39d8bdd0d4e397a03dc277028a0dec1be839f19aa059426380af00f50bfe2ce8b4f079601841c983ef0d0a339c3418bff0166348c17f8dc9196e1dc217fc59d169e0f2c030839307de1a1433a80b302ce1b947b986d885eb032c06382d4816716745a783cb04ee051403083930e8a36dc2e78383098e059405783ef0d02197473a859d169e0f2c030839307de1a146738d2307ca1bec3c787691b92059c36f407b8e8a1e14739830705561e0a030c0b30e321d6c03083a700f60cfc17f82f50f010cfe030817500c201ec3ad87450eee0ef4191831f0efa0cfc3ba43bd80f601842e083e10ef20f2c37b81370e8a0f8c3bf85890eee0b841de866b1cba1b2432f875b0ba21df419f877502e63b0c1c5901d0db517462658acd06e236b22e0c2ff00f61d6c03083a70e8a0fdc2e0877902e60d141a086db0efa1bdc3ba84e90eed1706030841782e6416217fc17500c10bf61c783d90c0a2ffc82d8f9a80f7105c3ad806105fa3b2c3a2807b09ce0bfc3c986e7064617041a0905909ce41922e0c6e709ce003c2058021080238bc3d684bd0e2a416407884a701c22cb203dcecb0512003c00b8d230dce1eac19f90450f261e2c399807b063e018c1a286991d822b6a20bc4170eb6018417e87451d96003c00b86d70eaa0cfc82283450e861d0403d872d0a8f0c7c0318ade882f1d1413380610eb60bf482a80fb082e099c70086ee88fb0a341f1878c882f132c304860d0cc61b446c585c306e21624645831d064638bc3c842fd85fa1cea17fc75b0816101c2ad84df08390bf63ad82fd0ec60bfc377430187ae324217fc2890816103c203840117be183436882350ebe3a94762874c85fb1d6c03083a705eb156c0b98e9685070f6c81e40b382de0186030874e816338fc31d40618eb60184058900f0ec502c63ad80610e861d1419083cf05c202cc05885550d9a155419083cf09960b641ca810307da1a0433982ab05050b660b386d6858f1b5c3aa8ac90e8102c619080b10e7502ce19080b10e760994059428397ae1d02059c16d0e7d02c6144800f00422ba469a8ecb01960e841d580ef0dae1bbc3a6874101c2151a030c7430eb601843aa82c70e3241a463b855b0e8a330c7aa85d104c21d842538321079e0b8414183f10c321a043418c0d0cae11f417a873f0daa1cec016820b1f0a2f6c05980b1027a1752163c7550816101c26d87630e8a132c1f4874506420a241458301177e2f0c06880cf068e2c041d582f31f3e0b62149c07505b1018638c87450eb6417c3c2906f1b9a419c69f80610ec61d6c82f878505261e0c3b383cf1f810a4e82f87851d3e1a04650873a80c334fc82f84e7050641c41ca80ff0e7e1b4c0d88763099e13341338ced07e6182c53a86810d061a14367815b1972195c32785c101660bfc17e83b5027a153c3a086d50e86049c20b8061058e0a4c7d946d381fe1b4c3c9878b0e660f3c0318d708da703fc1ca8283099e13341338ced07e6182c53a86810d061a14367815b1972195c32785c1016602c417f82fd076a04f42a790730e621cbc3698417024e01846bb8293058d41ce09380630e8141c676586d6a0cf417c3a083910e863a4c3418c6720ce05c436b5067a0e21bba6e6d0671b9a1d0a837c74320be1e148378744a0e303846f4506f898e3734833d05f0e813ba61c88de30cba419a69fc55b0839116e1488740882f116c20b841305e92f5e82f87548597115c165447d826e357c0ac8bd701f63ba436c42d387a634fa03cc3ad05120a2c16982d500f211f2836c40b081e101c200875ea0d7114c5d34b3181c62cc2381c2890d322ee414887029daf0a2c1d18ed6962f374c3598ee48d3f0fa40bb421d843a2c5c10f869ea0d3330c6ec50678d023a4a6edcddb1c012d165a281e316dd419638a879f0f5613a43c54c918a5e32420b0c55b02c22bd219fc33f1c6d418e1f19061874e273a82fc3431c6d4176144879f1d4a1eb282dc5191dd505860b08d46a0b30a24007802101de374a82bcccb1a2541562af8af4a06b165c5a74c89871e3222729c3a10abe394a74bcd231b6e40d25a7c1451c39087658b8b25043a2d3a57ac3a71ca52bbe0e38e9695d3157c08c8e5283d32ba457781e915e934ee1cd8d3aa0a70f941b0505184b609642604f1189723c42827c3e307ed37b667780e11bd9413657481e315dd412e6688e829d533aa45904e31839238c40e8504988ea14220cfc439033d2f862c88be09d1b03cc5934d9d85560c9c2658e8d1b39411e070854b1f1941162af90409bbf) (ReplayFast.packedGroup 6 0x367a0acc00f0ce61d8c12d87610b1200843a78079002e0a34145831501821c6418984c7015e38dc3a08e910d02329c2df83750da61bba03cc017051a0a2c18a80c10e32003c05780210e9e139c3a1832b0e820b1c71b80ff0eb639843774021804205d439f4021801e008400b83391b320f843a686ef07963db43b1817302de1b5c38c80e31fc1008600b800f06721d6c01083e31ea21d0c3a683f707523c0436b4021802e003c7b687630eb6152c145828d06720c4c26384010ec2367c36486cb17fe19d420b874d0a4a0e342b68743089e00846478740804314947ad400f8e8601e400b80210e82003c3a6833b0d31008600b8289051a2fbc0638e42801f1d540078761094e100420584bd051237f2007c2b700f2005c14483e30b22387409a800f0ab638bc0b08ea51a8e2bd419987190e9a098407d874107aa0e2c0ac82910c0a2ffc82d834c801f01e43aa840708021d6c007874d058a413c1d28020858b1d6c007874d00f21d5400b840708020ccc010c74108f6114c14882c4801f01e415b8289001e00841ce8dd301de1bbc12d816b1db21cfc16c8718858b0a245dd42b7893a01e63aa8017051a102c14584070e9e0fac39f807909ba1a943b18313015e030419b87190e82056c77b40798e9e005c16280af01821c6436e8017058a030438c80af0e9e0fac39f82b70eaa1bbc186875b1a0a3984065868506ea01e433a8d010e810c361448ea51d961d34762873a858b1bbc18686d70eaa0fac39f874f056e0b1438c828d002e19dc3a085630d0230345ef873b1d963b5c3ad8f5f0e990c363aa874f056e0b1438c8017051a19dc3a085630d06319c36d86ef07ca04dc169874c858b1d3c00b828d0cee1d043a186ef02ce1b5c17f86610e990ade3b0840108161d543a78017051a0a2c15b87190182180c18d83150e82131c18e86d907223a443a184bd0d0a1a1c67386a109ee05140b382770dc6059436b82c501f6049a15bc7430802102c3aa874f0ec20fac39f86df0e820cc474886870d421a046068017051a0a2c25384bd0dc20c3418d84c7056e13dc3ad84570ab61cb43718291058a1d3457083a100e63a5a371c4a705122ef2186c017015e0c347c28f550e751b8600b8289051a0a2c18a8313176e131c06384f7058a2b7236fc017051a1b7a1f5c74f002e0a340b6871907d61b7e19b86771daa02bc36ec6d7072a03fc6ca86ee87d7101c2058017051a0a2c1f584dd0d4a032c18943eb8e82005c146828b04b60fac18980cb06350fae26387550e9e1d0c1f586870d420cc43b084a71f6231dc3ad46db8e9e1d543a1832f079e1bbc12d873f07e21a046068597169e1c645ef8d230e750ade3aa820d0e5a005c14484f71f62113c15b87408db3005c146828b1c361d5425387428dab099c65446d387a6364a032c02500c900761c4801c85330f7c7d1403180620a62368c38f20390a6e210829a8d9f079c5d246cd871e4042017c41f005d1a9e2878fdc8b3f0f4c7ec45378b3e14da352cc09002d127677180168123024424e46739d9e005a30cced3002d182e7df8f2e8bab0e8c70245d18736341a2e7c38d1f59158e1c88f8a8a6f158c29b45c1807e03ba14dc031053516f62ae84431079136e1fd84050aba1194819854488fb0f4c6ed419d8b3e37520cacb630329000e0018001033a2f3a1dec3bd15a206fc5b043bd836e06e456a4307860e06cc3524307a0622ce2160c495187901de1fe902280c301cc6e840178802101c207840b00ee1d7c00b86ef0582018439f8565060e348c3b143078e7e0b66630873a80c301dc205840f080e10043af806105821cfa030c061002e01dc377830718c20ef423e8d231ff20b6223ec6d91a2e1daa1dec061002e1bbc63083df05820c1c19f81370512374c77280df0a32053c63d85fb0cea339c6d586d91a461b9a19fc15502ed0c1e030801700ee1bbc16081730ef61e9c630876d09b61ea41338f02858305c4030801700ee1bbc16086d685eb16242ff42c19a7641b2078c3d31bd901de03b825b0e7d01de3a28061002e01dc07882f508fa04d44de834502e61a64183833f04ce16f416083bd0dbd16f63c387ef0db90ef6144831f05822ee414886e0867f28343c586e70f3e03fc6bc430781e201dc1a2904f06f611f41238d0c85eb26f437d86f9063e0d1438140f180c2005c078874f05120bd438a8e331c5a1e7c06f80e107ca0d8c1d186e685eb099c7c440f19a461d3c00b830700c101de03082f5077a348c3a7833f0dea1dbc2b5800f004201dc0b98f390ece416436c80f108a62cc43b5433f80c2005c17a833f0e9e11f409a856b0a9a2f6c30386750b7a1c2468080770df116f600b8c61067d136e76b8f5f0f310ef61de82f50f4211f409a833f00c21eac00b84db0f120b040b986e289b71e84030856b00ed0ef6205840709b60cfc17a801700c215ac3a283bd09961ea403b80610ad60a2479c878b08a62eec0b990591d810ef61de87a90ad601dc2b58f391cf61e2a1dec2670e9e2ed4123847c867f0bd412d801700c21d1420584070efa1dec19f878109b6132c3be856b00ee1dd479c8e7a867f1bdc2b58d230eca1534084817300ee416436d87750ef239c41558cdf1b910bd617a825b002e01843b18d230e7e0c1e7ae873a85eb096c00b806107261d1417a832907e61a047e7873e85eb)) (q (ReplayFast.packedGroup 6 0x399a3bec1490ab215123bdc3991fa51db611e876d002606aa3bcc0751dcd09c613890148edb0ebc5af8de10ed91dde4b88775926a33844b747719bce18f23b7cc6113c51dae691876a8edb06ac75880071be91dae511856514411d9e63089de8ecb412c360476381c22c623afc0ff026e34e23a6c3291f711b6e3418d028cab348c5114649924233bc3418c67026e1314510458799de1a04606892117be27c2269c265072a09fc2698c988a5b132c5c144d38766313220bc59d022f051413b8db7022e138a200c0750db50afe09b80e107320afa0adc0ff04ce1624736851f0a5a18dc31c863b193631746068cdd191a339c1b68553027a04fc7db8fa3024e344c2438047004e35da048c09102b50e5e1cb85d887db0f841ce8dfb07da196a170c4cb0b120f6c25382e11fe2195435c8f4885970e6403182ca879b3adc51a42c59c420b1478b8f9286330e747918f790cb50a6e324829a85b306ac11f41d7807638520a1c41708021ed2089c3cd07dd0126024816d05b2030469a81670eca1d8c146816f028639e408941439306050c4c081d71346266c3af888283af040c67088851aaa26720a1c7e50fc233843f3411384be030419e80d303fe097c060828d067a034c055814301de016e12186f680930cf4060828d02da1d8c16c825f1a6a06c42c3805b0dc6033426984e702260c645a3874d04861d9c0d98b05169a01240eb8b3e8ecf2d7458841138362080460e8aef006a06c40a182431e2e1bfc3b381b916c9016e06080d301563bc4089805a8b0f3ad42c38cfc8ed31d54183431983620304146833d02860c640558eb50e9b081c27c830689a705b416c825f01820cf40fd81f50492034c37186f685b3030419e825d05b2077c70784d3062d0b6612e876301820a3416c80cd0022008c01d825d0022030469a8e3104ba1da4269874d0df230f462286e08ed30304146833d0ed10b6612e80c11a6a1d8c146833d01a639e4757902705b11da618c8cfd04860dfc15a85170a090b6603c897f0eaa0b623b3cb9315e607ac5d0476581820cf426b827706311d8e0c0818702ce3e5c37b4761872a27423afc265199d1d6e00c80388e5b1cb45c5448187fe1202396cb51043e2eba25bc4b71d4a33940208d631c050046003801101590a36146872c8eab2d443a181ad0e9f06cc5b3474d92fe1d165a8874383762b5a145c28b051a0c4c00b47418fd62032272c40509c91cfe67f89348e77131c4a88ee912c11cce282843f0a111cc64d889cb138e0cac4e041d7891a075a396c28b0e5a005a397c32111b11c563668c751cdd006600c800b015916ce0798f970e29145e2da85b30a2d1cb619e83148e33003400f80f68a2f145c4e447158b2634ba389c3af16be31ac6ff8d6e8e13004c00380f6829b03a41ec814d1ab51c0e1d183e5086a40ec829436987ca0da237fcb1316ea08845b746fba0760d8237ccedd167e079c5a541ef83de3aa237bcfdf16a11bd61d7851919f51bbe0048b888dcf022462246e3825e00cc07746e1975e1b7e593822316a11b762198e0c8c972ddc0f181e703ca2d445d5820315ed172e5ac848983de07b457f419f881e172c73540038006067a1fcc9090fce34ec4d1431b83762d22175c2671b12153c2a9858907be04dc63d831b20121814646864b0532122420d81f105d60fe218dc13706350c462ce83108db70eb46b946d981ce1afa36bc32f19091b4e5f885ac8d97331433946c98abe35ba35bc3df19963a3a358c3d70b12152c2928bed1c710a4e1bf837b052519de0438c448ce70eac2ad8d588cc30f7c6c3465b9dca1adc61c460381d2350c5fd8c068be7280c133891a8b9327cc2c8c92314362784762889884a7094c44a456d891e3ffa27bc3ab05a91376217820117a50bde1e98fd502950af61dc83bb0cb60bda156c2ad057a0e241c78846893b0e74742447b8bee0dbc805445b800e36d21d2cf330749115e0d2823e882f03a4070881a881f00246cd424188960902205c3a107da14f42be44078726149c3588f0c8803039445c43f381ca14ac59243ed884e10941b043eb8a4e34a436086bf0be619d46d543cf80e63ac21d4c013035d0e9660e843316190ce601f8e1486670ec411f431b84ce3b846c4430d89d60a62176c27f193634ac31e42d983960c1c4bf42c79eea3b440f28b7283d307a40f681f103ca2d02162cc131e660d82150c2a1199a19f215bc3fb07fa1372150c38b1a3109561bf85c90625094e1298afb17720bc45de425384a62f041778afe84a70bb41798afc846b2ddc5cb8bab03d62bda0b0c55f0ab609ea0adc25504a505665fb83f280f341340f681e5167d00861508df72005003e00b800f067a00843a7800f02b201e43ad8e370e820cac3a1407982b201e439f800f0ce61d8c146801705160c54010874f09ce1d0c19582c70182336c38c4159801e19cc3b180210e9e01e439f801705160a3418a80af0e860f3c0ac875b07260fb4340815b01821c620acc00f081e1004205840702b21d7c3a182891d4a38dc3a6845b1771056600786730ec600843a780790e7e005c145828d0626131c18a80af0b1205643ad8e370e823a443408ca702b608d438c873b02323b2c72986d719121d320acc3d102c101e600786730ec6005c145828d0626131c010874f00f2096c3b083d102b21d6c0b0c393156a) (q (ReplayFast.packedGroup 6 0x9f449185c9026e099c23d8f3f0a3230dc4ff8603140d1e7651589a912550b4e0b382d28f1f09f41328eb3122d0b4e13e82d302ed14b6228897685a7044c3c782d310022f643418c670d0219743c187f51a6a350c05783b90a5a03043fe42d382261e3c1a480f30b4a038c3c1879d0f3e34d40608bd90d06319c07183d917e20b4c1dc8e9d041609744d6479f97b21a0c63380e307b2350c5f88d55199e0ee407d82611d3a34cc06089dc8f3b278469a80c109c228442658b228f1f20243c78a2b13d234d405780c117b21a0c63386810cba28646a183291b023552037c06f1c611e3e071810319d628aa2c5c78f0b151e6e41a860310551e663ee895f12b213a44b447938fba257c38f89588f2325dc7628a588b17212c3ee858b10291e3e3c78a5918d224ea3c7ccc912ee32d449d430d8b1217dc300830c8f1708344c546f5870a112c63645e984ca0eb409b8cc91c3221222e1c6f519250c3665386c3061a170a05ac5e901691c6613287f48b4b16940b98719022628d43c582670fde201a3c6c1371a851e2e2d2816f12521c662d281730b4a1c643c543519cb20d4238cc7190b1205bc64487c68f17044c4048789871e31223c3c1a503951e0e0748cc6875b09941d687da8e3f040c6bc47198a5e31ea369cc6113d119e630086c31df118b6071838f20ad1696089827d0cf203a41a486d30c5a193c33f85190d9203cc0bb8d350182032c27085a5145918b651483d9069214bc2c48c4919120db464082610c5a200233cc0e90da6331c33c80e9198e295c18089e08da728ac3278a348ca728a440086f518f518b62af8fec8b4b2cbc2778b34875b038c1c783ac82d71624425862d0b4a2732089c1131a4605ac76289e482d7044c329816b0e32044c369871d9352249a23bc4771e9d0cd626b833482d705ac49347198226289a369c1670ca703a41a48e8c88d30d242d1852f1e250bf61ec8d4518fa1b420cbcbe30435044e17e81730226065c17e435587b203a41aa4197a02a09842ad83491ade146423d859d1bae156c41e84fd1956135c26a84d1202a3f5c6db8197030e060439287190e3a2a5438f4197907a13e4234801704fa1c4c12f801707ce02441238fa705d200240548197040d0fd638b841085fb044c36982fd202a0984775851908f50bf617e859d1bae131c1fa8431201e1f343e886530f9d0bf680a826105fa038c1c7855b0862410477585190d9a19c42ee8e5f0ab636dc691874b91f624bc6d2893085fb0bf4737474784fa0cfa348c5190d211b4e80786a184fa05da329c0e9202d044e08981730ca511ee09b847a8a733a8c29c447b9a8611ec348453987c614e42dd4409880a1022343c20d11f1166e2cd8dd68cf3193c4f3458b826e162a329c1130ca6156c1d785810a32328a32ac64f1251194e089827d02ce0d2469185c88c9f03a46bf46479d9a295a204c40909bd044e80781128c5b038c1c783d90b0f397c2f68c67191a1b4a046c3e70119044e08985870ff517be63088108b17098c70c458788a224722bbcc4912e914a682d85b088a304dc071838f07b2053c2fd8ce71a21044e08984510f8e348c28dcc610fe911460718d471a4609842288917020633ac6bc892312360d047174451826e2fac6af8cc905fa27821d6c5ef1cbd044e08989290f8e038c1c783d9075a2fc46918925122e129c72f8dc10b590eb62fd8ce71cbe348c48b411382260eb440388011ed62f7c3028c8d1dd6200c28c8ef8875b33242bb8ecd02b3098480a411386920e24089868318ce056419789251f32200a0acc3490712044c3418c67075a1f1c492815912510eb61a4838902261a0c646865718ce3e6440183ad100d056607184a717e205621d6c4a71df237a41a583b6855b287c3ff83ad055a146c228452384ba387a28dc5231a46277a156ca1f0ffe0ab450d8a051a0a1a0432e851b13be34d40578d5506e6360c0608a0e8a371a1467383eb873633fa156c3e90be905fe1ef80e107d5045e0f28b148167287450f80b302e60eb40598117143634143408c0d13be2f7c0bf4117822e02cc0bfc1671241045e1d680b31436281408b820d1309045e09b8d050d06319c34386a10d0a193c33a839307a61d1c3a58e2d012e054406f8a2318063d544fe84c702fd02ce3ff8a1f0a360eb415680b30a46045c5118265208d045e2cb83e3022d148e63089208a371ffc50f82ad02de277c1d68d2308a3288c77f8920855b1ffc15681031aaa286a156c7ff1436281415689df1a6a02bc0608451098e3d543c1445199de1a0432e8e75141d0ab6324817682ff0cbc2298c011f620dc429440b3943e1ffc50e8a21075a02cc0bf89df18c205bc490417f8c9202cc1d6817f14360f9c4ef84170b0d05fe1ef839b1caa191c5028cef065e2b4c0bf862d094e1a0c291851b08a205646338657191a16242c58bf1076e1e6c3ce82ac8c8f29446708ab8855b19e4323802e816728840598a1d140a0fa415681130d06323425382990ca902ce50f8a210c9219544f887ff0b1202cc49085f582de286a1d6c64913e10b2e16580630bea194a153c3ad00ea0a9a3c2c32f06562a62324c1710c9111ae25c846b0a110bd609b82f48f07288c3c18a0e8c9305d43244783899628723c0c55b1d461932324c89704b6192217bc09b05ed19260b687ff0c92286a3bfcc8d18ce) (ReplayFast.packedGroup 6 0xb5a036d00f000a288c515859f141a0eb469a80c1019601b21d6c3a102ce111c6a683ac87570cbc1d583f0888f205452d89e319de0cbc1d5c68318ce195c64683aa875b0eb4428443d941e3ba44fe43ad865e0fc43418c670cae323440383ab9df2146425385ad076e2fc414786a28753001450d438f8b2e406a1c4c0e110110dde6a5880886d70e8429d8d6a85fb0e443fc4113870a02c602c81c880db28bc50c8329173d001600281730225001600280e900da0f640588fe1100902c6089816f00da001408b80b10fb10b4e1b7815682270014089871d02ce044c0368bd90d06319c3408ca70cba00146a183bb194a279469a80af100a0304150ca151aaa0dcc6c18a08822f099c4934113800a289a036c005022628ca002c11702e601b41698005022e0a8413381371a86319c31c827e85430d2417e81b10542157c65586c90a320c2410a8ca307b2254c074838b1c790c261d78b5f0222157c3b642a185fa0c2415081b104fa08241aac25d05a10d3e03a834320010c262d1852f0cfa1b04668866f17b20d542bb828f0716254c23980751cc50bf617e855f0d92378428c8ca312050bf617e878311f50bf66f08383075e2d7c23a834900e607440e78133007e0ea407b42a18f0624e214ac0df00c101b608b800505a6044c0b9806c83bb0914124823a80db0a842af86c91956146414a813705fa0e2434886c880cf04cc03380c7019a01b468f814703ba0b9c04942fd9db62a8214ac29512ed0a863c882951d8a27a214ac29501d2257c6c68959068640e214ac3af06920a542af8111054241147f586f504790a8649582a113522afa150c92b0c9e14bc15042e580e632ea150c35308f50a564958173052a193c3c842959d8a296a0bdc55d0ab23c420b5c97519c224da0a0c6f5047d045e169800504fa045c8318176822f001408b827d0d3d045e08982d3000a050408b816b0abe1a841d384310b0214640bd813704ce31ec38a88290c0620ca0bdc3d902f61f6c3e782a10f9905ee366866b0d7e19f44ab89071b4a25720b5c11305a600140a0811702d610c40bd82670fde0a546308812852b1a2c3fa417b82f633841d6417b8e961f2208bc11702f60a546348808852b193c4be4117822e157c1d384310b02146414a81370b621e6a14ac7dd1212257c6d2895882f70f644bb884b026e18b208bc17b05ca04dc08b8431052a098c7a242e592ee24ec2188792852b20544c88a4d1b4a29220a0c14117b21a0c633878d000a19520c1c5652032204a0bdc3e90b15050600282d3022605040bd9045050e0a5428c8c37104e15dc2288e25109105ee1a480f305a611d4002811307b209f413d878f02d60e9c34d904116be060c28c85490ab232043b1817a852b0a543ea8c7b10910a5636686670cd6303435f8e6f0cfa25d2143c267124505ee23a86e5068a38220b5c16b02f624dc323881082f733842f4416b84ca099c49b414188ea0d240a083a7208a1a6c8208b5f068a15648248545085e3c1a0a0c52d02d5045e7a18977157e3b34425404b84ca278200ec00f004500160b3816f05a6007408983d906920504002880107122f643418bff01e6012c69a80cb018603a41a78b2f15ce0bbc3fd404b81d22f643418c670d02329c12e8bf1029632943a0400585a600741a480e301e60014643851904ba012c2af8d351ac6032c06080b901862cbc73f8ae7022e1cc2025cbd90d0a339c6e4868318ce038c64385191f8a012c6c68ec71371012e5ec868519ce37244ed40058692007407980e3000a34d40618ae704ba281c04d89aa800b007408982d30282038c50380050096146436686710c02052c04d825d1375012e1c780e307b209744dd809b029617ec673866b02420d3c603805d051e291423983ab1a16358a002c38f01c60f644e681031b921554132871f05fa17ac2f685dd06ee0a1420f82950c62329c633822d06d605ec0a78bf10a1a012c21e813b0272171c0028d77099a0a1a0a0c2e510960e24074834901e60f6441a8d8d10563f1428c88411c7a0c8410a814110750b96074834901e628ac172855f023209cc69a8f830182031c06180cb002e0c5c5068d8d06110c5e23983ab1ac60b6c2838533088e3822184ca9706420974572809b13890b96515838f01d20d2407983d9141a36341848a491f8a14647e38e3d06420854527814182820b9402443098206372417e86bd0bda0bbc631416b86122152016c2df062d0076089816b0a62175c40380e307b228a45ec801d0d021a0c6538c6717fe1b44142841f13ce34d40608d550a42350c5f8814b06ea040407e813b005a1d7450b85c90b7d175e2eb864f1001175e29885a58b123222298ca350f120c26327884a82d7044c3c1816b10aa353455f416b8c9e212c0b58c8885a70b4c0b985310612200c22889248a6316941698113061205cc71783e31a1e0cec2708531069203cc0748b350996247c22887fc8a631e6409b84510f350c260b782d28163038c7c6827f06ea02c2169c2d302260f645178a2507122f6434086830cba319c5ff80e90f0619fc1a789a9029e052c4f185310a4224941dc813b027200b469a8167015e28943a88753100603046aa8a1306e6040418485c98bae133471542d385a6044c3ce85c90f3e03a4106867f135223e428c8c371236363448e479f8f0626a448b45c98692))))) (q (q (q (ReplayFast.packedGroup 6 0x359c17641018daa39b200ac16b002a04041e98111026e0e846b2855f028104061e9855f050e04447298e69026e01cc080847503a201840e7853501be03ac07686b3034a068c208814f00463bc40a381db0bee319c1738c0d0d06024c1f780af05a5005600a8a2a859301d416482ed0aca11ea176cff914510b2603681390562005436980748177318452c407580da04e4158807502d6248c16480150abe04441d080bb0282170c494414184c2050205dc1111ca6157c1438e6900e6040423a806103a2073c28c853506be03ac0768199034a068c2088f111cca3bc40a3802305ba0b9c0ed8093093e02ec26382ed1926255c4ae8ee912cd0bb62f9891d1dd2247a164c01512550a1e1d0853d1f9101d603681390562005403a806d1256047449483d30b120bb20b5c01502d60a1c0808519059204dc1a98c7b04ce21241d5c0ff18b90d4e1a983ce850f00540b581010a320a1c1d689291f5e1b0466883aa875b0f4c3ee8ded12f90a1e3ea818392ee038414384b682d705ac1d6841b18c2060a20dce7707eb318440a43cf909640b455f43ad9e860f3c81685ee82d701d41d6816b19c2245a1d6c7dd1a9a24ea1d5ccef0f8d05ae49c84d30fb5047648b8265125501d60b58976802b348c00a811d00ea0f4c09b901504c2359203acd3f1fae3ad44f08d3f17be18243318074869f11cc1a740759fae131c2738f57130e281c6f189ff00ea3c6208ed01504c234fc26a84d10c32248c1e9827f0c7a33441f78391123619cc29a853d07e9005669f84d509ae18642ad83a11ad614d429e8cbf002a007c08e838519560ae2158c13900da0eb420d82b1087a0eac5168565145d0eae25183ab146a099c4c48e0708fa28021d5c3a10aca0eac50644a388f61594369447d87220cc42b1847d0d0603ec6338f7700c110f60368139075a106c69182b10ede0e8421e847b98c2279a21ec3ab18c2276a158c2b1124a11ec1d0843d08820eac494443d8d9214640398cbb1c0e037c4948661087911ee23d897b12f233844f1447b92520e841d582da8883083447f43ab87a60eaa16dc95f19c224c2158c9251a461a1c22080730ab60f4c1d084791eb211ec130848505620b6c18e848799620fc2242c073039d11ee2ce85d3039d110680a8261123609fc6578562887b1a0c2b1891a883701b41d6841b1246047c21e84410ca62afa220c41b075a01b4491843d0d92146463d8a2a887b0f3c6308ff914b1106e03689231a4631844f043cf98c2295a1d6c06d0d410b261648e77100d0b262b28e77101109d61308668827301b4002813904ea0b243b58920866737a46298c6706de1b6a164c2c90666318452943338aca0ccc1d4cc6114a90cce502855b1a7e131c26b8cab08790b2650283d30eee34fc80a84d704c211ec4b042a99cee211214fc29f1cee3184407429f926a35343e94275956e25ac09d8ff91a462ae209cc00500da0ea450283d302721a841d7811104ea25bc55d832f07e21a0c6338de9041a037c803899884eb04e43508111075e28141e9855f053e15941548abd04ea316c11f821704323fa416480df025e03dc6f4804118ce1a0c1f8831d06421e1455882d7855e13da164c3cf02650aa61e9855f065e0fc43418c8d1b623be214fca0507a625b419784a707e21a0c6338c8d0b5a08345f88295120104e614f81390edd0a7e09c896c827725ac6308a50827328145108a1b13be24841978cbd1d050266070880e80bf0e6434c831d01c20f847e98e5f1fee04ec09c85ed0be215242ab855118ce1214205814b0cb6026428c85af0956128c1798d7700be0b2214cc0e107be161a090c5190201046e26b8dd681fb0a7c1b3406d82de01b400283ad01fa059c08d8cf101be05142668273198e1fd208dc16702420f4c14c811b0fea0e842af8119070a0aa469a80c7018202bc37a87df0ffa0b5c78c87fb0ff2373c6c142d7841a200a08dc7f50abe04641398d3502360304220429999c2201a090c167100104062af8c4e81fb001403682d7028a047c1d680fd099a098466740fd99de1a0432e83ad074203f42af811904e634d41c280af01820aa40808a171b06282a080c55f074233bc3418c8d1f5e14640a0855f074230dc19940fd89a6279c2698cef0d0a339c3418c8d18ce1a04653858905323ebc20d8d5501c2131428f80fb06ea040407e8bf50296048409d85bf04c200942438d330e721cd46bb80c1099e277216bc00500da0eb416b804a899b0e842cb83e50a763a1c12b8be504ba311a16bcd350196030405c80bd0abe04641398f83018e0e8426682d70dea281c50889871e32151c4ff44cd9e7e11061d0855f070a381c22082b88097038402584b79f02111e64d827f06ea0db46ae43ad888e12dc50285f513be34d405780c1075912de1c7844688f711ec13f444782ce1ffa1d6ccef0d0219745078d5506e6360a1c7c0e1198d01b60b7806c86ef3de460d406d800a403c1bb806c853b33c429d83e5028a165c1c785bb04ba306425b829c86ef28ac511816719e2037c29d83e507423a1c2238377075a205223dc3210ee1111e2af8cd280db403c002806d1446059c1d084470abe04641398d351f0602e406080cb018e0b5c0a04447945620241d6ccef072a1a146738cff13d1037607580dc85af04642af838504e611d4669823f03a2085c1d88c2d0086) (ReplayFast.packedGroup 6 0xa2406a8005027101b61ef813704ce31ec2c485191872037c6284005802a001450f801504ca045c0368015051228c449387570eb20f7c09b8c7b0a3230e406f814f0bee01d40b5411782820a2408b8015100a249c5198a091a4e0f7413a4117828200541448117100a249c504813717d60f743028c670346053a144c16f00d9068e0708804828305cc03640998ad23e82036c06d05120f4c00a80990282045c0d14289802a026449342879cfa3884103414182820054132cd23146502660b38098844f05142ce82771a3a0bfc7ca41418132059c0a04139802a31844f24099802a20141328015013204e408b8cce82730264132801512e604dc09c4099844e0262132c015100a099469a80af018201b467786810cba00541504265844e0054519838f13c9089e691806d002a20146a689e482b3167413c4141802a279400a8c61124d035600a892681330054519406d802a289a02fc55b050e14d404c40418f9e0b843e84015800a01b400a804102e6017a04cc55b0b3a330202fc3a71386418c04c80d50abe377c21885810a322484133805e81ab02644e190630eea3fe451040999386288c04c89c300ce056433487fe8133270c490405f98f6210c4cc8a9b01fe274c7374041802a05cc03680150082017c04c80d50282146429d82271a4628ba113c13704ce31ec1d5884e82d7329c17540d580da0054020805f013204dc06a816b0a76089c13383ab100d089e29d8f70834b0f7482b416b808200540a0805e81ab01b400a804100be026406a851918f6348c1c48c7b07be04dc0a786010d863be450640d587be010400a806d00be026409b83e1074e30e477580df029e17dc03a8c0d093a3a1c06a8fef04c22fac4044099924a02640a0853b125105062af813b87c2343c205865a81770b745f2841081330f8434c8d0f0676348c495891b123e338c48e405f802a05cc00a804100be186c3b780bb08f604dc63080990a3231ec1fa8a4d0cf2131204ccc391dca037c147809881770f8480a8d0f04c2317c05d8813057e291a05dc27d07c2343c80a82610d32033c2ad840b0c9a0cec04883df0176037c6e98c13040e097a05dcc550a35026609b83df029e17f430080750cb21b0c526820d094e26441db8323065a069203ac2670619017e020861b002a01041f0806d00ea25e44f187d70e4e1ca434c8d0f12aa0cec4ad89650556017a03ac041002a01b434c80750276026203ac0bb00ea24e204cc7dd013225f209dc3e11a1e156c80a840b04c2196c28c89290f8e09fc31c80e10cc101d619d834100e902ee670838f0fb5026649d834112b20b6c1cc84a7053101d6497893319c624c2020c01500da001403a80411c5e05cc1f180671a1e0cec5028921026e02ec41f8099153102ee69180bb04ce19a44128837055619b4620866506ea183470040bb826e211454e809981fe03843624041802a05cc002806d002a01d405d806701323f2c020409982b201066308099008102ee5028e2f06760f8c687893512da1f4c4a8896102060e6405d89710aaa176205dc95107323764263873f182a378a03ac005002a01d403681731242348c7e68a21026e0eac7fc884480eb01b400287671241019e1ee8a048083315c62a880e802b01b400a807500ce0e841f2853b19e23a9467a8d4f0512010405d855f0d920a1c6b18df10b6502ee67880df017604ec1b582951fe61dcc080413b99e2037c1b581010e56331c38d41019d4a0a2467c40bb99e2037c1b580bb1e86050467880df14b2315c1ee8aaa81773a94144872519f1019e00a807500da001450d83d30276040405d86a102d639a409d81370b464174033416b8d9239a41d78ed9198904ee50d8a050176157c39187210d421b243898cab096625446fb8bab06562e5c5cf82f3019e2bda033c6c90a321c4c2af8de102220ebc1848215042e28141ee822701be019a05dc59107a60a7c05d813b1f9605ac0d1c6d504fd05ae2c8829f01760ea409dc3af1a8e368c00b87490486355a05dca0507a624d405d89710aaa3264132827f077618dc31c863d194e319c66885c51ede0fc4263890f063a12ec28240bb8e421c8c6ec8da30d961cea03ac01500da001403a80bb19e2037c1b5813b02d6068c7a38332834733c406f853b0742157c2c183d31bd20ccc63382670d0608341f88563065e265c23c8a0282d7249467880df04fa09740b582d1034611020b5c3a10a76157c2c18cf11d4a01046dc413b84ba3d0209cc267075502ee50e8a1b1242348c05d8a05026e0f4c19783f10d06319c7b7811104fa37a406f806106a902ee09c82a880eb01b400a800500ea02ec09d8cf101be05ac14ac267066505ae1e9836b19e2037c0b589e31bd2319c341820d07e2158c4c88329034b29246c88a4e82d70f4c67880df18ad04ee09d816b122d068e19782f682d733c406f8cc682770dac49540bb86d633c406f80bb0275050609b85f881770dac05d8f4319e2037c09b814107660f745f38a4a8283315c4f0413b926e331c4bb407580ea04ec1e98a0502823f2c14f876f065e0fc43408683181a329c6338bdf1c02295407d8bf5041a2fc414a898e828324d44b88265028101d66a382610b22050450283d300ea1dba0a0ca0507a625b41978486827340643ff4075865e0fc43408c0d17be277a00ac06d02720ac403a82c9002a)) (q (ReplayFast.packedGroup 6 0x348c02981cf13010056020801500fe0a243418c6701ce03840d2404b87ca354200ac14505121a0c3148c670d0a00141e980e700fe047c00a8d551f1e0a5406a80e101f60ab413087611ca2052c0b2805d089e012c04b8597201a383c12b8215044a06240e88c30812f0824162404b80fe03840a280e7012e165c8068e0f04ae085411281891e6e30c2020c041006e04140258922820b005403f811f020a0012025c13901ce00dc1138f40808301fc01b818300fe047c0028015020a00dc0738f41009634d401b807f0272165c13981450172039c8068e0f04ae08541f280c1000a0e6c51580e1008214646a841f385121a0c63383d319ee01fa073c25d01cd0416156852b03e5039e0738139020a0a64002807f05823dc214cc0e702720a6408282c59a4634d405780c105121a1433a8681194e1974002807f073628d42a58e0b1de63d3450b84f509da0c1214cc29901ce159c09c807f1ec6333a160ccdb12510a660738139020a082603f8e7712520a2434286750d06319c3408ca7000a01fc69a80cb146a152c77980e1089e2fc47d44105827201fc78d800481cf0974073404b80fe00dc0258a2a81cf04e408280e6827301fc01b80d51451039e4f380d500fd025e03f811f012e041407389e6820b0a243428ce700fe0fac0024097806e01fc06a80e1157e331c52b407f820a01fc09c80df052a099c14c8097058a348c1048a23051f0e8c1724209851e025c691807f020a0a54133898b041209744db428f820a01fc09c80df0532025c1628015051e02cc1d182e5020a0a3c04b8d2300fe0a54133878b145d0a3e04b8d23020a01fc09c80df000a0a2414c8295012e1a1433a8683191a0b4c1628267146a288c29383a30b5215bc17284a1089e262c7a784590be5041604b8d23020a001403f82890d062ffc6ad86850cea319c1c982d3058a24ac4908e0b07460f9428c836504ba037c0d2c2c11215041604b8d2300fe00141c982d3020a1aec494410585a624aa04bc07f012e359c03f8289012e04e406f8681181a2f7c08281a513c601fc1448681181a2f7c3428675000a0f4c1c982c50532277c1d183e50d1231cc1b1851913b20a3c2b8856f06e2113c27684f509e2276c200869313b90696082809700fe04e406f82890d0230345ef82c5052a0a64369826113be35ec30c87371a4a1a22083c42d06cd041603f8289012e1a1433a800507260a5436982611ec2167468385490b99025e03f82890d1a18fc169827f0f1e025c03f82890d1a18fc00282d304fe1a0c5ff8d5b020a0b4c492820b04ba242a082c92b04c218640d28920812f0014169807f1252101c48b407f858a0b44173809704ce04dc002854b006e326c13f8efd1f1a33a41d9858f0b1a18dc31c836f020a041c06f851919ba3bd463386a9086e054420a802900fe1a2414c87950f2e35da04bc2671ff2001401b87a30f4a40fc1b7809715510b4616882e718c20b82173c03705a6248a00bc01701820a3435242d19a460b42170c03713c10b4e0b382c485a300dc51542c584fa00dc1628176859316247d542c5800a0b441628037002a051416482731a6a02bc060880107260a2434086830d0a1ff432e8bff0cea1aec6ad8e0b100e0ab428c859707ca0f2416f8e0f0606095c3fc839f1d0d0b2600282d10e320b2434b82d285a30b1417082d104fa097a170c2e1041600dc17088011012200c14486850cea1a0c3fa8005002a0b9c11385cf05590b9e403877f0ff50b8616287e885b7132c3a642c5800a0b241c98005058a1aec12e880685a71c6413f42c584ba202469182c485a3342440442c9806e2002162c037000a1fd44008407100d019e1ec80668583052c04d891c857f37dc7a985ba83e70f6400280e318fe0dd46e2403782e60afc0028037002a0ab41c683d901d214ac71e82150c5e06240798d69164a09742da8e1f03e63aa215fc005006e005415680e90a560ac60798f12834b0694495403782e600da0d2c7171f2900de01b83e11a1d01067238e0a806f00dc08b8040806f05bc15f80e1000a270c01b82b1034900de020839d07c20fdc06889c3002a2f840b782bf000a0e6c69189e319fe00dc2f582c5185630343208bdf12090696002839b12f6283409b81a4822f097408b42bf9386010412e8f0485633bfc49242a9873a0f841b0865b1826109c0e641958aea0652150c1fb0dcd0a7e0fe82c085333d7c00242959a820012145c64911710a266828004802b15ac00a42659bb2134426a8da3002e31aa120cfdb0c15068e7ed8fbe82ff0a2c2cc416b885640820a0c0e51ff904e6716800481cf03543fa40bb817615a41204041938605cc09c869907c205bc687833b000a15ac1f083ed0632010427080e712f22b0c77f884e81cf0f346e38bc680db10d458b40418d320c7406a80410fae3fe44284041800a01040368a0d107620ac77d80e70d7d010602087dc827305bc0a0816b02de31843e3800518c20f7c1f0839d045e17ec35f891d124a3be4253813882d7201c1f0839d000a08bc3038bdf1251050669189e71a4605bc3fa83df000a278c1cd8917026e03fc35b8c5d01be276c1308c39094e14646f78238827316b428c8ffb17e1039e1f0839d064e039a08bc20b1c3d035600280758a4e05fc07083bb0cc21adc3558da8806f16741ce853f006e074412e8b16800b) (q (ReplayFast.packedGroup 6 0x56c141833b0d32009c180415b9386056c180c3010f85056e1dc88af10da238c6b0834d0a323f14464412782de049c0ad4283804e0a0c3e1415b8f62009e1d58026824f038c1d3825f0abe05bc44a89cf13860f2c1cb815b0f6e1f0c09387bc82b70e342d286fd0e02056c4324397868a038c2af83a708e611ac7a7857d0a0e151464784b509c90e36471886d04ce32b41a685191ab223221c4c0df19e23dfa1b2c0df19e2050a141c7bb05061efa093c3db024d0c063de83010f650d361cc834c804f23bc013886c86a30d240028142863f0c7c1488349202e2ca426385e31ea61402155c005102e1fb41fa40e3884e038a08bc00513d9038e071811683e70aac349411791ea07cc08b434d87aa039414886b51a2107ce1f181731a1e0d3434c8345067605bc0f9886b058205d445f42c184ce0b021a6c8c70f82234447080f301ca0a445958df71ea6409208bc8d102ea045a093c291071614bc72c834c822f23cc1ed88f50e1a1c2c45f81730f82056c0b7886a81c705d40b780e307c605cc68781270d32270c19d83511186045c47843519386152c1a888b510ba22cc3da88bd116e03fc1cb4351822e0e320dfc8b50516217475087b4824f049c50688e51e021f12093c54b024e22d41458e5b0f69049e2a58127037e099c64d8efd077603fc674852b0f7906fe42f8d2110c9049e4308eff0f71038e0b7838901c61a641ce83e1063a0cec1a2834102e6049c50688f111961b6477d412787d20d441b281bf08020fea071c54301c6049c293817307ad038e0b980e2824f05cc0938414871305cc1c440e38f6a230c071828a87130e2446043d9906a34ec4af43d781e61f147bf8b3687530f640028451125a14ac0818dae824f0ea41b882ad07ee239437e8701024d0ea668b83d70a4a0ea407f8dae875321741d4886e888b0ab4470444191e60014544443d950e0014477443192960014436442d946e2734530442787d20102144c2891179106e13d825687130e243e14415800a1ac43de4027800a009c47b440182aa0eaa1fdc00510c20a0c43143f79286001443243f5927a001442f43f381e60fca0a5c14b13f50ac653e82b087db0fcc3e143eb91e61f0407284688473129c1ed800510b6149c2a68239073605cc3d743df800a218445283cf84c63c0a1dcc589000a326442d86f30de2049a1d5c00510b21ba43768126837f001438387050f7e049c434413f8996229a093c267024d04f625381be824f056c1da83aa804f099c07f80050e221c3c77e8c5d04fe0db42a78553076a0ee41dd813d027e18dc31c863b088e30347e78cdd0cae339c7db88db098e132409380af008e009c5f98d771192129446943cd800a22521c6c0050f7e00144788eff10d10d462a580410f6a0e3445a40e393f20d440718892876f099c07283ab0776111a1d6c00510b10ea600286b110c90e3629385d107b6395a1a8c38d0a4a0f5c1a8438f800a22821c4c00511ee3bfc4364379800a22721bac26710b10dc6156828a845f0e741f0822e86cb00143d84361918e018c3e04355800a21c2195c3fb0806130a191c32306560c8452f435386f20dfc7514313950a001447642b595222a7c553831f156508ee546823a84ab0c4c12a82b51c250cb616180308647298c18f8a72861b10ac713406b8e1201aa184c3fb07fa177c0d5430583c2077a06ac0d511350bde01a8f1685e727cc176c00511310b9e00382e683af13f40eb8aef01a50bae0628508825b10fc2228584814f0724718812d1845028e26d8148805f190c01740018146000405341a18c3a068205bc047016d075624584af03a90b3e1678c1285cf0fec0d542e18872117433d81d4813f0bbc04f42d3885a370a168cd2311210b162f0809c82b7056c62c8d3d1cd90b0613f8cdd0c6d0a662aa8efc852b3cfc4f942899f3a230a11dca8f15260cb4551422790c2217c1488864844b21a4435845310bd07ce47684cb11b106fe1ed8fa2812f00141ee83df14d90106020809701c2047c0f08b27081e06fc5a8840d03be192a0dfc1e103da336457b4115836e2cf2036c3e30b2e0e740368d0f0d3214fc067865b0b6a172a04bc097022a05c4400418387fe407a077c0ef0ded025e04b811582ea06fa073c0d9007101fe0f0825e808326ac12c804103e601fc112809701ce047c08a80f3044e038400281051c5e418c19d8182844f00143c489f0822b039c002813b13f2047c07383e1074e04dc81684c504c2180436181150cf9039e12e80e6822b146424e8e87022a3fba112c04103e6001403f8227147a03841124227844e08ec0708137000a089452083e31c5e418c687833b13c628dc51d8a3907ba19b428e814e84773acc8164227800a03841128a3f07363acc81541f3935609640f94225826e089465085f717e107ce0f98096844b09a45f34209800a27ba0f9c1bf04b2387a0dfc173006d0696123824b047504ee2af853b0275060e2708b35029727d426589ee8083010412c89aa80df001c0c7806e8083025c0b78040827300144f84105800a27e2073c00513ee36844fc40d5800a27d204bc00513e501fe00289fa8083001448c40378fee0016002803700fe047c3a340158ad2115a002c07f023e010400a8005006e1a82002c59d05121a14673800507a601fc14a80e1205e07cc13087611ca204d402e844f037e) (ReplayFast.packedGroup 6 0xcbc36b88c51d0502ee19780ba82870e54637413d8d8e33ba09cc26b04b6377c34d90491e4e10ac71441218c9226a412d86490c9e24a400bc167002d03f60b4801681771d9409e405d823209bc1d0855f1bbe014e07e823e80970e4c68285191ef61a1200bc16d002e16741e98005009602ec0b780e119de352c3b08685147e01740a282771ca2014c22783bd039e263205dd00f002d012e0ac8016804f009c1978138804f20bc194882c802f065c08c816d02960fa4002816f19de1a0432e81451a6a09cc00b80af0172032c06080c701c204842cb8d1d004e012c53c8d5506e6360c537404b8b2e33bc34286750d0219741ca804b02860ab480682df06060f9429b85971a3a03841e9800513ee27ac7878d49073e146474380ba8287001475f89f68097165c0028a771c1626bc28c804b14e1009e0028cf90abe03cc0a18027165e2b1c595832305862972090c121000a27e478d89f6824300144fc878901e204844f8414b8296065e0b78cef0d0a339c1ca816d000a33fc4eb414b82da03540b6816f19de1a0432e80051a6a02bc060814b04120ca473982db14dd05ce19b82d682df00140b687f68297139c0a5409f8586027a051c4650145056e11d82b4829b19241fb41439c6e0c5a001c1b5000505061da82bc827f16845f2413b85fe0a7209cc3211071045e1338116824f21bc002894c824b25140028866822f18dc36a8c0d194e0ed41d98c7882070e543d840fd87421bd2072c4a901360cbc6dd4097801e1a3a048c01b05d901b61cf80fc806f2bdc010c1f11755006e0ba80910036008404b83e300da38bc0b781731a1e0cec1b580e500ce40541308005006e19a44a383f7128213a41fa40e5800a206449f8529140901b60b9809700360084048806d07c6343c2ce80b301e60d440b781030556039414882bf1635039600280e5127d025e00d80210122097c691816f022e4054123824502e64054130859d1bae0e9c3c08097032e049409c8137000a0d44294814f101638442fb411782e605bc6918005022e02cc34c83e106820c6409381370276110451f881f0ef6299a09dc097027604fc6ba800510420e6c3af413f800a206469d8a6c827700145438d3b1039049e00289490f9601d42184125800a1f2c218892d1c6a0fda08bc00506920d4415840e5800a114440c409182ea05cc00d8005004202441ee80e502de270c08b844510360fdc13a9014822f006c0b780e50042001408183a7139e0f8c6918d6b0a321fdc00285b1086238d44964103800a2524228881e81cb006c002856b01ca270c1b840e580363d7c010801b000a03944d380910ad6045c1a480f306a23db44a087cb068a040c4de831f07e9040e2b58102822f0d2407983510b3a001413c82b107c626f425d85bb0a3237dc58d8291085a205a072c17501c9040e08f83490a860fca072c1e104be0f8c830801b000a27dc00d802103c2097c1f18417022e026c0728137000a040c0a681268207348c08f89c307520ab2072cd2307c6105c4de8005129224f449680e50a9a047c070810313860494156412782e6270c40d40e582e61f2a048c117003705d407280911c5e0cec18e80210b3a375c26383e31a1e05cc1b5801b0f721edc3de87bb0522378c1c583d5024d006e07283e302e6343c048816f004216746eb84c71c5e0cec00d836b02764054130855b074e14e412e8dcb0b7614646568896827721843d783f510c626fc1fb4127824e197c2508bff1b7e16ea048c021003603941f18d0f17c205cc04888bf117a22cc036845301e6050c58f409181ca0f8c687801b00422f840b78d2302e60244291813b021204fc036820b0f7e0c4c31988de80db09740368522827f082c467413b93c6228c83588ac812308945d3401b80423db407283e3139e0dec686859d17aa024426a86190a460974123824307921264004801b0116145c2dd857303d10396010859d04be04ec09f8141074e40546eb878104c2091c12280e50212227c0ad81730f6a065c720828a82b72254084815a832f1a641f083410676125c143819f1b09056e1ed8f3d1135050609d8d2302de05040ad889f113a0f3c45e81731df606fc3da822f0d7d056e45a88d307be23420a0c86110ba21b4435823910d104ee691816f068a05cc34c813b074e40546cc8d6b04c20f2c28c814102b604243d88daf112d056e43683f71c6a1eba0a0c85b0f6632b4454413b81e604ec1f588e08277150c69180f302762254448854d0282098c78183ed11c5050643683f70f5e0f6c0a0413f85a2008209dc56b02860ac2093c29107aa07ca091c1d1035503960b78175075a2172010c1750041038e69a81968043109c01040278bc63d4c284402181c60e9c01383e302e605bc7178d0f139e0c7419d80d10042230c46a87c510de232c47888dd01fe0e641c4834d0596048c47288850bd614ec09d865b055218c44588f870816066c2a482308043038c0138e2f06760e9c0b983e3139e343c01088b511660a2445b8de30cbe2ffc1b28c070c360a2a010c0e3004e38bc19d83a702de05cc1f189cf1a1e00843c78c970f1e03940938ca119ba04fc4f140e590c232844524021874e0f8c4e7855f0276008407987b101ca0edc46f88d709960b02072c3f7044e0394595412790d20fd44318e9b10b5009e450889302e6038c0b78895024e)))) (q (q (ReplayFast.packedGroup 6 0x97c10082470e5a3a247dd857b06ba0dda011c06d0036108c12f820100460f9c7dd872d0496306a011c00f084612f4249806d001a3ca416e801b1eaa097c10081fd040a07840b4872d042e1b8c3a2809f02ee1b2407688cd00d2008c049807d01962ddc5cf8eab1759027e39682170dc6092c1a4825f03c206d469a83c906b6032c04f8b97173e0cb456b409f96862d6c5758b5516ae2b3c040841f013d05a60078423097a124c0068f2905ba006c08b90130036045c791857900da108c0bb812b034a306a0aec3af0b05055e0d881a9060d05465bf8b1506962dea0a0c00f16be3c4209ecb21170e08845d4406da0a22eac12c813d01c201b40fb864a827b414409cc25901c203be37c8b51049203ba08bc35d07cd03be0f782a10911007e25d80e0801b003400286ea801b1cf40c0801f001a061c0b880ee820f2dfc07fc1e316b503f631b863d181a3344802815c81f30ebc61d883c81e3098c2d540e5822e39b2070c9ab110e005c4858887000a269c01389a5110e04dc00289a701c2096c4da8c7719e626da070c8871c3e00144d989a6815b0614724409b83f6388a04cc355130502262b4807b847e090c11e4071802e0bca031c40301320ba202ecbf91edd009e12d8026805b377c23a83a103a2034409c4027804e227c013816d02e2201c67780e10d06319c6f48928804f312c0b880270c9204845ec868317fe3234120852f1f5d009e0138c4b005a018c12c817101360172031c25901fa0172016c16d005a312c01383d104b2018c038807b086a05c473280e51eca1a0c6468089095a2252044cfa30b52149c47a407b84d6018c21d802d004e168c12c817101f2168c0b580f1049212540948f270986103c0834071805a018c1358c4b004e0f442d1825902e202b403880ff00f60e1c6088f6503861a0c0448fa51ee903fe21a83d109423cc40b5808906ce1a0c1c383ee815b05c41358063087600b462580270b46096405680f98b9611dc06180cf1f4a0a34282873308da113416e8cd905f603e41be90430a821b8207cc36706c615041e1821904ad02b61e884a101121a0c6778d0510a61f6417a883080e310d41278251049201c47938367081e10340ef4089991a1dfc7d1808880c709ac625802704b2018c05680f9032a054c6108f2704920b1a07cc74516a203340f68af680c7312c01383d104b205c4031819503220e1c01d8f650d0632343bf80891f4601b60f88af680c705c41358c4b004e168c12c80630b4605ac03680f180f23364370406d8492125411b8309098500b60b68259005a221c62585a3004e05c4078806d070e3d943418c8d005a096444e852704ed03c60168171004e03c41cf8c4b09060f4405680f9174e21dc112836101fd03e60cd87c481e300b401385a304b206542608c4b015a172c0668744815b221469b8880805b05c40138259005a026e04d868318ce02b407087e8815b37a45f88d1b1225026e6778d050fe100b601685a302e2009c03683871eca1a0c646877f189602241648faf0a4e2ab2044c3d9155d01b6135825900da01ee21a809b07820f0c0388367081e170420680d91ed101c67928f0b0ae6393c12b406d98960964135843b098201ec2e580cd019e030c0e881c90886336400c80f108e20b740388367033a3a1403682cd08ce0efc0568089062a138424f40719e4a05bc69882d500e20d6461a40f1839207442218f2d04e5026e21a86fa805b009c0b8809b189600b204dcc4b04d60f4412c809b06f60df41c38c1103ba3d943418c67191a03c40c882e7032503c603c8095019a05443a283bb026e3eac482409b84b2065401385a302e21304031c5cb019a33643a281bb1a6e1b7c07887e280bb223469b888e805b096401689131a6e2452001cb5b17922db45bf84190005009e013805d0136157c0138c4f0a320e846ef8c4b01f205c407283d118de16243e2886f110a232c03180fe81cb0e541c887b68137157c0138c4f0a32312c0b8809b02d203c43ee409b81f216247d786c119a233bc17e8c6e804f05b4138825904f205c404d802d004e0a0a016c137027a1fa2013c27104f2026c09b817107a212a4072813d004e3e8c41a4027826e0f4435c86c1181a33446818e8306de0db418e8157004e02bc0168834813705c4138827904b20a1c138825901360502143c7d7122233bc341877f12b5050648a80bb1219026e2548271050e257c072809b065e0502143c2c90d82334467780bb0f9d0a0e09b813d026e09c442885890bfe20ba016cca70b1236b431a84c7005909e60b8889b04b2221c25488a107a23e8c3608cd1193a1ec20a1c589028509de1e882771e123ebc46a42779116223c44485891e9507ae0f58b9684eb14ac4cf427398160d9a137c879065e21fa133cc2b060d040e1e888a10b12169c3608cd102063d92120cdbd0f89024e35280231de2051c049423b874630747108f17183d08e63d98017102108c62de81a8845f0e846ef409383b2024a113c40508ca15747f3420b88ca3f0a104c21b03e715642c041cf8efa16120dfc709026506ee1fc89a0836b005c02041ab865e235208acacb037604520d3cd151b65067e0d481a7080a004c10d419b87a21f041c98c651d31065e476832f11a105be78585130481014e2af805282d304dc09e880882b3186418840ff872a03fc6b68c9c8297) (ReplayFast.packedGroup 6 0x1140568001036203d4027803306362b52019c01f001a00cc75884051bf20a5c07040f58c8a087c5c24001808a02b400080f5043e2f2207ac045015a2e3a000c045015a09ac0cb81a3039615fc2738b9315e62dc40c680810002183c5cc861d09f6187c5d14057803e00340b6815a809f007c0068057009e074407a844b0dea143c0b440f58026001c1ab8543075e03d2056c443015a06c47588742815b073c396819709fe09ac27381cb0afe00ae0158b9e808b09ac0cb84e7039e072c022874f0e5a15fc015cb9715ee0006015842105de06341088613000a17940004045808a065c27f8b69032e13e427f826b0346073c0d98b8d17862df42bf80ad1772183c0be404596d6073c12c81b3008909ae0e786f684d301641e342638b6a0872116cb43162a088c5bf4207822a02620f0c09110b106ae42b809110e9065e0d4800282b7143c744411d8ab6006c1f3859d202a091c6c7841c8213030412b410196ae2f141118b2e81fb26a450240558036015404880fd144a2554192896481fb006c08080fd064e254a080c3310652253a07ec01b12c6024453940e5823a024600d82ed01ca024400282d080d701ac0d7409181fa0244072c0e5071d03f60488109000a006c14c88ea81e311d424240af81d60072048c101000a006c04880af11ce0f3c0d488e8815f04040d48f5d0122098c002827d08820f4413f8e450c7a03f41c88cd1015e231c1f8819711a20cd439740918122098c084827f0c7a334431b863118ba0ed41f880f1001a39141c3826302120db4116821503c2001444d832f079903c6131810904fe18dc3188e4506da08b410a83870c7a334462e83b507e232cc08081a9000a003447180f10a32056c44d832f14090406131800504fa0244103810100fe0dac65988968203024407282070212098c002827d001a01fc62e827f19660ed431e88e519a204041f881ab0095081e0488f5d06f1078602f815a827f04fc10341839142134c448417591ee22bc26987c282432bc457382211605035675e80d28097226c06a8175002e009c4f1804b02e235343eb404b81aa05d401389e31cee012c0c18e770d1605c4427404b81aa05d401389e31cee07840908cf1009616540b8884c809703540ba812119e2009c4f18e7710a22b04025868883c303540ba802713c6037c6a5801703c205c43eb41e181aa05d401389e31cee0ccc134818382e221420a0c1e1030503860a080e080df01bc070400f801e038212cc25901c1099e0f0832a84bf07845e9425d83c21c0a0b6c16d01c104a60f08128810b0784042425583c21d6a00cc1e1003100460f0801084a3078433b424183c23ef2112c1e10db9081e0f08c4682d305a4070420583c227520b5c1e102d508060f08c3c83ff07845b141fd83c238320fdc1e10ae507d60f08ddc83df07847984131826203820f6c1e1181d054e0f0815283bf078435941db83c233620ecc1e11889074e0f0840c839f0804070418f831e03820ccc1e10331072e10280e0837707fc07041a984ba03820d3c1fb01c1068e0fe80e0834307d4070419d83b603820cdc1e1098106560f084c28327081c070419189720382054c0a901c102ae05580e0830f0764070417582ea2892056c6170341003e00780ac830b003c0d34181801e09520bdc00f1d2905be007859a80bf003c02f416d801e05ea0b4c00f1e2105960078e1682b7003c66b4157801e068a0a3c00f1f4d04c60078ef08207003c0a340f9801e379207bc00f0b2503ce0078d1e81a3003c63540c9801e3452060c00f05b9027e013804110f901f65e886e080b724fc002886080ab29945318a73064e2a02001c07d00aa0e8400140559e46027a001c00f013e10ac03e806d04be080400685350006123c208843f08920c1c022c1cb0131000e001806d04be080402d8fe500da027c215800304be08040fe820509423ca425e849301e6006c37b824b0a3203240bb81b501a21a9c02a80c7008901565f18d3515490116006801b008a1d1407b838102ca030402a80cb05721ab45cf826f10f903de00783850d5e057c5fe40d18b0a0e0c2af816502ae031c79b88990206220a064c6f7003603dc2c280f91b4e0a4c06880c902b62e7a07bc7790266042c0888aa481e701b4001825f04021bdc125809f00fa0d64795409f800601b412f82010dc101f6001806d04be080437086f7004710ac7e8400380fa03cc098807d004601b412f820103fa027c001830d039d000e12f81e10a861cb406c851501ee2f44019822b046607443a2800314fa09d4002887a828b2f44396409f80da097c100802300fa03cc2c285430e5a027c2028bd10222112c044409f80da097c100807d004616142a1872d04863c7410085850a861cb406c80f700660744079870917a2044416c407d813e008c036825f040207f410281e12066157c2ac8bd10e5a15fc5d38b51037a01f2089c1b104cd027e011806d04be080478e8f230e5a2f44691809f056e3a9a04fcf21175e10f42938312804715b4011407d96a22ddc57b8b970102074c619817c80473c7401140518036215c43a88851106325443e4023801e008c5e8842300da097c10081fd001a3ca416e807d04ae05143968e891f7615e42bd809f01da01440a38f5908fd027e0368093803605da028c00f01da051c0878051022501f60118bd100da)) (q (ReplayFast.packedGroup 6 0x6845778121027a1bfc040848b1d72188431186250c3a190c2f285db00522b1459280250962028458d82f1059e2c72014c1a10dfe06ec0908081000204f405281bb024200a4000813d03421bfc2458081013a2e5405082f1059e2e7204ec029010208845c08c1d03620274002820e81b704f40f881208183001400d89450f963e446824017800a006c00b80c1129103461248c2f0165032600d894512922174719814c811f023c32840c193522a0a035c597048a092403540b5875e082a053c4e30b9a123c064409f9722088459940478d9e011c05a8622804f226c10688928023027c008825900f20a0404f80a704b609640a080d11d12066c133800d085e06640f79029018205640138e4b0c9207940a8402780160f0c12b821b004e036a068c25b013e004412c819b00f2054c003869a814f004457b409f892a027c12c825b0329027e215842f005b09243964011840600040b881db0022092414f821c802300040b881db04061b84036800104b605040b881db014e3c942158491091e03441698b0d0786004414082568023000412d814100da00640538f251f760e8428c80110406085410d802d0abe03342c28ead013e080c04a80010942062c56581b715d9027e247826d0002006c0838b451d162a9423a809e81b7006c020889881ab04a400481f880f7046c1e284d7067a386c0bf835300f503461a18c9e818f37646b5812d09b2034205dc0c71a6901d603a8892816707a40c940a784020002051c1e703a902260dc82e080f706040bd4075800a0dd4450403580da01fa00bc8bf002e2a0a003c225006e01ec0fd8035000e01d40ff407b8b6a066a03ac5b502d605041338edf1f7608bc0d7406f819a01e2031c06304a101ae127813e80cb16ec031c3e504a90186031825900c20194035804b0c9e02cc0378a8b017629aa037cd371ece149c03a8a4310461a0c34286610cea037c22a828f1329018612c806500d601844fb864f0002096469b8f670a4e01d453f88230d061a14330867501be0a3c4ca856f08b2113c7a78a6880d722fc69b88c280cb348c03040638456018612c89f7080e275a028c051000a264c47e898d0d16265202ac55f00260ebc02a40579e660bdc099405582221bd403d4053819a064a011c001001a04c40c9401f8036001404881250f5e049c0a1886c802b013c0ae401384b2006c0bb83af00260b9400a847908ea119423781110abe0004006801f004606a40d2807b0182348c1d8811707920c3c0258033806613bc2798bca80672f042758bc28047096400d81770026157c00a8111019e00040ee807b0386064a00fc01b1d9205da00ac259003605dc3f9801384b206a400d817700de004c039801f004600540d0824902ae1bdc71885350d39008e00f81a904b2006c0bb80a3002601cc1d7800d202a16742ad8dd7048e161426f80970a6a029c0dd811d011a035200fc1a904b2006c0bb80a3002600341fe819d002a05bc2ad84d91fea01541a38b9e802b096400d817700e6047c0d88001009609ec0728bb316f22b642798bb1019e032c57c8b0b1c9a0714032401384b2006c0bb8073075e11d47eb80f103a20684219801500260e04085812b021e0d3c552800d08ea07440c7810304b209ec0d78257044e0f046c24015875e003407c8b5f00d5004e12c801b02ee01cc23a81d11ba206ec0d084e70002004c6028234802701cc23a81d11ba210cc07883af002603ac11381ae8003006c12c8197003e00040448e8b00c6014c00a8aa501b6008c0308176804700040448015032e007c7458023074200cc0e78259008b044c04c401580a600340cb8045003e00040448e8b0a2605a401183a100ae006c12c801480a7065c00f80010112144c00680451d1605a40118033039e09641d0851301c6014c55280db0896031c32081cd0131014e3c3811900a5018e0cb801f00020224289800d008a3a2c126816900460e8402b824b04b240dc1ae80f501c604641e480b900c503d600d801582ee044411f80150de902260068197008a02240198001039e03d4370816d043204440ad416d97a2101478340e581ca05764fd891913f2275c345889281eb096400d8177008a065c0c8800d01ea05640da40f58112011400081970322007c250800d04b2056405680f5043204640adc01502d103d60b380e102ea0f440698fb50d0632347d188a081c3006c47488eb19c222aa069c01b047233843e24089808a00cc00081970322007c0e7800d04b2056404480ad01a6067c0da8167003622641838175110a338443940d384b202240e78d35018e1d1404c40ad836a224a044c00d032e064402281590066000400f81cf04b20264183819f0466013c4fd801b05e627e469b89f702ba05da027c00503c1011612180008067073c0cb8001001a00cc0b48259039613fc28986e101b208643aa8099008a06b461480d2808b1b8c0e44033832e00040c8801f039e0964202844308c6117c23085410dc22f440448e3b040d00ae064841c800300040e78b508003073c3968197008a00cc135857f0002106427381a30396013c0158bbe809f2dec57d8081054630cc30f40458066065c000841902f2007c0d18285031a185433d8045086e309c2b58e890a161a542468b76808b00cc0cb826b0afe139c0e58bad005713ec0154033837a00061358197039e) (q (ReplayFast.packedGroup 6 0x7e04a801e804307d401b401f800e2ddc0f2800103262eac5778ba709e2007c60e81ea803f2eac20984f1091606c40e08b670872022405182bb18263bba00ec6ff03ca0482003c0070352001c0d082490dee001c12c801d048a0054013802108b637e412481a1003e00a405d8123046d00a6003824504b200540d0801f003a150c1ab835f069200040d3811316a23bbc14d8b96804f008400382590125008612482450042009c006800704b2007400a8543030e029412780dd03421b8c3a280690131009e003824903421bda010c245000e096400a801d0a860e8c0038259003a091400a8df90342007c7838044800f001c00e80210b6e01aa010c07f000f00440138021000e04e2013c027000e172c013825b1e4a026a013c02d003a096412d8249006a003c06d82410a0609640b8840f03d9008600e802d0042096412481490482036a010c2590852052200ec02d034200740e9804d00fd007601681a101aa0084016824903ee048200ad0150027009c002801500260034001813b00fe000401880cb02c6057c06180b9017a00a47f78249042e02cc00e804304a500c6009800d002a04ec01380031a6a00a60028058804f02b40094015802a000c74640158006004c0da87b1036a3df2009c0030125003e10184291f49000e00a8003001e059c02a817100fd000e1d78003001e00540888057002614ec2da82490166039c75d40158026003c0018aa50492002c78b80150b6a06a400c80b2802b004c121901502ce05c400a402385d602ca009c00f075e0034009855b107a10940b2859d083a091c63880230b6e031c1328d7c8047004c2ad883d001a003c2128165048e10742ce81710006006c03f8001004601ec02f84d107ce02341e481d7010e0ba2011c01302e2003c2ad883d084a10742638003001a05942ce8c71048e36dc130844f075e006c23f87790046307402b817301f60e046be82d507960c7414a83f10d0230340148027035500a60028e010862016c0a589468047004c2ad883d001e10942ce8c71000611fc0b8807f000200340b28245083a02cc055802300ee0a9c26f40238026156c41e800d001e10940b28245048e03747ac80228027004c0b8800f0a32000c1188029009600e401f803107820f0c20d404b835205c40d081670ed2014201fc0290352000c009823102e2003c28c8039031200c41d2823b04f614440278257112604d4033803f01d2017201fc14f0bf618ac1144039800205c404c8053022900a60b8800f000607fc03f85b70b6a01ac37c401382e2003c00183af0abe1fcc0b38111047a0154221807f1d623ab429d81be801f003c12c8003029208146b785590d9201f412c8149040a1cb2007c013001e1cb2009c6c9075e004c00786e0802707cc5e8400f801e1b2400183af029238540058208801f003c03f800302920ce4014400f80061b241d78d6f0292354c2ac800f06720512007c13315de0874124806f0351000e1d78003001e05246a98133038e1b82007c07300060ebc6e88cbb021a042c0098aa5000e1bda001c09d00e6000c2bc81d1000e0282001c003013a156405a800d029211e4237809701ee175400783c301ae16ec01c800109ba125403c400f829211e4006809d0ab202d4001846f01ee025c2ad869b04b6157c5e8837f0036059c019800f01960d1c171849b0835003e007804a806716e460c400f8066126c0d4825f00ca01e2001c12f013a15642af8bd10ab602d400680a90d36052401a804b000611bc12c800f0e5a00fc0e18167015e032c01984e104f602fc04740af84b205242378559016a003c006837f1dda058404740a9813a15e40e881df0141027604e83af0b02378401a80a182ce004a04ecff5075e16041528ea50dde02740b381d9002502760398ff5075e16041528ea50e1204ac0d485b5000e02cc0ee8e30811f040c084405d924202444f8405981c206d444981750306034a020c01b002e0104048812510d6049c75f814c8083023c45f4017800a010400b805d01910136182840f04ba1bba018c3af021a015a015c1a9003f0304000801f0e5a092401580e7032500ae00f872d04920304000802b17a2145406c800d032630bc0548131074603cc08782b3070a02c4240402b803e1cb406080d9005608cc12c86e3022a072404c402b8e5a090c12480c101b200040158259003605dc08883a31e6a0e1402c80228057059c068401f805603042278519084a310c6f985430d4e305c2a0835d06ae01340188cd301be00040068087003e0444052823d00d21bd200fc259003e028404e40a581da02ba018c349006212040d884e716a22e5c0c686110c4e084a018c2bb0eaa00c2026c0c10a860d246fc8c431bf630fc15d81b100632d440188b9680570304006859d1a4631c407280a50e5a109462185431e4a1a9c6fd854106ba0d5c0c2802b1b6e10241238f15055e051c026830b05a90296060859d01ca348c0008259001a006c07584250d4e05642a08db7048a091c0c980a502ed03ae060859d0e5a039606c82430ac21732060c6e1084a1bdc0d48c168143006c19f80c110b9017607e813700b9023e00d828b0142230a00bc8bf002e29ea043c087011e064a052c54300fe00341d180dd026203340878f59014a072424040a584d20e12050cebf1175027600d8a8300c21102014c1bb0002) (ReplayFast.packedGroup 4 0x6002412c8001201e004a000c0050012000400f800717562b5c5bb800b0376003457b400b800605540038b77001200045d5801f15ae002c5848027005603140118b9b113500360408025058a3f8a005c083008d00160048259003601c4001c00904b2006c002800302ed0016002885900120964002809111250016004825900360bcc002800900c209640d4810480130064004801d03de009a004c00f0022090c00a824b003201fc2cb8007001a00742dc85b500f22d4c0198d97004210bc7c980090016029c25f8e810092005c03a401d803200da008c019001e01fc01b85b50021006600e802d005e089401a80190052079c04f4019805a003c03f802f044a40a41b4803b010a07f41ff8019006100d6016800f00fe00bc112902906d200ec04281fd07fe006400386ff0063090c10d801501c6348c020402f803a03ba016c00f00fe165c031401d801e3094007807f0b6a16e41018597000e098c016822d1e3e092c01e83c901163a0417c801d0186033c08081e3160e2d545878083016e0b0c01785e6803b003c03f82030b6a001c07f822c8023001c00e400f80da004409c800f006d00b600f8acf158e088c571401f819a007c57b4029800e2dfc0f38bcc804f001c03c80010325))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21057 : (runProg 6 (evenMask 217) (s21057,get4 s21057 0) p21057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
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
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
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
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6567 := (m.poolC false [27, 63] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h64 h72 h78 h87 h88 h92 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u90 := (R u26 Z1307 26)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6565 u28 28) u64 64) u92 92) u128 128)
  have u105 := (R (R (R (R Z6566 u28 28) u64 64) u92 92) u128 128)
  have u47 := (R (R (R (R Z6567 u28 28) u64 64) u92 92) u128 128)
  have u111 := (R (R (R (R Z6568 u28 28) u64 64) u92 92) u128 128)
  have u80 := (R (R (R (R (R Z7361 u16 16) u28 28) u64 64) u92 92) u128 128)
  have u24 := (R (R (R (R (R Z7651 u28 28) u64 64) u88 88) u92 92) u128 128)
  have u94 := (R (R (R (R (R Z7740 u28 28) u30 30) u64 64) u92 92) u128 128)
  have good : Claims4 f s21057 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4974 u23 23) u87 87),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u94 Z1139 94),(R (R Z5557 u23 23) u87 87),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u113 Z2509 113),Z3458⟩,⟨⟨(R u1 Z200 1),(R Z5085 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u94 (R u80 Z1654 80) 94),Z5779,(R u94 (R u80 Z1654 80) 94),(R u94 (R u80 Z1654 80) 94)⟩,Z2678,Z3758⟩,⟨⟨(R u43 Z521 43),Z5202,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z2017 u47 47),(R (R Z7035 u64 64) u128 128),(R Z2017 u47 47),(R Z2017 u47 47)⟩,(R Z2887 u128 128),(R Z4167 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5328 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z2239 107),(R (R Z7690 u28 28) u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3101 u92 92) u128 128),Z4588⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5019,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1317 26),(R (R Z5575 u23 23) u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,(R u49 Z2532 49),Z3521⟩,⟨⟨(R Z270 u8 8),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1778 u102 102),Z5810,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2734,Z3829⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R Z5229 u23 23) u87 87),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z2051,(R (R Z7253 u28 28) u92 92),Z2051,Z2051⟩,(R u26 Z2956 26),Z4230⟩,⟨⟨(R Z959 u23 23),Z5416,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z2271 107),(R (R Z7759 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u109 (R u93 Z3151 93) 109),Z4696⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1412,Z5670,Z1412,Z1412⟩,(R u113 Z2604 113),Z3620⟩,⟨⟨(R u72 Z335 72),(R Z5155 u78 78),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1847,Z5870,Z1847,Z1847⟩,(R Z2784 u102 102),Z3878⟩,⟨⟨(R u109 Z657 109),Z5270,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u72 Z2093 72),Z7419,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2994 u90 90),(R (R Z4388 u23 23) u87 87)⟩,⟨⟨Z1018,Z5474,Z1018,Z1018⟩,⟨(R u109 Z2316 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3234 u47 47) u64 64),(R Z4918 u78 78)⟩⟩,⟨⟨⟨Z156,(R (R Z5065 u78 78) u102 102),Z156,Z156⟩,⟨Z1572,Z5755,Z1572,Z1572⟩,Z2660,Z3683⟩,⟨⟨(R u26 Z471 26),(R Z5180 u78 78),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u45 Z1892 45),(R (R Z6880 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2837 u87 87),Z4100⟩,⟨⟨(R u80 Z756 80),Z5292,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z2202 u105 105),(R (R Z7526 u28 28) u92 92),(R Z2202 u105 105),(R Z2202 u105 105)⟩,(R u107 Z3037 107),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z1095,(R (R Z5527 u23 23) u87 87),Z1095,Z1095⟩,(R u109 Z2356 109),Z3372,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4978 u23 23) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1212 24),(R (R (R Z5563 u23 23) u87 87) u102 102),(R u24 Z1212 24),(R u24 Z1212 24)⟩,(R u113 Z2515 113),Z3464⟩,⟨⟨(R u65 Z226 65),(R (R Z5094 u78 78) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5786,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2687 49),Z3762⟩,⟨⟨(R u43 Z531 43),Z5207,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z2022 u47 47),(R (R (R (R Z7136 u28 28) u64 64) u92 92) u128 128),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R (R Z2892 u88 88) u128 128),(R Z4176 u78 78)⟩,⟨⟨Z883,(R (R Z5338 u23 23) u87 87),Z883,Z883⟩,⟨(R u43 Z2243 43),(R (R Z7695 u28 28) u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u45 Z3108 45),Z4608⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5027,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R Z5579 u23 23) u87 87),(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,(R u113 Z2552 113),Z3564⟩,⟨⟨(R u72 Z276 72),(R Z5132 u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1784,(R Z5830 u102 102),Z1784,Z1784⟩,Z2749,Z3858⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5233 u23 23) u87 87),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z2057,Z7272,Z2057,Z2057⟩,(R u26 Z2961 26),Z4239⟩,⟨⟨(R Z984 u87 87),(R (R Z5422 u23 23) u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z2275 107),(R (R Z7764 u28 28) u92 92),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3180 u30 30) u64 64),Z4708⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5049,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u93 Z1497 93) 94),Z5679,(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,(R u113 Z2614 113),Z3641⟩,⟨⟨(R u72 Z386 72),(R Z5163 u78 78),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1859,Z6779,Z1859,Z1859⟩,Z2789,Z3882⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5274,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z2155,(R (R Z7448 u28 28) u92 92),Z2155,Z2155⟩,Z2999,(R (R Z4398 u23 23) u87 87)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5483 u102 102),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7848 u64 64) u128 128),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3255,Z4925⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z5069 u78 78),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1591,Z5760,Z1591,Z1591⟩,Z2665,Z3708⟩,⟨⟨(R u26 Z478 26),(R Z5185 u78 78),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R Z1939 u102 102),(R (R Z6936 u28 28) u92 92),(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2841,(R (R (R Z4133 u23 23) u78 78) u87 87)⟩,⟨⟨(R u80 Z809 80),Z5297,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z2206 u105 105),(R (R Z7556 u64 64) u128 128),(R Z2206 u105 105),(R Z2206 u105 105)⟩,(R u107 Z3045 107),(R Z4484 u102 102)⟩,⟨⟨Z1102,(R (R Z5531 u23 23) u87 87),Z1102,Z1102⟩,Z2435,Z3388,(R (R Z4952 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4997,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R Z1223 u23 23) 24),(R (R Z5567 u23 23) u87 87),(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,(R u113 Z2521 113),Z3489⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5103 u23 23) u78 78) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1742,(R Z5792 u102 102),Z1742,Z1742⟩,(R u113 Z2712 113),Z3767⟩,⟨⟨(R u107 Z548 107),Z5218,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z2038,(R (R Z7205 u28 28) u92 92),Z2038,Z2038⟩,(R u113 Z2924 113),(R Z4183 u78 78)⟩,⟨⟨(R Z930 u90 90),Z5362,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u43 Z2247 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3134 109),(R Z4644 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5033 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1385 u28 28),(R (R Z5584 u23 23) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u113 Z2556 113),Z3572⟩,⟨⟨Z315,(R Z5137 u78 78),Z315,Z315⟩,⟨(R u107 Z1818 107),Z5839,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2759,Z3863⟩,⟨⟨(R u80 Z604 80),(R Z5250 u102 102),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z2066,(R (R Z7286 u64 64) u128 128),Z2066,Z2066⟩,(R u26 Z2966 26),(R Z4284 u102 102)⟩,⟨⟨Z989,(R (R Z5427 u23 23) u87 87),Z989,Z989⟩,⟨(R u45 Z2299 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3184 u30 30) u64 64),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5053,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u94 (R u93 Z1501 93) 94),Z5693,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,Z2633,Z3656⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5169 u78 78) u102 102),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1877,(R (R Z6796 u28 28) u92 92),Z1877,Z1877⟩,Z2815,Z3886⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z5279,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z2178 u41 41),(R (R (R (R Z7452 u28 28) u64 64) u92 92) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,(R u43 Z3015 43),(R (R Z4405 u23 23) u87 87)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z5498,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u45 Z2332 45),(R (R Z3262 u111 111) u128 128),Z4930⟩⟩,⟨⟨⟨Z183,(R (R (R Z5074 u23 23) u78 78) u87 87),Z183,Z183⟩,⟨Z1605,Z5768,Z1605,Z1605⟩,Z2670,Z3715⟩,⟨⟨(R Z507 u78 78),(R Z5189 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1959,(R (R Z6991 u64 64) u128 128),Z1959,Z1959⟩,(R u24 Z2853 24),(R Z4141 u78 78)⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z5302,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u43 Z2222 43),(R (R Z7592 u28 28) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3075 u28 28) u64 64),Z4508⟩,⟨⟨(R u24 Z1111 24),(R (R Z5545 u23 23) u87 87),(R u24 Z1111 24),(R u24 Z1111 24)⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3436,Z4963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5013 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1293 93),(R (R Z5571 u23 23) u87 87),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u49 Z2526 49),Z3500⟩,⟨⟨Z265,(R (R (R Z5110 u23 23) u78 78) u87 87),Z265,Z265⟩,⟨Z1755,Z5803,Z1755,Z1755⟩,(R u113 Z2719 113),Z3800⟩,⟨⟨(R u107 Z557 107),(R (R Z5225 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z2047 u111 111),(R (R Z7249 u28 28) u92 92),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2946,(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R Z934 u90 90),Z5406,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u43 Z2251 43),(R (R Z7754 u28 28) u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u109 Z3143 109),Z4676⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5038,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1408 u92 92),(R Z5664 u102 102),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2579 49),Z3615⟩,⟨⟨(R u72 Z328 72),(R Z5151 u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,Z2773,Z3873⟩,⟨⟨(R u45 Z625 45),Z5256,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z2083,(R (R Z7401 u28 28) u92 92),Z2083,Z2083⟩,Z2983,(R (R Z4375 u23 23) u87 87)⟩,⟨⟨(R u24 Z996 24),Z5445,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u45 Z2310 45),(R (R Z7822 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u94 Z3204 94),(R (R Z4913 u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 (R u93 Z1547 93) 94),Z5701,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,Z2648,Z3675⟩,⟨⟨(R u65 Z440 65),(R Z5175 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1887,(R (R Z6862 u64 64) u128 128),Z1887,Z1887⟩,Z2827,Z4076⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5284,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z2198,(R (R Z7485 u64 64) u128 128),Z2198,Z2198⟩,(R u107 Z3028 107),(R (R Z4411 u23 23) u87 87)⟩,⟨⟨(R u93 Z1076 93),(R (R Z5523 u23 23) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u45 Z2336 45),Z3327,Z4934⟩⟩,⟨⟨⟨Z187,(R (R Z5080 u78 78) u102 102),Z187,Z187⟩,⟨Z1617,Z5773,Z1617,Z1617⟩,Z2674,Z3733⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z5194 u23 23) u87 87),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1996,(R (R Z7015 u64 64) u128 128),Z1996,Z1996⟩,Z2867,(R Z4156 u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5308,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z2228 107),(R (R Z7611 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3080,Z4568⟩,⟨⟨Z1128,(R (R Z5549 u23 23) u87 87),Z1128,Z1128⟩,(R u49 Z2505 49),Z3452,(R (R Z4970 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4975 u23 23) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1140,(R (R Z5558 u23 23) u87 87),Z1140,Z1140⟩,(R u113 Z2511 113),Z3460⟩,⟨⟨(R u1 Z206 1),(R Z5086 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1678,Z5780,Z1678,Z1678⟩,Z2679,Z3759⟩,⟨⟨(R u43 Z522 43),Z5203,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z2018 u47 47),(R (R Z7036 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,(R (R Z2888 u88 88) u128 128),(R Z4168 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5330 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z2240 107),(R (R Z7691 u28 28) u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3102 u92 92),(R Z4592 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5020,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1327 26),(R (R Z5576 u23 23) u87 87),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u113 Z2549 113),Z3524⟩,⟨⟨(R Z271 u8 8),(R Z5129 u78 78),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1780 u102 102),(R Z5818 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2742,Z3830⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z5230 u23 23) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z2052,(R (R Z7254 u28 28) u92 92),Z2052,Z2052⟩,Z2957,Z4232⟩,⟨⟨Z970,Z5417,Z970,Z970⟩,⟨(R u107 Z2272 107),(R (R Z7760 u28 28) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3158,Z4701⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5045,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u93 Z1493 93) 94),Z5671,(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,(R u113 Z2605 113),Z3632⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5156 u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1850,Z5871,Z1850,Z1850⟩,(R Z2785 u102 102),Z3879⟩,⟨⟨(R u109 Z659 109),Z5271,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u72 Z2094 72),(R (R Z7422 u64 64) u128 128),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z2995 u90 90),(R (R (R Z4392 u23 23) u87 87) u102 102)⟩,⟨⟨Z1019,Z5476,Z1019,Z1019⟩,⟨(R u109 Z2317 109),(R (R Z7841 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R (R Z3235 u47 47) u64 64),(R Z4919 u78 78)⟩⟩,⟨⟨⟨Z161,(R Z5066 u78 78),Z161,Z161⟩,⟨Z1578,Z5756,Z1578,Z1578⟩,Z2661,Z3684⟩,⟨⟨Z472,(R Z5181 u78 78),Z472,Z472⟩,⟨(R u109 Z1930 109),(R (R Z6883 u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2838 u87 87),Z4108⟩,⟨⟨(R u80 Z758 80),Z5293,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z2203 u105 105),(R (R Z7527 u28 28) u92 92),(R Z2203 u105 105),(R Z2203 u105 105)⟩,(R u107 Z3041 107),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R u24 Z1096 24),(R (R Z5528 u23 23) u87 87),(R u24 Z1096 24),(R u24 Z1096 24)⟩,(R u109 Z2358 109),Z3375,Z4949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4992,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1216 24),(R (R (R Z5564 u23 23) u87 87) u102 102),(R u24 Z1216 24),(R u24 Z1216 24)⟩,(R u113 Z2516 113),Z3465⟩,⟨⟨(R u65 Z227 65),(R Z5098 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5787,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2688 49),Z3763⟩,⟨⟨(R u107 Z542 107),(R (R Z5208 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z2025,(R (R Z7151 u64 64) u128 128),Z2025,Z2025⟩,Z2893,(R Z4177 u78 78)⟩,⟨⟨(R u26 Z894 26),(R (R Z5339 u23 23) u87 87),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u43 Z2244 43),(R (R (R (R Z7696 u28 28) u64 64) u92 92) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u45 Z3113 45),Z4620⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5028,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1360,(R (R Z5580 u23 23) u87 87),Z1360,Z1360⟩,(R u113 Z2553 113),Z3566⟩,⟨⟨(R u72 Z285 72),(R Z5133 u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u43 Z1789 43),(R Z5831 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2751,Z3859⟩,⟨⟨(R u80 Z592 80),(R (R Z5234 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z2060,(R (R Z7277 u64 64) u128 128),Z2060,Z2060⟩,(R u26 Z2962 26),Z4250⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5423 u23 23) u87 87) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z2276 107),(R (R (R (R Z7765 u28 28) u64 64) u92 92) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3181 u30 30) u64 64),Z4720⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5050,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z5682 u102 102),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u113 Z2616 113),Z3651⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5164 u78 78),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1862,(R (R Z6783 u28 28) u92 92),Z1862,Z1862⟩,Z2795,Z3883⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5275,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z2175,(R (R Z7449 u28 28) u92 92),Z2175,Z2175⟩,(R u43 Z3005 43),(R (R Z4399 u23 23) u87 87)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5489,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2329,(R (R Z7850 u64 64) u128 128),Z2329,Z2329⟩,(R (R Z3258 u111 111) u128 128),Z4927⟩⟩,⟨⟨⟨Z175,(R Z5070 u78 78),Z175,Z175⟩,⟨(R u93 Z1599 93),(R Z5765 u102 102),(R u93 Z1599 93),(R u93 Z1599 93)⟩,Z2666,Z3710⟩,⟨⟨Z489,(R Z5186 u78 78),Z489,Z489⟩,⟨Z1953,(R (R Z6945 u64 64) u128 128),Z1953,Z1953⟩,(R u24 Z2844 24),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u80 Z810 80),Z5298,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u43 Z2212 43),(R (R Z7560 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3052,Z4492⟩,⟨⟨Z1105,(R (R Z5542 u23 23) u87 87),Z1105,Z1105⟩,(R (R Z2456 u47 47) u64 64),Z3432,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),(R (R Z5568 u23 23) u87 87),(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,(R u49 Z2523 49),Z3495⟩,⟨⟨Z244,(R (R (R Z5105 u23 23) u78 78) u87 87),Z244,Z244⟩,⟨Z1743,Z5797,Z1743,Z1743⟩,(R u113 Z2713 113),Z3773⟩,⟨⟨(R u107 Z551 107),Z5219,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z2043 u111 111),(R (R Z7217 u28 28) u92 92),(R Z2043 u111 111),(R Z2043 u111 111)⟩,(R u113 Z2928 113),(R Z4184 u78 78)⟩,⟨⟨(R Z931 u90 90),Z5380,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z2248 43),(R (R Z7749 u28 28) u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3137 109),(R Z4648 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5034 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1401,(R (R Z5585 u23 23) u87 87),Z1401,Z1401⟩,(R u113 Z2557 113),Z3575⟩,⟨⟨Z318,(R Z5148 u78 78),Z318,Z318⟩,⟨(R u107 Z1819 107),Z5843,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2762,Z3864⟩,⟨⟨(R Z615 u92 92),Z5251,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z2080,(R (R Z7289 u64 64) u128 128),Z2080,Z2080⟩,Z2973,Z4312⟩,⟨⟨(R u24 Z990 24),(R (R Z5428 u23 23) u87 87),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u45 Z2300 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u94 Z3193 94),(R Z4909 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5055,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1506 93),Z5696,(R u93 Z1506 93),(R u93 Z1506 93)⟩,Z2645,Z3660⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5170 u78 78) u102 102),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1884,Z6801,Z1884,Z1884⟩,Z2816,Z3910⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5280,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R Z2179 u41 41),(R (R Z7467 u64 64) u128 128),(R Z2179 u41 41),(R Z2179 u41 41)⟩,(R u43 Z3016 43),(R (R Z4407 u23 23) u87 87)⟩,⟨⟨(R (R Z1063 u23 23) u29 29),Z5502,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,(R u45 Z2333 45),(R Z3263 u111 111),Z4931⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5076 u78 78),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u93 Z1610 93),Z5769,(R u93 Z1610 93),(R u93 Z1610 93)⟩,Z2671,Z3716⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z5190 u78 78),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1962,(R (R Z6996 u28 28) u92 92),Z1962,Z1962⟩,(R u24 Z2856 24),(R Z4143 u78 78)⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z5304,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u43 Z2223 43),(R (R Z7593 u28 28) u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3076 u28 28),Z4510⟩,⟨⟨Z1114,(R (R Z5546 u23 23) u87 87),Z1114,Z1114⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3437,Z4965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5015,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1304 u90 90),(R (R Z5572 u23 23) u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u49 Z2527 49),Z3506⟩,⟨⟨Z267,(R (R (R Z5111 u23 23) u78 78) u87 87),Z267,Z267⟩,⟨Z1756,Z5805,Z1756,Z1756⟩,(R u113 Z2720 113),Z3810⟩,⟨⟨(R u107 Z558 107),(R (R Z5226 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z2048 u111 111),(R (R Z7250 u28 28) u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2947,Z4206⟩,⟨⟨Z936,Z5410,Z936,Z936⟩,⟨(R u43 Z2252 43),(R (R Z7755 u28 28) u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u109 Z3145 109),Z4689⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5041,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1409 u92 92),Z5665,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2588 49),Z3616⟩,⟨⟨(R u72 Z330 72),(R Z5152 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1837,Z5858,Z1837,Z1837⟩,Z2775,Z3874⟩,⟨⟨(R u45 Z627 45),Z5257,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u72 Z2084 72),Z7406,(R u72 Z2084 72),(R u72 Z2084 72)⟩,Z2984,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u24 Z1001 24),Z5449,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z2311 45),(R (R Z7826 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3205 u128 128),(R Z4914 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5061 u78 78),Z139,Z139⟩,⟨(R u94 (R u93 Z1549 93) 94),Z5707,(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,Z2650,Z3677⟩,⟨⟨(R u65 Z446 65),(R Z5176 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1888,Z6863,Z1888,Z1888⟩,Z2834,Z4084⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5288 u102 102),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z2199,(R (R Z7488 u64 64) u128 128),Z2199,Z2199⟩,(R u107 Z3031 107),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5524 u23 23) u87 87) u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u45 Z2337 45),Z3328,Z4935⟩⟩,⟨⟨⟨Z191,(R Z5082 u78 78),Z191,Z191⟩,⟨(R Z1623 u87 87),Z5776,(R Z1623 u87 87),(R Z1623 u87 87)⟩,Z2675,Z3735⟩,⟨⟨Z512,Z5196,Z512,Z512⟩,⟨Z2006,(R (R Z7021 u64 64) u128 128),Z2006,Z2006⟩,Z2869,(R (R Z4160 u78 78) u102 102)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5309,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z2229 107),(R (R Z7617 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3092,Z4572⟩,⟨⟨(R u94 Z1129 94),(R (R Z5550 u23 23) u87 87),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R u113 Z2506 113),Z3454,(R (R (R Z4971 u23 23) u87 87) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4976 u23 23) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u94 Z1141 94),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u113 Z2512 113),Z3462⟩,⟨⟨(R u65 Z221 65),(R Z5087 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5783,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2680,Z3760⟩,⟨⟨(R u43 Z525 43),Z5204,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z2020 u47 47),(R (R Z7072 u28 28) u92 92),(R Z2020 u47 47),(R Z2020 u47 47)⟩,(R (R Z2890 u88 88) u128 128),(R Z4173 u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5334 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7692 u28 28) u92 92),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R (R Z3103 u92 92) u128 128),Z4596⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5023,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R Z5577 u23 23) u87 87),(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,(R u113 Z2550 113),Z3525⟩,⟨⟨Z272,(R (R Z5130 u78 78) u102 102),Z272,Z272⟩,⟨Z1781,(R Z5819 u102 102),Z1781,Z1781⟩,Z2746,Z3831⟩,⟨⟨(R Z589 u28 28),(R (R Z5231 u23 23) u87 87),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z2054,(R (R Z7255 u28 28) u92 92),Z2054,Z2054⟩,Z2958,Z4234⟩,⟨⟨Z971,(R (R Z5419 u23 23) u87 87),Z971,Z971⟩,⟨(R u107 Z2273 107),(R (R Z7761 u28 28) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3163,Z4703⟩⟩,⟨⟨⟨Z87,Z5046,Z87,Z87⟩,⟨(R u94 (R u93 Z1494 93) 94),Z5675,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u113 Z2612 113),Z3635⟩,⟨⟨(R u72 Z383 72),(R Z5161 u78 78),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1853,(R (R Z6754 u28 28) u92 92),Z1853,Z1853⟩,(R Z2786 u102 102),Z3880⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5272,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u72 Z2095 72),(R (R Z7434 u28 28) u92 92),(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R Z2997 u90 90),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z1025,Z5480,Z1025,Z1025⟩,⟨(R u109 Z2325 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R (R Z3236 u47 47) u64 64),(R Z4920 u78 78)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5067 u78 78),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1579,Z5757,Z1579,Z1579⟩,Z2663,Z3688⟩,⟨⟨(R u26 Z475 26),(R Z5182 u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u109 Z1931 109),Z6911,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2839 u87 87),Z4116⟩,⟨⟨(R Z776 u111 111),Z5294,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z2204 u105 105),(R (R Z7529 u28 28) u92 92),(R Z2204 u105 105),(R Z2204 u105 105)⟩,(R u107 Z3042 107),Z4476⟩,⟨⟨(R u24 Z1098 24),(R (R Z5529 u23 23) u87 87),(R u24 Z1098 24),(R u24 Z1098 24)⟩,(R u109 Z2361 109),Z3378,Z4950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4994 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1219 24),(R (R (R Z5565 u23 23) u87 87) u102 102),(R u24 Z1219 24),(R u24 Z1219 24)⟩,(R u113 Z2517 113),Z3467⟩,⟨⟨(R u65 Z233 65),(R Z5099 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5789 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2694 49),Z3764⟩,⟨⟨(R u107 Z545 107),(R Z5214 u102 102),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z2032,(R (R Z7192 u28 28) u92 92),Z2032,Z2032⟩,(R u49 Z2902 49),(R Z4179 u78 78)⟩,⟨⟨Z906,Z5353,Z906,Z906⟩,⟨(R u43 Z2245 43),(R (R Z7722 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u45 Z3117 45),(R Z4624 u102 102)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5029 u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1383 u28 28),(R (R Z5582 u23 23) u87 87),(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u113 Z2554 113),Z3569⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z5135 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1807,(R Z5832 u102 102),Z1807,Z1807⟩,Z2754,Z3860⟩,⟨⟨Z593,Z5248,Z593,Z593⟩,⟨Z2061,Z7279,Z2061,Z2061⟩,(R u26 Z2964 26),(R (R Z4260 u23 23) u87 87)⟩,⟨⟨Z986,(R (R Z5424 u23 23) u87 87),Z986,Z986⟩,⟨(R u107 Z2277 107),(R (R (R (R Z7767 u28 28) u64 64) u92 92) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3182 u30 30) u64 64),Z4732⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5051,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u94 (R u93 Z1499 93) 94),(R Z5686 u102 102),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,(R u113 Z2617 113),Z3653⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5166 u78 78) u102 102),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1866,Z6788,Z1866,Z1866⟩,Z2801,Z3884⟩,⟨⟨(R Z693 u16 16),Z5276,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z2176 u41 41),(R (R Z7450 u28 28) u92 92),(R Z2176 u41 41),(R Z2176 u41 41)⟩,(R u43 Z3009 43),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨(R Z1038 u88 88),Z5494,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z2330 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3260 u111 111) u128 128),Z4928⟩⟩,⟨⟨⟨(R u72 Z178 72),(R Z5071 u78 78),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u93 Z1602 93),(R Z5766 u102 102),(R u93 Z1602 93),(R u93 Z1602 93)⟩,Z2667,Z3712⟩,⟨⟨Z500,(R Z5187 u78 78),Z500,Z500⟩,⟨Z1955,(R (R Z6949 u28 28) u92 92),Z1955,Z1955⟩,(R u24 Z2847 24),(R (R (R Z4135 u23 23) u78 78) u87 87)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5299,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u43 Z2213 43),(R (R Z7566 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3073 u64 64),Z4496⟩,⟨⟨(R u24 Z1107 24),(R (R (R Z5543 u23 23) u87 87) u102 102),(R u24 Z1107 24),(R u24 Z1107 24)⟩,(R (R Z2457 u16 16) u47 47),Z3433,Z4960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5001,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,(R (R Z5569 u23 23) u87 87),Z1254,Z1254⟩,(R u49 Z2524 49),Z3496⟩,⟨⟨Z247,(R (R (R (R Z5107 u23 23) u78 78) u87 87) u102 102),Z247,Z247⟩,⟨Z1749,Z5798,Z1749,Z1749⟩,(R u113 Z2714 113),Z3774⟩,⟨⟨(R u107 Z554 107),Z5221,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z2044 u111 111),(R (R Z7226 u64 64) u128 128),(R Z2044 u111 111),(R Z2044 u111 111)⟩,(R u113 Z2934 113),(R Z4188 u78 78)⟩,⟨⟨Z932,Z5381,Z932,Z932⟩,⟨(R u43 Z2249 43),(R (R Z7752 u28 28) u92 92),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u109 Z3139 109),Z4673⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5035 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1403,(R (R Z5586 u23 23) u87 87),Z1403,Z1403⟩,(R u113 Z2558 113),Z3613⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R (R Z5149 u78 78) u102 102),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R u107 Z1827 107),Z5854,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2764,Z3866⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨Z2081,(R (R Z7291 u64 64) u128 128),Z2081,Z2081⟩,Z2975,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨Z993,(R (R Z5429 u23 23) u87 87),Z993,Z993⟩,⟨(R u45 Z2301 45),(R (R Z7816 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u94 Z3202 94),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5056,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1507 93),Z5697,(R u93 Z1507 93),(R u93 Z1507 93)⟩,Z2646,Z3671⟩,⟨⟨(R u65 Z434 65),(R (R Z5171 u78 78) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1885,(R (R Z6843 u28 28) u92 92),Z1885,Z1885⟩,Z2818,(R (R Z3918 u23 23) u87 87)⟩,⟨⟨Z724,Z5281,Z724,Z724⟩,⟨(R Z2180 u41 41),(R (R Z7473 u64 64) u128 128),(R Z2180 u41 41),(R Z2180 u41 41)⟩,(R u43 Z3018 43),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨(R Z1067 u29 29),Z5507,(R Z1067 u29 29),(R Z1067 u29 29)⟩,(R u45 Z2334 45),Z3321,Z4932⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z5078 u78 78),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u93 Z1611 93),Z5770,(R u93 Z1611 93),(R u93 Z1611 93)⟩,Z2672,Z3719⟩,⟨⟨(R Z509 u90 90),(R Z5191 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1964,(R (R Z6997 u28 28) u92 92),Z1964,Z1964⟩,(R u24 Z2859 24),(R Z4144 u78 78)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5305,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u43 Z2224 43),(R (R Z7595 u28 28) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3077 u28 28) u64 64),Z4556⟩,⟨⟨(R u94 Z1126 94),(R (R Z5547 u23 23) u87 87),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R u80 Z2479 80),Z3439,(R (R Z4967 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5017,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1315 26),(R (R Z5573 u23 23) u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u49 Z2528 49),Z3517⟩,⟨⟨(R Z268 u8 8),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1771,Z5806,Z1771,Z1771⟩,(R u113 Z2726 113),Z3817⟩,⟨⟨Z559,(R (R (R Z5227 u23 23) u87 87) u102 102),Z559,Z559⟩,⟨Z2049,(R (R Z7251 u28 28) u92 92),Z2049,Z2049⟩,(R u26 Z2950 26),Z4218⟩,⟨⟨(R Z957 u23 23),Z5411,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z2269 107),(R (R Z7757 u28 28) u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 (R u93 Z3147 93) 109),Z4691⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5042,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1410 u92 92),Z5667,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2591 49),Z3618⟩,⟨⟨(R u72 Z331 72),(R Z5153 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1840,Z5859,Z1840,Z1840⟩,(R Z2781 u102 102),Z3875⟩,⟨⟨(R u45 Z631 45),Z5268,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u72 Z2085 72),(R (R Z7410 u64 64) u128 128),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2986,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R u24 Z1002 24),Z5453,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z7829 u64 64) u128 128),(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,Z3211,(R Z4915 u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5063 u78 78),Z141,Z141⟩,⟨(R u94 (R u93 Z1554 93) 94),(R Z5753 u102 102),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,Z2651,Z3680⟩,⟨⟨(R Z455 u105 105),(R Z5177 u78 78),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1889,Z6870,Z1889,Z1889⟩,(R Z2835 u87 87),Z4088⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5290 u102 102),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨Z2200,(R (R Z7512 u28 28) u92 92),Z2200,Z2200⟩,(R u107 Z3033 107),(R (R Z4413 u23 23) u87 87)⟩,⟨⟨(R u93 Z1088 93),(R (R Z5525 u23 23) u87 87),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u45 Z2338 45),Z3339,Z4936⟩⟩,⟨⟨⟨Z194,(R Z5083 u78 78),Z194,Z194⟩,⟨Z1625,Z5777,Z1625,Z1625⟩,Z2676,Z3737⟩,⟨⟨(R u43 Z516 43),Z5198,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z2012,(R (R Z7026 u64 64) u128 128),Z2012,Z2012⟩,Z2872,(R Z4165 u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5312,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z2230 107),(R (R Z7622 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3099 u128 128),Z4576⟩,⟨⟨(R u94 Z1130 94),(R (R Z5553 u23 23) u87 87),(R u94 Z1130 94),(R u94 Z1130 94)⟩,(R u113 Z2507 113),Z3455,(R (R Z4972 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4977 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5561 u23 23) u87 87) u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u113 Z2513 113),Z3463⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5088 u23 23) u78 78) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5784,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2682 49),Z3761⟩,⟨⟨(R u43 Z530 43),Z5206,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R Z2021 u47 47),(R (R Z7081 u64 64) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,(R (R Z2891 u88 88) u128 128),(R Z4175 u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5335 u23 23) u87 87),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2242,(R (R Z7693 u28 28) u92 92),Z2242,Z2242⟩,(R (R Z3104 u92 92) u128 128),Z4600⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5024,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R Z5578 u23 23) u87 87),(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,(R u113 Z2551 113),Z3546⟩,⟨⟨(R Z273 u8 8),(R Z5131 u78 78),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1782 u102 102),(R Z5828 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2748,Z3854⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5232 u23 23) u87 87),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z2055,(R (R (R (R Z7256 u28 28) u64 64) u92 92) u128 128),Z2055,Z2055⟩,(R u26 Z2959 26),Z4237⟩,⟨⟨(R Z983 u87 87),(R (R Z5421 u23 23) u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z2274 107),(R (R (R (R Z7762 u28 28) u64 64) u92 92) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3179 u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5048,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u93 Z1495 93) 94),Z5678,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,(R u113 Z2613 113),Z3639⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5162 u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1858,(R (R Z6763 u64 64) u128 128),Z1858,Z1858⟩,Z2787,Z3881⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5273,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z2096 u102 102),(R (R Z7447 u28 28) u92 92),(R Z2096 u102 102),(R Z2096 u102 102)⟩,(R Z2998 u90 90),(R (R Z4397 u23 23) u87 87)⟩,⟨⟨Z1031,(R Z5481 u102 102),Z1031,Z1031⟩,⟨(R u109 Z2326 109),(R (R Z7847 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3237 u47 47),(R (R Z4923 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z5068 u78 78),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1582,Z5758,Z1582,Z1582⟩,Z2664,Z3707⟩,⟨⟨(R u26 Z476 26),(R Z5184 u78 78),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u109 Z1936 109),(R (R Z6916 u64 64) u128 128),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2840,Z4120⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z5296,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R Z2205 u105 105),(R (R (R (R Z7530 u28 28) u64 64) u92 92) u128 128),(R Z2205 u105 105),(R Z2205 u105 105)⟩,(R u107 Z3044 107),Z4480⟩,⟨⟨(R u24 Z1099 24),(R (R Z5530 u23 23) u87 87),(R u24 Z1099 24),(R u24 Z1099 24)⟩,(R (R Z2381 u78 78) u102 102),Z3385,Z4951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4996,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),(R (R Z5566 u23 23) u87 87),(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,(R u113 Z2518 113),Z3488⟩,⟨⟨(R u65 Z237 65),(R Z5101 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1731,(R Z5791 u102 102),Z1731,Z1731⟩,(R u113 Z2708 113),Z3765⟩,⟨⟨(R u107 Z547 107),Z5216,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z2034,(R (R Z7201 u64 64) u128 128),Z2034,Z2034⟩,(R u113 Z2921 113),(R Z4181 u78 78)⟩,⟨⟨Z921,Z5357,Z921,Z921⟩,⟨(R u43 Z2246 43),(R (R Z7726 u64 64) u128 128),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u45 Z3119 45),(R Z4628 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5032 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1384 u28 28),(R (R Z5583 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,(R u113 Z2555 113),Z3570⟩,⟨⟨Z300,(R Z5136 u78 78),Z300,Z300⟩,⟨(R u107 Z1815 107),(R Z5836 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2757,Z3861⟩,⟨⟨(R u80 Z602 80),Z5249,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z2063,(R (R Z7282 u64 64) u128 128),Z2063,Z2063⟩,(R u26 Z2965 26),Z4280⟩,⟨⟨(R Z988 u87 87),(R (R Z5426 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z2278 107),(R (R (R (R Z7768 u28 28) u64 64) u92 92) u128 128),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3183 u30 30),(R Z4904 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5052,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u94 (R u93 Z1500 93) 94),Z5692,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,Z2628,Z3654⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5168 u78 78) u102 102),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1875,(R (R Z6792 u64 64) u128 128),Z1875,Z1875⟩,Z2804,Z3885⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5278,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z2177 u41 41),(R (R Z7451 u28 28) u92 92),(R Z2177 u41 41),(R Z2177 u41 41)⟩,(R u43 Z3011 43),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z5496,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u45 Z2331 45),(R (R Z3261 u111 111) u128 128),(R Z4929 u102 102)⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z5072 u78 78),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1604,(R Z5767 u102 102),Z1604,Z1604⟩,Z2669,Z3713⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z5188 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1956,(R (R Z6961 u28 28) u92 92),Z1956,Z1956⟩,(R u24 Z2850 24),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5301,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u43 Z2214 43),(R (R Z7578 u28 28) u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3074 u28 28) u64 64),Z4500⟩,⟨⟨(R u24 Z1108 24),(R (R Z5544 u23 23) u87 87),(R u24 Z1108 24),(R u24 Z1108 24)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3434,Z4961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5012,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1292 93),(R (R Z5570 u23 23) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R u49 Z2525 49),Z3498⟩,⟨⟨Z256,(R (R (R Z5109 u23 23) u78 78) u87 87),Z256,Z256⟩,⟨Z1754,Z5801,Z1754,Z1754⟩,(R u113 Z2718 113),Z3794⟩,⟨⟨(R u107 Z556 107),(R (R Z5223 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z2046 u111 111),(R (R Z7238 u28 28) u92 92),(R Z2046 u111 111),(R Z2046 u111 111)⟩,(R Z2942 u105 105),(R (R Z4198 u23 23) u87 87)⟩,⟨⟨(R Z933 u90 90),(R Z5396 u102 102),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z2250 43),(R (R (R (R Z7753 u28 28) u64 64) u92 92) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 (R u93 Z3141 93) 109),Z4675⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5036,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1407 u92 92),Z5663,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2576 49),Z3614⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z5150 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R u107 Z1828 107),Z5855,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2771,Z3868⟩,⟨⟨(R u45 Z622 45),Z5253,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u72 Z2082 72),(R (R Z7292 u64 64) u128 128),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2978,(R (R Z4374 u23 23) u87 87)⟩,⟨⟨(R u24 Z995 24),(R (R Z5430 u23 23) u87 87),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z2309 45),Z7819,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u94 Z3203 94),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5057 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1518 93),Z5700,(R u93 Z1518 93),(R u93 Z1518 93)⟩,Z2647,Z3672⟩,⟨⟨(R u65 Z437 65),(R Z5172 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1886,(R (R (R (R Z6847 u28 28) u64 64) u92 92) u128 128),Z1886,Z1886⟩,Z2821,(R (R Z4068 u23 23) u87 87)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z5283,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z2197,(R (R Z7478 u64 64) u128 128),Z2197,Z2197⟩,(R u43 Z3019 43),(R (R Z4409 u23 23) u87 87)⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R Z5522 u23 23) u87 87),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,(R u45 Z2335 45),Z3325,Z4933⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z5079 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u93 Z1614 93),Z5771,(R u93 Z1614 93),(R u93 Z1614 93)⟩,Z2673,Z3724⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z5192 u78 78),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1967,(R (R (R (R Z7000 u28 28) u64 64) u92 92) u128 128),Z1967,Z1967⟩,(R Z2861 u64 64),(R Z4152 u78 78)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5306,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R (R (R Z7596 u28 28) u64 64) u92 92) u128 128),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R (R Z3078 u28 28) u64 64),(R Z4560 u102 102)⟩,⟨⟨Z1127,(R (R Z5548 u23 23) u87 87),Z1127,Z1127⟩,(R (R Z2482 u111 111) u128 128),Z3451,(R (R Z4969 u23 23) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5018,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1316 26),(R (R Z5574 u23 23) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,(R u49 Z2530 49),Z3519⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1772,Z5807,Z1772,Z1772⟩,Z2731,Z3826⟩,⟨⟨Z565,(R (R Z5228 u23 23) u87 87),Z565,Z565⟩,⟨Z2050,(R (R Z7252 u28 28) u92 92),Z2050,Z2050⟩,(R u26 Z2953 26),Z4226⟩,⟨⟨(R Z958 u23 23),Z5415,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z2270 107),(R (R (R (R Z7758 u28 28) u64 64) u92 92) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 (R u93 Z3150 93) 109),Z4692⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5043,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1411 u92 92),Z5669,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2602 113),Z3619⟩,⟨⟨(R u72 Z333 72),(R Z5154 u78 78),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1841,Z5868,Z1841,Z1841⟩,(R Z2783 u102 102),Z3876⟩,⟨⟨(R u45 Z633 45),(R Z5269 u102 102),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z2092,(R (R Z7413 u28 28) u92 92),Z2092,Z2092⟩,Z2989,(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R u24 Z1008 24),(R Z5473 u102 102),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z2315 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R (R Z3232 u47 47) u64 64),(R Z4917 u78 78)⟩⟩,⟨⟨⟨Z150,(R Z5064 u78 78),Z150,Z150⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5754,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,Z2659,Z3682⟩,⟨⟨Z459,(R Z5179 u78 78),Z459,Z459⟩,⟨Z1890,(R (R Z6873 u64 64) u128 128),Z1890,Z1890⟩,(R Z2836 u87 87),(R Z4092 u102 102)⟩,⟨⟨(R u80 Z755 80),(R Z5291 u102 102),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z2201,(R (R Z7525 u28 28) u92 92),Z2201,Z2201⟩,(R u107 Z3035 107),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5526 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z2339 45),Z3353,(R (R Z4938 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5084 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5778,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,Z2677,Z3756⟩,⟨⟨(R u43 Z519 43),(R Z5200 u102 102),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z2015,(R (R Z7033 u64 64) u128 128),Z2015,Z2015⟩,Z2878,(R Z4166 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5313 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z2238 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R (R Z3100 u92 92) u128 128),Z4584⟩,⟨⟨(R u94 Z1138 94),(R (R Z5554 u23 23) u87 87),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u113 Z2508 113),Z3456,(R (R Z4973 u23 23) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21057 ok21057)
