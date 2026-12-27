import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3162443) (lf 129753781469226) (lf 286725)) (node (lf 99517413531813) (lf 1144030864524427348) (lf 99517413531813) (lf 99517413531813)) (node (lf 42336231399437) (lf 954863188104085558) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621449384) (lf 7674476113383164837896) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 92918464454789) (lf 3219847) (lf 92918464454789) (lf 92918464454789)) (node (lf 876587) (lf 9371765723749927010320) (lf 876587) (lf 876587)) (node (lf 132506252353743) (lf 139650863104126) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 7674584201973245181964) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 10035389073414974177288) (lf 1080971124227833896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 105565197107224) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 123158187999304) (lf 8120901705) (lf 8120901705)) (node (lf 8523817079) (lf 801722101290909716) (lf 8523817079) (lf 8523817079))) (node (node (lf 12282175639) (lf 954870335600754742) (lf 12282175639) (lf 12282175639)) (node (lf 106115691323553) (lf 105565197238312) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990885) (lf 9372026965513663807564) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 7674638258362913259556) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3473749) (lf 8707908134668730171440) (lf 1335443)) (node (lf 100616656707719) (lf 6198790635077291409424) (lf 100616656707719) (lf 100616656707719)) (node (lf 130305886822541) (lf 113261241024584) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224444023324234301610) (lf 801728703729385480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403045515) (lf 107214464483344) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 138548129366032) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1745107) (lf 138552693653588) (lf 1745107) (lf 1745107)) (node (lf 132507192107241) (lf 8560226075896518934540) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 114908697043081) (lf 112161730093132) (lf 114908697043081) (lf 114908697043081)) (node (lf 134152566751380) (lf 918839887301017624) (lf 134152566751380) (lf 134152566751380)) (node (lf 12765696389844770111562) (lf 138552291098702) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 66528440393785) (lf 765703206855852070) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10330573028832560971784) (lf 116561118134307) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 42336097181701) (lf 105564391145512) (lf 42336097181701) (lf 42336097181701)) (node (lf 7852597349) (lf 1144052858045317204) (lf 7852597349) (lf 7852597349)) (node (lf 3522833) (lf 6567806593440074252326) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 12751192120) (lf 13221601413)) (node (lf 57727649128487) (lf 8264898028930557345808) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405666967695) (lf 138552290934862) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091565) (lf 91268592222216) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552868493) (lf 878294296514854936) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449436199) (lf 1135030261064138768) (lf 7449436199) (lf 7449436199)) (node (lf 9002984002601856041108) (lf 1008911881861857334) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 7674611224670521081870) (lf 7852679219) (lf 7852679219))) (node (node (lf 10134659219) (lf 139649520787582) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8855355973274968883224) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241820749) (lf 139654889734270) (lf 6241820749) (lf 6241820749)) (node (lf 8523833451) (lf 1071953479075741744) (lf 8523833451) (lf 8523833451))) (node (node (lf 12819112091) (lf 16913006627) (lf 12819112091) (lf 12819112091)) (node (lf 5302181895) (lf 9371864816135868874792) (lf 5302181895) (lf 5302181895)) (node (lf 7449944167) (lf 9127485448) (lf 7449944167) (lf 7449944167)) (node (lf 3326245) (lf 97867675353126) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3457393) (lf 134153170223166) (lf 13745036271623)) (node (lf 97318121824421) (lf 819754097892048912) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192783) (lf 139654889570430) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523751535) (lf 8560226073697495678984) (lf 8523751535) (lf 8523751535))) (node (node (lf 113809185431687) (lf 1116999920173121560) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369155862660448272) (lf 9150341748868272947224) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1777815) (lf 9150539923744552026166) (lf 1777815) (lf 1777815)) (node (lf 134706483601589) (lf 130851414065166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 117110136316053) (lf 123157383241824) (lf 117110136316053) (lf 117110136316053)) (node (lf 1007679) (lf 9372026936926361485336) (lf 1007679) (lf 1007679)) (node (lf 1585320401457348696) (lf 1144037459110920264) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548161054703836) (lf 1071971071261786192) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 123705863905425) (lf 954875284275494988) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135754527523827993837576) (lf 1144052855092527144) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642281) (lf 14161330214) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326265) (lf 96768432144426) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 8781451916583824146480) (lf 1106053)) (node (lf 125906229469349) (lf 1117015863829921888) (lf 125906229469349) (lf 125906229469349)) (node (lf 59928551661581) (lf 138550680322102) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742763) (lf 6124958618387998687240) (lf 7315742763) (lf 7315742763))) (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 128654337392778) (lf 954868683783176208) (lf 128654337392778) (lf 128654337392778)) (node (lf 123709085556881) (lf 136351522422856) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 6567806579146423091212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605734408) (lf 12081004707) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133602945179827) (lf 1080962876816883736) (lf 133602945179827) (lf 133602945179827)) (node (lf 16711885013) (lf 139650862661704) (lf 16711885013) (lf 16711885013)) (node (lf 16712130803) (lf 7674728321559367811092) (lf 16712130803) (lf 16712130803))) (node (node (lf 1499287) (lf 1080963973643788342) (lf 1499287) (lf 1499287)) (node (lf 106115624206496) (lf 1116991674909655080) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990887) (lf 8855446074954330406990) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 97867541135396) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 936846584397103154) (lf 1409359877)) (node (lf 819747502366670982) (lf 7526956208386795044880) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8707854109071898132620) (lf 136350985551944) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1639371844329750604) (lf 1071944681372106760) (lf 1639371844329750604) (lf 1639371844329750604))) (node (node (lf 13624500363) (lf 107215269789712) (lf 13624500363) (lf 13624500363)) (node (lf 3288686631) (lf 8855355968876922372112) (lf 3288686631) (lf 3288686631)) (node (lf 1744981) (lf 138553498959968) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 130851279847436) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 97317584773257) (lf 123156845821987) (lf 97317584773257) (lf 97317584773257)) (node (lf 1499191) (lf 1080969473886650392) (lf 1499191) (lf 1499191)) (node (lf 1810587) (lf 1117009268706312276) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 1071947981517602854) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 119307817394313) (lf 123158187999267) (lf 119307817394313) (lf 119307817394313)) (node (lf 97926681115943859833552900) (lf 1008911880922333224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 1135043460572577888) (lf 7852564549) (lf 7852564549)) (node (lf 3408153) (lf 6567833615037838524454) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 15972810808) (lf 2617319431)) (node (lf 31339370061861) (lf 9371702673355143708688) (lf 31339370061861) (lf 31339370061861)) (node (lf 936862535504150670) (lf 1117009267364134996) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 130307497500845) (lf 7674638242969750470664) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891648401546) (lf 107214464548888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228177935) (lf 9372026932528314974224) (lf 4228177935) (lf 4228177935)) (node (lf 974937) (lf 1144019870683217974) (lf 974937) (lf 974937)) (node (lf 16846315699) (lf 8781451897892126474254) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 107214598996022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107986125593821334) (lf 9371873814539030609944) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 1080976068271767624) (lf 15101305037) (lf 15101305037)) (node (lf 17114833147) (lf 11946688562) (lf 17114833147) (lf 17114833147))) (node (node (lf 87971266216078) (lf 139650862964862) (lf 87971266216078) (lf 87971266216078)) (node (lf 13893165191) (lf 8855392010868080934952) (lf 13893165191) (lf 13893165191)) (node (lf 15638257863) (lf 950350790772703252) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 11140530214) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133315338245) (lf 3195253) (lf 129755526299716) (lf 40133315338245)) (node (lf 128104447402121) (lf 1008905282241953808) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 1080963978207559734) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438291535) (lf 127552476479496) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927820697673220230) (lf 94569275613224) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 106114751766673) (lf 819749700382408728) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023623) (lf 9150593966940080570422) (lf 2023623) (lf 2023623)) (node (lf 136905641205973) (lf 882793497827508244) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 954862087250813074) (lf 136351522775160) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228276267) (lf 98967590600744) (lf 4228276267) (lf 4228276267)) (node (lf 123709890896033) (lf 1144050653250650184) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902398014) (lf 15839002732) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 138552156905548) (lf 303139) (lf 303139)) (node (lf 5302231115) (lf 112162267037772) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 950367285460631602) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 8560090984400371990570) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1071953475719856176) (lf 1597573)) (node (lf 8412490009117514285188) (lf 1144037463741677664) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100344827939109294114947084) (lf 113262583971918) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846266603) (lf 639585917635510280) (lf 16846266603) (lf 16846266603))) (node (node (lf 756688309946753156) (lf 3539327) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 95119232770189) (lf 138551351181328) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322190992) (lf 138552156782668) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129722695761) (lf 7010564465713276665868) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88520417992841) (lf 107214598930486) (lf 88520417992841) (lf 88520417992841)) (node (lf 1089970077883973778) (lf 864791194214252568) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 16711884953) (lf 1080976073640771660) (lf 16711884953) (lf 16711884953)) (node (lf 17114783987) (lf 114359142055956) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 1144021519950659638) (lf 31337759301653) (lf 31337759301653)) (node (lf 565315) (lf 819747495990444072) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 9150593983432754987092) (lf 1925315) (lf 1925315)) (node (lf 3211529) (lf 11006312484) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8707718984583891894322) (lf 2483200005)) (node (lf 1035927981061849222) (lf 9150269686876188377104) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523139599) (lf 1008918478260535372) (lf 44535523139599) (lf 44535523139599)) (node (lf 132507057873069) (lf 6493992579054663139336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5167489035) (lf 954852740864573456) (lf 5167489035) (lf 5167489035)) (node (lf 4228259879) (lf 9371873810140984098832) (lf 4228259879) (lf 4228259879)) (node (lf 102762974726248130400632852) (lf 1144046258828066928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132506789224625) (lf 765699907113009166) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6493974569610265067656) (lf 131954482970736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 65424767508519) (lf 954846689523990552) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 1117015865776078944) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 855777398426681386) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 972861642219094152) (lf 131954281152547) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 954875284410613892) (lf 1144019869743693864) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15638241477) (lf 9372063014101892137072) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 8560081975002093977638) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11208302727) (lf 3178861) (lf 8560226103384309628990) (lf 11208302727)) (node (lf 57728185999397) (lf 94567664254992) (lf 57728185999397) (lf 57728185999397)) (node (lf 1712209) (lf 1117015864433901664) (lf 1712209) (lf 1712209)) (node (lf 8855504637150434525356) (lf 936823494652919816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 43431850270731) (lf 105563317362712) (lf 43431850270731) (lf 43431850270731)) (node (lf 11142328850567661961230) (lf 774711505085333528) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 679959) (lf 7822338321638029361206) (lf 679959) (lf 679959)) (node (lf 66528306045013) (lf 9529917454) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1677893637) (lf 13087801524) (lf 1677893637) (lf 1677893637)) (node (lf 66524279136297) (lf 1135023664531144728) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 1008922871206674504) (lf 16980353229) (lf 16980353229)) (node (lf 17114816747) (lf 129753110380600) (lf 17114816747) (lf 17114816747))) (node (node (lf 104463940632718) (lf 116561319460936) (lf 104463940632718) (lf 104463940632718)) (node (lf 40136939708425) (lf 9150593959243499175976) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 14161182740) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 8560226090190170095654) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926016521) (lf 3375481) (lf 9003056057440805912656) (lf 40134926016521)) (node (lf 128104984289417) (lf 1144013271063314448) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843418129) (lf 12886376520) (lf 62127843418129) (lf 62127843418129)) (node (lf 140203907735783) (lf 7674485122781442850828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 44531361898509) (lf 878301994170105896) (lf 44531361898509) (lf 44531361898509)) (node (lf 132504104607913) (lf 927836091439497240) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 1135039059707428918) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 10738630676) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910035) (lf 139650057658494) (lf 1677910035) (lf 1677910035)) (node (lf 8523341879) (lf 918828893258481704) (lf 8523341879) (lf 8523341879)) (node (lf 123709823844512) (lf 8855365009061525962828) (lf 123709823844512) (lf 123709823844512)) (node (lf 140204578889967) (lf 6567788577942053109796) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1368227) (lf 1117005970372755534) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 131953476337776) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388457) (lf 13959323728) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293509) (lf 855777391849963562) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 8560226095687728234544) (lf 1597575)) (node (lf 3691323431) (lf 1144046259834699888) (lf 3691323431) (lf 3691323431)) (node (lf 112713566560397) (lf 136352328155256) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943819) (lf 78074452492296) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 94567663951888) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 954842291477479440) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898653840) (lf 1144027567130394702) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 111225344864161882050265136) (lf 8560145011103226118156) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 114909770817679) (lf 13087801516) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322573461) (lf 9150404799263056248856) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 954876383585796174) (lf 1007709) (lf 1007709)) (node (lf 16577781943) (lf 747687708834709540) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330573011789929414664) (lf 112163071557667) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1663171) (lf 8855256902879259574312) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1135039061720694868) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 127554355527716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 127555295051826) (lf 11074084997)) (node (lf 22542605918217) (lf 6715371526736136437776) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929432590) (lf 1144026467081896012) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091621) (lf 6494001586253917896712) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 95117487743115) (lf 1116999919636250640) (lf 95117487743115) (lf 95117487743115)) (node (lf 7449600049) (lf 1135023663994273808) (lf 7449600049) (lf 7449600049)) (node (lf 134704470204565) (lf 105565330669622) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 10738581518) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7674638256168252850312) (lf 16912842915) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 93696104703966975552176150) (lf 138548666236952) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1810525) (lf 138554572800112) (lf 1810525) (lf 1810525)) (node (lf 136905708339416) (lf 96767761121328) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 1269899) (lf 136352327729187) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 138549739978792) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 950356287525617672) (lf 15906676901) (lf 15906676901)) (node (lf 3522845) (lf 7010564480006927826982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 8781695118660283990078) (lf 11208417415)) (node (lf 57727649128457) (lf 1080958478233501712) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523155985) (lf 138554572636272) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584211051) (lf 8560145008904202862600) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 927848735823216664) (lf 5301723143) (lf 5301723143)) (node (lf 3288670225) (lf 756688305114120216) (lf 3288670225) (lf 3288670225)) (node (lf 103367511432038938879508502) (lf 8855364996966898057270) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905641320661) (lf 8781587005880947834894) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 117108257235091) (lf 112163273736268) (lf 117108257235091) (lf 117108257235091)) (node (lf 1405189058262908968) (lf 1135030261601009688) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1040479) (lf 1144030862041055304) (lf 1040479) (lf 1040479)) (node (lf 1139548161054703836) (lf 12751994942) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12953329809) (lf 16913031240) (lf 12953329809) (lf 12953329809)) (node (lf 57729259970569) (lf 1135039058767904808) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 10738196536) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178809) (lf 130853024677926) (lf 3178809) (lf 3178809)))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 130857453863016) (lf 84122371432583)) (node (lf 1044928033423917192) (lf 8264961079325340647440) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192721) (lf 123158188687456) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773452495) (lf 7674512144379207122956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 26939175837705) (lf 107213658587176) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080961228892078224) (lf 1116987275789402136) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 5973385241) (lf 1144052856032051254) (lf 5973385241) (lf 5973385241)) (node (lf 9298276040563618513076) (lf 93468420816916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10256632912558071889926) (lf 107215270101046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 140200686117047) (lf 1116987276863143976) (lf 140200686117047) (lf 140200686117047)) (node (lf 876579) (lf 1135023668020805708) (lf 876579) (lf 876579)) (node (lf 140204511707326) (lf 91270471270436) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1315073083908046852) (lf 1080980471888609364) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13893197963) (lf 105565331488822) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579048063144) (lf 5239505895649074839560) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3408201) (lf 107763548586026) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 130853293113386) (lf 155659)) (node (lf 95119098552453) (lf 1144030866671910996) (lf 95119098552453) (lf 95119098552453)) (node (lf 59928820162629) (lf 1008906383632629814) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227))) (node (node (lf 92919001325701) (lf 3416479) (lf 92919001325701) (lf 92919001325701)) (node (lf 94569476931722) (lf 105562780532752) (lf 94569476931722) (lf 94569476931722)) (node (lf 123709085573265) (lf 116560312827976) (lf 123709085573265) (lf 123709085573265)) (node (lf 1144046262788341966) (lf 747674507715854348) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 82209907429028706310520840) (lf 1116999921246863400) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7717969971) (lf 98966247637016) (lf 7717969971) (lf 7717969971)) (node (lf 5973286937) (lf 131954281152584) (lf 5973286937) (lf 5973286937)) (node (lf 8121147495) (lf 936830091722686484) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237139) (lf 1008913531129298998) (lf 1237139) (lf 1237139)) (node (lf 106115624206496) (lf 98967321378856) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876163) (lf 9372062994310682837068) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 8560081973902582349860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1597587) (lf 3539285) (lf 8781695110963702595632) (lf 1597587)) (node (lf 127005875314855) (lf 774702708455309328) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898132676) (lf 116559775957064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 87970057486344) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693907596) (lf 1143993478645612560) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728707) (lf 1144030865665278036) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 114358605185036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 97317584773261) (lf 112163273670732) (lf 97317584773261) (lf 97317584773261)) (node (lf 1098977826827436180) (lf 927847086555775000) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 1144027567935701070) (lf 1810643) (lf 1810643)) (node (lf 66528306077753) (lf 792724804620124198) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88520954929289) (lf 116561118781524) (lf 88520954929289) (lf 88520954929289)) (node (lf 55531042054213) (lf 918839888374759464) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 9150666047623862812768) (lf 7047258181) (lf 7047258181)) (node (lf 3358995) (lf 7010528451209908797478) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 1044949469739221048) (lf 11074183301)) (node (lf 31338833174537) (lf 8855193839290336739344) (lf 31338833174537) (lf 31338833174537)) (node (lf 131405532717199) (lf 1144027566593523790) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057627309) (lf 7674611221371986198536) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835717) (lf 94568939978776) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228210703) (lf 9371954874934276915216) (lf 4228210703) (lf 4228210703)) (node (lf 9003002017000365523092) (lf 1080969475899916342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16846332147) (lf 7010555459613533536270) (lf 16846332147) (lf 16846332147))) (node (node (lf 10403094675) (lf 139649520484419) (lf 10403094675) (lf 10403094675)) (node (lf 855784546461073558) (lf 1135019266484568088) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761941) (lf 927853678659469384) (lf 761941) (lf 761941)) (node (lf 1040507) (lf 11812470832) (lf 1040507) (lf 1040507))) (node (node (lf 12819112087) (lf 16913006755) (lf 12819112087) (lf 12819112087)) (node (lf 6912794631) (lf 8855364989270316662824) (lf 6912794631) (lf 6912794631)) (node (lf 7047274535) (lf 950357387305697292) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 855775192826708006) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338247) (lf 3482023) (lf 8560226106682844512324) (lf 40133315338247)) (node (lf 128104447402149) (lf 105565197041680) (lf 128104447402149) (lf 128104447402149)) (node (lf 53331750412305) (lf 105565331554358) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 9002947931467330224136) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892722831) (lf 138549405089816) (lf 13892722831) (lf 13892722831)) (node (lf 106114751766697) (lf 1134999475274973208) (lf 106114751766697) (lf 106114751766697)) (node (lf 1728711) (lf 1135023666544410678) (lf 1728711) (lf 1728711)) (node (lf 139104933028069) (lf 747685509006147604) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 117110136283269) (lf 123158390014048) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1135043455740739608) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1117024657037197384) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104597410012) (lf 13959954512) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 123708011454617) (lf 1008918479804039244) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754527527676485877768) (lf 100067639132214) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129453998121) (lf 14161362986) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359035) (lf 801734195918815274) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 855780690384846896) (lf 1138821)) (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947140) (lf 1144014372453990454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960523) (lf 6272532570977943535624) (lf 7449960523) (lf 7449960523))) (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318390292645) (lf 1008911879311720464) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579089) (lf 16912908360) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856946257) (lf 7674638245168773726220) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 79724190736521) (lf 13087703212) (lf 79724190736521) (lf 79724190736521)) (node (lf 819754100241744018) (lf 1116991673835913240) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14564368537) (lf 927853686309896268) (lf 14564368537) (lf 14564368537)) (node (lf 17114800375) (lf 107762072190996) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 12282159239) (lf 12282159239)) (node (lf 106115624206496) (lf 138550546071592) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892547) (lf 1135030265224888398) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 855774093315080228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 11945836594) (lf 4630585349)) (node (lf 1035927981128999074) (lf 7822104113566684741648) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8707854107422429315212) (lf 16912842824) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1639370194860933196) (lf 1098966279136378888) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 7453250302387237781643) (lf 107212047974416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4228259883) (lf 9371864802941729341456) (lf 4228259883) (lf 4228259883)) (node (lf 64327135043605) (lf 1144037462735044704) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507191877809) (lf 7674512145478718750734) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 114909770817673) (lf 123156846370912) (lf 114909770817673) (lf 114909770817673)) (node (lf 31339772796967) (lf 1116998270905679896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1728715) (lf 138552693751892) (lf 1728715) (lf 1728715)) (node (lf 113643491687329514818043960) (lf 11141382182) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 720660063086346376) (lf 123158188548192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 125908377247941) (lf 1080969474960392232) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 9372063005305799114848) (lf 6778560549) (lf 6778560549)) (node (lf 3424537) (lf 792724797640802342) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 7674728344649111994430) (lf 4764803079)) (node (lf 26940786647049) (lf 98967590404112) (lf 26940786647049) (lf 26940786647049)) (node (lf 1071971074416656526) (lf 138552693588052) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 139104127393965) (lf 8560081958509419560968) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 918828891648401540) (lf 878301993096364056) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449403407) (lf 1135043455203868688) (lf 7449403407) (lf 7449403407)) (node (lf 729111) (lf 1008906378532159542) (lf 729111) (lf 729111)) (node (lf 9224480056519836713138) (lf 97866064740366) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 12886376483) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 8265096191712208519192) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980386013) (lf 954876376337989704) (lf 16980386013) (lf 16980386013)) (node (lf 16980599027) (lf 104464342564920) (lf 16980599027) (lf 16980599027))) (node (node (lf 104464343318678) (lf 139651064529022) (lf 104464343318678) (lf 104464343318678)) (node (lf 15503777927) (lf 1135023665604886568) (lf 15503777927) (lf 15503777927)) (node (lf 15638257831) (lf 950357387842568212) (lf 15638257831) (lf 15638257831)) (node (lf 3457327) (lf 7674701309857208188966) (lf 3457327) (lf 3457327)))) (node (node (node (lf 40133852209157) (lf 3309941) (lf 130855037943876) (lf 40133852209157)) (node (lf 97318121808009) (lf 1080962876280012816) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388905489) (lf 1116992775226589238) (lf 44535388905489) (lf 44535388905489)) (node (lf 8523735119) (lf 130851011411976) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 107213927809064) (lf 1187857) (lf 1187857)) (node (lf 132504104607917) (lf 105564660236312) (lf 132504104607917) (lf 132504104607917)) (node (lf 1630359) (lf 1135030263614275638) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 1044923084413141012) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 954862087049461892) (lf 136352529547384) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1414197357364789290) (lf 819749701456150568) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 123709622460577) (lf 139654889193544) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544365527102) (lf 15973220462) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 1144026468625399884) (lf 319523) (lf 319523)) (node (lf 7181279307) (lf 113261778665550) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404841) (lf 116011630624824) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 8707664936990316838954) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 11811618864) (lf 1138823)) (node (lf 8412526037914533249156) (lf 1117024662070427760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100344827939109294114897932) (lf 116561118855252) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 7010402333927667777544) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 13087801379) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 1144019868133081104) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080978823360118928) (lf 1144026467618766924) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 62129722499121) (lf 936825693676175372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 97316511015049) (lf 12886310947) (lf 97316511015049) (lf 97316511015049)) (node (lf 1089971177395601554) (lf 7822239225953552613400) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1117015867454554264) (lf 1117004870659801164) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 16577880247) (lf 127553281785876) (lf 16577880247) (lf 16577880247))) (node (node (lf 31337759301641) (lf 12885491747) (lf 31337759301641) (lf 31337759301641)) (node (lf 614467) (lf 7527091329569755938856) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1135030265627541588) (lf 1925283) (lf 1925283)) (node (lf 3293449) (lf 104464611000356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 8781505960878864318514) (lf 4630814725)) (node (lf 1384489) (lf 1134990678644949008) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929465414) (lf 1080976072298594380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 738665109437841416) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1140957189) (lf 954870333050617872) (lf 1140957189) (lf 1140957189)) (node (lf 3288653839) (lf 8265096187314162008080) (lf 3288653839) (lf 3288653839)) (node (lf 102762974708232082422267924) (lf 138555109572728) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1085498367919587536) (lf 792721504877281294) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7674566190327676371080) (lf 136350985551907) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 93694038668630720082395158) (lf 1008889885857742872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1663131) (lf 138553499058272) (lf 1663131) (lf 1663131)) (node (lf 136905708437736) (lf 1071950180540858410) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 972865490711134344) (lf 131954281570416) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1026932878448541828) (lf 954855485617012776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15638241445) (lf 1144052859924365424) (lf 15638241445) (lf 15638241445)) (node (lf 3375389) (lf 8781442903887011250214) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3195245) (lf 8707800055974254477374) (lf 13355786375)) (node (lf 57727112224777) (lf 927836090902626320) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 138553498894432) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 1044909887320424456) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973575) (lf 107215269855256) (lf 1140973575) (lf 1140973575)) (node (lf 11142328850567661928462) (lf 810740302104297496) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 974919) (lf 8855355989767643299894) (lf 974919) (lf 974919)) (node (lf 1675405039932162148) (lf 7674728318260832927758) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5704458261) (lf 12080930888) (lf 5704458261) (lf 5704458261)) (node (lf 66524279136281) (lf 9371900836136794882072) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232471756) (lf 1080980466318344264) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1144052860663513322) (lf 130852622024760) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10805780625) (lf 123158389325896) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 1135030262674751528) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 93469226459178) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 114360350015526) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 127557308317776) (lf 40134926082057)) (node (lf 792726454291169416) (lf 864791193677381648) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192777) (lf 112163072409676) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192058063) (lf 78074720927756) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 26939175854089) (lf 105564390883363) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030800529) (lf 954857689203769368) (lf 132503030800529) (lf 132503030800529)) (node (lf 6510288981) (lf 9372026953419035902006) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 7674584206371291693076) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1677910023) (lf 139651064430718) (lf 1677910023) (lf 1677910023)) (node (lf 1040447) (lf 954857690277511208) (lf 1040447) (lf 1040447)) (node (lf 123709823778976) (lf 8265096220299510841420) (lf 123709823778976) (lf 123709823778976)) (node (lf 140204578824383) (lf 747687701855387684) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1400995) (lf 138552291123278) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 136351522848888) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899561) (lf 1071984262045827155) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 1071950177184972842) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 8707800048277673082928) (lf 1204363)) (node (lf 3691307015) (lf 138555109695608) (lf 3691307015) (lf 3691307015)) (node (lf 130306155323589) (lf 16913006764) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 81372987424776) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 94568939913232) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 1008885487811231760) (lf 130303739076749) (lf 130303739076749)) (node (lf 696403) (lf 1008922876843917396) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 104463000387596) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114910844559503) (lf 11543314467) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702322458773) (lf 1135007171856482328) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 1008919579114340430) (lf 680011) (lf 680011)) (node (lf 9372063017957968363702) (lf 90170691354660) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10330573028832560988180) (lf 112163072270412) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1613893) (lf 9150404808059149271080) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 9372026969911710318676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 129753378816036) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 134152364916786) (lf 13221568645)) (node (lf 57727112241189) (lf 864783497095872528) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644899552838074382) (lf 1008919577772163150) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057823949) (lf 747672308692598792) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 112711552835723) (lf 138551552507920) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449485327) (lf 9371900831738748370960) (lf 7449485327) (lf 7449485327)) (node (lf 9003002018649834406084) (lf 918839889314283574) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 90169483231246) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7674638256168252833928) (lf 16912842819) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 93696104730989123407757334) (lf 1143997876692123672) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1144046259633373296) (lf 6510321749) (lf 6510321749)) (node (lf 136905574121688) (lf 936845490254381104) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 172045) (lf 136352328081528) (lf 172045) (lf 172045)) (node (lf 5302198343) (lf 1144006672785145896) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 74772361183240) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 7674647266661679644710) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 127556100358206) (lf 13356032135)) (node (lf 57728185999369) (lf 1116987275252531216) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1144046258291196016) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826572574823) (lf 104462731952136) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9731956875) (lf 954870333587488792) (lf 9731956875) (lf 9731956875)) (node (lf 7583703081) (lf 7822176175558769311768) (lf 7583703081) (lf 7583703081)) (node (lf 1777875) (lf 1135020368009478198) (lf 1777875) (lf 1777875)) (node (lf 136905641320629) (lf 114358739402766) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 117110136283283) (lf 113261778591822) (lf 117110136283283) (lf 117110136283283)) (node (lf 1405189058262908952) (lf 9371954879332323426328) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 1080987063388209224) (lf 1843297) (lf 1843297)) (node (lf 139105000128748) (lf 1071964474192019524) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 15100813457) (lf 139651063988296) (lf 15100813457) (lf 15100813457)) (node (lf 57729796874249) (lf 9372026945722454507560) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755017) (lf 1310803) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211577) (lf 6567833617236861780010) (lf 3211577) (lf 3211577)))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 130857722298476) (lf 92918464454791)) (node (lf 1044931881915957384) (lf 8855256889685120040976) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 123709085573325) (lf 131954281709680) (lf 123709085573325) (lf 123709085573325)) (node (lf 9372026984762366017742) (lf 882793497290637324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 44531361882121) (lf 918841537642201128) (lf 44531361882121) (lf 44531361882121)) (node (lf 1080969475564863632) (lf 138550009069592) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6510288969) (lf 112163071557704) (lf 6510288969) (lf 6510288969)) (node (lf 9150688575524852891828) (lf 7674638249566820237332) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10268893331) (lf 918841538581725238) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 138550009200680) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 9371900864724097204300) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204243271870) (lf 6567806592340562624548) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1315106069458231330) (lf 1117009268907638868) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 8634004080183119200394) (lf 100067101442102) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461608) (lf 720652915320127496) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3424585) (lf 114360618450986) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 286731) (lf 3293515) (lf 7010564485504485965872) (lf 286731)) (node (lf 125905692598437) (lf 1080987066810892384) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535388872717) (lf 1080963977670688822) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 76974940848136) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001391241) (lf 3359103) (lf 92919001391241) (lf 92919001391241)) (node (lf 128654404575394) (lf 918839886764146704) (lf 128654404575394) (lf 128654404575394)) (node (lf 132505178595473) (lf 123157382692936) (lf 132505178595473) (lf 132505178595473)) (node (lf 1144045712696983758) (lf 7674593209172499939340) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10035389090457605750796) (lf 138551552704552) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920813158002606098) (lf 954862087250280472) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8120901657) (lf 136352327729224) (lf 8120901657) (lf 8120901657)) (node (lf 8121147447) (lf 8781505944386189901844) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 1080963973643681827) (lf 12282159251) (lf 12282159251)) (node (lf 12953567408) (lf 1008905283852566568) (lf 12953567408) (lf 12953567408)) (node (lf 1876131) (lf 8855392031758801862734) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 96768029491236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 8781713125362212110384) (lf 7158066364012550996100)) (node (lf 127004935774343) (lf 6715299469142098378768) (lf 127004935774343) (lf 127004935774343)) (node (lf 8117504253868195217548) (lf 123156845822024) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1639371844329750628) (lf 855771899257929736) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 13624270987) (lf 13624270987)) (node (lf 1062944631225090188) (lf 7600977371862391160848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1990867) (lf 1080987067951743072) (lf 1990867) (lf 1990867)) (node (lf 132507192107185) (lf 127552744914956) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 114909770817677) (lf 116559776604244) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098977826827436180) (lf 954868684320047128) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 1008922877649223764) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 91270202982438) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88520954912905) (lf 116561118134339) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734143692805) (lf 927847087629516840) (lf 46734143692805) (lf 46734143692805)) (node (lf 7315693637) (lf 1135039062526001248) (lf 7315693637) (lf 7315693637)) (node (lf 3293463) (lf 8781415882289246978086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13959299128) (lf 13221666949)) (node (lf 57728185999399) (lf 9150341744470226436112) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532684431) (lf 1008922876307046484) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590605) (lf 792708304966385672) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 774698310208405636) (lf 107213927677976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449600043) (lf 9150666003643397701648) (lf 7449600043) (lf 7449600043)) (node (lf 778329) (lf 1116998272918945846) (lf 778329) (lf 778329)) (node (lf 16443662515) (lf 7674638246268285353998) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013707411) (lf 139651064365182) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 9371864807339775852568) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761933) (lf 954875276826345544) (lf 761933) (lf 761933)) (node (lf 1007731) (lf 855781796473192498) (lf 1007731) (lf 1007731))) (node (node (lf 12819112079) (lf 16913006659) (lf 12819112079) (lf 12819112079)) (node (lf 98531217785703672605851654) (lf 1135020367069954088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 882782498349154316) (lf 16040927463) (lf 16040927463)) (node (lf 3424553) (lf 936839987327336486) (lf 3424553) (lf 3424553)))) (node (node (node (lf 40133852209159) (lf 3506545) (lf 114362363281476) (lf 40133852209159)) (node (lf 97318121824393) (lf 98965710766096) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843434513) (lf 954863188640956470) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438324303) (lf 114358336749576) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892706443) (lf 138551552573464) (lf 13892706443) (lf 13892706443)) (node (lf 97318390276241) (lf 9371702677753190219800) (lf 97318390276241) (lf 97318390276241)) (node (lf 2023635) (lf 9371900852629469298742) (lf 2023635) (lf 2023635)) (node (lf 139104933028053) (lf 801728704534691860) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 810731505810817156) (lf 131953476264048) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1007667) (lf 9372062965723380514840) (lf 1007667) (lf 1007667)) (node (lf 1585320401457315920) (lf 138554572144712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 1071984265401319528) (lf 2089087) (lf 2089087))) (node (node (lf 123708011454609) (lf 1080976073842098252) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485861384) (lf 12886376620) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 936845485086998576) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391803) (lf 7010564482205951082538) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3457357) (lf 936845484885475376) (lf 1204357)) (node (lf 125906229502117) (lf 138553498820704) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344237589254090412032012) (lf 12886310984) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960491) (lf 6493893499862860808200) (lf 7449960491) (lf 7449960491))) (node (node (lf 756688309476966532) (lf 3473791) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318390292621) (lf 1080969473349779472) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353681) (lf 139650057355336) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856946225) (lf 8560081960708442816524) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 88520417992845) (lf 100067101294627) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089971177462849698) (lf 138550545940504) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16711950553) (lf 954875284074168396) (lf 16711950553) (lf 16711950553)) (node (lf 16712130791) (lf 8560226080294565445652) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253401) (lf 1116999922186387510) (lf 1253401) (lf 1253401)) (node (lf 12953452704) (lf 1144013272673927208) (lf 12953452704) (lf 12953452704)) (node (lf 1892515) (lf 9372062995410194464846) (lf 1892515) (lf 1892515)) (node (lf 3514795) (lf 936838887815708708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 7674701316454277955634) (lf 2483134469)) (node (lf 1035920284480454790) (lf 8264825971336519286800) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898083468) (lf 139649520484424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1639371844329701452) (lf 10738532360) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 1155085) (lf 918841536031588368) (lf 1155085) (lf 1155085)) (node (lf 3288686607) (lf 7822347307946563190800) (lf 3288686607) (lf 3288686607)) (node (lf 102762974726248130400632900) (lf 1117024661063794800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057856689) (lf 81373390077966) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 114910844559497) (lf 123156845822019) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424767508531) (lf 138551351246872) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056403) (lf 1144030866470584404) (lf 2056403) (lf 2056403)) (node (lf 13872496543862660726840) (lf 792727003643379754) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 7969714099905612644488) (lf 123158187999299) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 117111747289221) (lf 1116998271979421736) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 1144052858850623584) (lf 15906709733) (lf 15906709733)) (node (lf 3473689) (lf 7010555472807673069606) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 8560172060188781084734) (lf 9597689991)) (node (lf 57727649128485) (lf 819749699845537808) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071971074416623758) (lf 1144030865128407124) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9298240007368016167116) (lf 96766150443016) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1171471) (lf 105563317100568) (lf 1171471) (lf 1171471)) (node (lf 7449600015) (lf 9372062961325334003728) (lf 7449600015) (lf 7449600015)) (node (lf 680007) (lf 1080963973643829302) (lf 680007) (lf 680007)) (node (lf 2007157) (lf 936826793187803150) (lf 2007157) (lf 2007157))) (node (node (lf 1677893651) (lf 12886376611) (lf 1677893651) (lf 1677893651)) (node (lf 9076653868811560468630) (lf 8855392002071987912728) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1008919572671742024) (lf 14832804045) (lf 14832804045)) (node (lf 16980599019) (lf 107762877497400) (lf 16980599019) (lf 16980599019))) (node (node (lf 104464343318670) (lf 112163272884296) (lf 104464343318670) (lf 104464343318670)) (node (lf 1035941177349128326) (lf 9371900844932887904296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577847527) (lf 950367283447365652) (lf 16577847527) (lf 16577847527)) (node (lf 3244337) (lf 8781505954281794551846) (lf 3244337) (lf 3244337)))) (node (node (node (lf 22541666230281) (lf 3342709) (lf 8707908152260916215888) (lf 22541666230281)) (node (lf 128104984289445) (lf 1116991673299042320) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192781) (lf 138550680387638) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 134149546344456) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9346855575561) (lf 98967322124328) (lf 9346855575561) (lf 9346855575561)) (node (lf 132503030833297) (lf 94568201125912) (lf 132503030833297) (lf 132503030833297)) (node (lf 2023575) (lf 9371954895824997842998) (lf 2023575) (lf 2023575)) (node (lf 136905641074869) (lf 1071944682177413140) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 954862087250813060) (lf 16912908451) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 105564660367400) (lf 1564735) (lf 1564735)) (node (lf 123709823844560) (lf 7822347340931912024140) (lf 123709823844560) (lf 123709823844560)) (node (lf 14093884494345342271550) (lf 16375873652) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 5167996939) (lf 116560313548884) (lf 5167996939) (lf 5167996939)) (node (lf 136904835915945) (lf 14161576004) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195205) (lf 8781451913285289263146) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8781505959779352690736) (lf 1204359)) (node (lf 8412526040113556504708) (lf 138554572824688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323595) (lf 123158188621920) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 7674485120582419595272) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 878285499884830736) (lf 1006739467) (lf 1006739467)) (node (lf 97318390243469) (lf 918813493921644560) (lf 97318390243469) (lf 97318390243469)) (node (lf 8855446076609906966672) (lf 1008919578309034062) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 13577312605488510992464) (lf 1044912086343680012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697059465) (lf 12886311075) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 8264961083723387158552) (lf 99517816152213) (lf 99517816152213)) (node (lf 778333) (lf 138552156880972) (lf 778333) (lf 778333)) (node (lf 17114783975) (lf 129752305074196) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759285257) (lf 12886237256) (lf 31337759285257) (lf 31337759285257)) (node (lf 1614019) (lf 7822239234749645635624) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 9371954912317672259668) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 8560226089090658467876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 104465550524466) (lf 9463472261)) (node (lf 26940786663461) (lf 9371630615761105649680) (lf 26940786663461) (lf 26940786663461)) (node (lf 100948774286038799349235726) (lf 1117004869317623884) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 8560027915313891016712) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5167521805) (lf 1008913528579162128) (lf 5167521805) (lf 5167521805)) (node (lf 7449485351) (lf 8855391997673941401616) (lf 7449485351) (lf 7449485351)) (node (lf 134704738771141) (lf 1144050656874578040) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367919587504) (lf 936836692953399310) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7674638247921714299016) (lf 136352529481848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 93696104730989123407855654) (lf 1080947480969412632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056347) (lf 1144037463540351072) (lf 2056347) (lf 2056347)) (node (lf 136905708437720) (lf 11409817642) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 972865490711117960) (lf 131954281152579) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1026937276495052932) (lf 1080956277062434856) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 1144052860461236344) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 96768163708966) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 8781587032269226901566) (lf 11208351879)) (node (lf 31339370061833) (lf 954857688666898448) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750412365) (lf 1144037462198173792) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9127264264) (lf 1957999) (lf 1957999))) (node (node (lf 43431850270727) (lf 107212584845336) (lf 43431850270727) (lf 43431850270727)) (node (lf 11142328850567259275278) (lf 6715371531134182948888) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 581655) (lf 1135019268497834038) (lf 581655) (lf 581655)) (node (lf 1675403390463279188) (lf 8781532962685419290638) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 5704425477) (lf 13087703112) (lf 5704425477) (lf 5704425477)) (node (lf 66524279021593) (lf 8855446045267516456984) (lf 66524279021593) (lf 66524279021593)) (node (lf 794719) (lf 1117009263874179144) (lf 794719) (lf 794719)) (node (lf 139105067245805) (lf 1310776) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12953329817) (lf 131954482479176) (lf 12953329817) (lf 12953329817)) (node (lf 57729796874309) (lf 9371954888128416448552) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 116010289201200) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 127554489745446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 79791760605864921497911300) (lf 3424633) (lf 129756331606096) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 819734301850910736) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750363153) (lf 113262584037454) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735759) (lf 720657313635139596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44531361898505) (lf 105564391890984) (lf 44531361898505) (lf 44531361898505)) (node (lf 132504104607889) (lf 1008900884732313624) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973385289) (lf 1135043457754005558) (lf 5973385289) (lf 5973385289)) (node (lf 134705544077493) (lf 91269397528596) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 3691192343) (lf 105565330522147) (lf 3691192343) (lf 3691192343)) (node (lf 8523341879) (lf 1008900885806055464) (lf 8523341879) (lf 8523341879)) (node (lf 123709555343520) (lf 8855392030659290234956) (lf 123709555343520) (lf 123709555343520)) (node (lf 140204511772910) (lf 7674593222366639472676) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 1466531) (lf 1144027568137027662) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 16912908460) (lf 15772262603) (lf 15772262603)) (node (lf 136905372803241) (lf 15839420524) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 8560145027595900534826) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 8781587024572645507120) (lf 1335435)) (node (lf 6912663591) (lf 1144050657881211000) (lf 6912663591) (lf 6912663591)) (node (lf 114912724033677) (lf 139650863038590) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846250155) (lf 765699906710355976) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476770955) (lf 107213927612432) (lf 11476770955) (lf 11476770955)) (node (lf 792728653582860428) (lf 1080943082922901520) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 942163) (lf 1080980470881976404) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 7674728317161321299980) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88520417976457) (lf 11544059976) (lf 88520417976457) (lf 88520417976457)) (node (lf 99517749035156) (lf 9371765728147973521432) (lf 99517749035156) (lf 99517749035156)) (node (lf 1007699) (lf 1080977173152399438) (lf 1007699) (lf 1007699)) (node (lf 2039929) (lf 1044925284241702948) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252196339615170568) (lf 112163273834572) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734412161093) (lf 1135007172930224168) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1135043459767271508) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 130852890460196) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 936853181466918968) (lf 10000375941)) (node (lf 31339370061863) (lf 756683907067609104) (lf 31339370061863) (lf 31339370061863)) (node (lf 131405666967755) (lf 1080977171810222158) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823917) (lf 7674593206973476683784) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 95117487743109) (lf 1144003925214478352) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228210727) (lf 8855446040869469945872) (lf 4228210727) (lf 4228210727)) (node (lf 8117540287063797563540) (lf 927847088569040950) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 7674593210272011567118) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1543675923) (lf 16913031340) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730988573316399126) (lf 7822338305145354944536) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 138555109671032) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 1044931881311469616) (lf 2056315) (lf 2056315))) (node (node (lf 156136825323532) (lf 136352327729219) (lf 156136825323532) (lf 156136825323532)) (node (lf 6912811079) (lf 8855355982071061905448) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 74773166489608) (lf 16443547813) (lf 16443547813)) (node (lf 3195173) (lf 8560090982201348735014) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7305658333200028598407) (lf 3375473) (lf 129755123646526) (lf 7305658333200028598407)) (node (lf 89464347826477860678582308) (lf 138550009004048) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 62127843434569) (lf 138555109507192) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211047) (lf 7674728314962298044424) (lf 7584211047) (lf 7584211047))) (node (node (lf 113809185431691) (lf 1008913529116033048) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583703057) (lf 8264898033328603856920) (lf 7583703057) (lf 7583703057)) (node (lf 1777863) (lf 8265096208204882935862) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 8781695092272004923406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 99516071190661) (lf 113262785364046) (lf 99516071190661) (lf 99516071190661)) (node (lf 516147) (lf 9150666008041444212760) (lf 516147) (lf 516147)) (node (lf 12986944728738600517712) (lf 1117015860944044104) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105000128732) (lf 13154648132) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 15101075617) (lf 927853686511222860) (lf 15101075617) (lf 15101075617)) (node (lf 99135754527527676485877828) (lf 1135043456814481448) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 1728672) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277113) (lf 7010555475006696325162) (lf 3277113) (lf 3277113)))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (node (lf 1044931881915941000) (lf 9150404794865009737744) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 132505178595533) (lf 136352328220792) (lf 132505178595533) (lf 132505178595533)) (node (lf 1144046262788374758) (lf 936836692819181580) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 44533509398541) (lf 954855490918711336) (lf 44533509398541) (lf 44533509398541)) (node (lf 1080969475564830864) (lf 1144008873553674264) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 8120967257) (lf 113262583201864) (lf 8120967257) (lf 8120967257)) (node (lf 9298262528114529304756) (lf 8560081965106489327636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253527) (lf 927848737836482614) (lf 1253527) (lf 1253527)) (node (lf 17114325175) (lf 1144008874627416104) (lf 17114325175) (lf 17114325175)) (node (lf 1892581) (lf 8855446073854818779212) (lf 1892581) (lf 1892581)) (node (lf 1148555360443678910) (lf 93469494558756) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10773348921001831055364) (lf 138552693514324) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 918834391085056054) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425576) (lf 6493884492663606050824) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3457353) (lf 8781695107665167712298) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 7674647272159237783600) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1080987068958376032) (lf 99517145063557) (lf 99517145063557)) (node (lf 59928820162573) (lf 1116992774689718326) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 720654014831771656) (lf 7315742795) (lf 7315742795))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1053936882281627786) (lf 927847086018904080) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353741) (lf 131953475846216) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 91268860657676) (lf 1974385) (lf 1974385))) (node (node (lf 10035389090457605750792) (lf 1144021519011135528) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 100617462112403) (lf 1008905282778824728) (lf 100617462112403) (lf 100617462112403)) (node (lf 15101272277) (lf 16913006664) (lf 15101272277) (lf 15101272277)) (node (lf 8523800631) (lf 104463537258516) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237127) (lf 1080963977066709046) (lf 1237127) (lf 1237127)) (node (lf 12953567392) (lf 1080962877890625576) (lf 12953567392) (lf 12953567392)) (node (lf 1925351) (lf 9371900865823608832078) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7010564478907416199204) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1089541) (lf 3424599) (lf 130853695766576) (lf 1089541)) (node (lf 127005875298439) (lf 864774701002719248) (lf 127005875298439) (lf 127005875298439)) (node (lf 8707800064226900869260) (lf 131952938975304) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144652) (lf 936836692550746120) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476885643) (lf 105564056190992) (lf 11476885643) (lf 11476885643)) (node (lf 1062946280693858444) (lf 7822338300747308433424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728659) (lf 1117015864970772576) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 129751768203276) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114910844559501) (lf 116561320181844) (lf 114910844559501) (lf 114910844559501)) (node (lf 134152566636692) (lf 1008911879848591384) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056413) (lf 1080980471687282772) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164280) (lf 1044926383753330726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 119307817394325) (lf 116561320345684) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681079912863791333380) (lf 954868685393788968) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693605) (lf 9372026976508780085344) (lf 7315693605) (lf 7315693605)) (node (lf 3375385) (lf 93469628776486) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 15570108472) (lf 13221798021)) (node (lf 57727112241161) (lf 1134999474738102288) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071971074416656582) (lf 1080980470345105492) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 139104127590573) (lf 7010555456314998652936) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 918813498284261508) (lf 98966986489880) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449436175) (lf 1135039057157292048) (lf 7449436175) (lf 7449436175)) (node (lf 729159) (lf 138551351492662) (lf 729159) (lf 729159)) (node (lf 16577880243) (lf 96766553096206) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 100067639058486) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161174) (lf 1135020365996212248) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101305045) (lf 1008918473160097864) (lf 15101305045) (lf 15101305045)) (node (lf 1007723) (lf 1071954578587369522) (lf 1007723) (lf 1007723))) (node (node (lf 12819062927) (lf 16913031360) (lf 12819062927) (lf 12819062927)) (node (lf 15503843527) (lf 8265096200508301541416) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 14161117196) (lf 16577798375) (lf 16577798375)) (node (lf 3457321) (lf 1044926379994841126) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 127556503011396) (lf 13745036271621)) (node (lf 128104984289447) (lf 954862086713409552) (lf 128104984289447) (lf 128104984289447)) (node (lf 53331750395977) (lf 1008906384169500726) (lf 53331750395977) (lf 53331750395977)) (node (lf 7449960527) (lf 8781695088973470040072) (lf 7449960527) (lf 7449960527))) (node (node (lf 13892706439) (lf 1144021517937393688) (lf 13892706439) (lf 13892706439)) (node (lf 132503030833321) (lf 98967590469656) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728663) (lf 8855446061760190873654) (lf 1728663) (lf 1728663)) (node (lf 139104933028021) (lf 87970862792724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 954846693886673028) (lf 131954483036272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1007659) (lf 1144052854018785304) (lf 1007659) (lf 1007659)) (node (lf 123709890961569) (lf 1144046255204073544) (lf 123709890961569) (lf 123709890961569)) (node (lf 14093884496544902529118) (lf 15570567272) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1008911880453030032) (lf 1117004870861127756) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1663051) (lf 12081004616) (lf 1663051) (lf 1663051)) (node (lf 108807456308923179341512744) (lf 116010422566962) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3350935) (lf 7674647268860702900266) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1044931877552980016) (lf 1335429)) (node (lf 6641602578041397330052) (lf 138553499082848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100344827885064449117683724) (lf 112163072344140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040960235) (lf 6567680476157833232392) (lf 16040960235) (lf 16040960235))) (node (node (lf 756688309946753158) (lf 3506559) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130304007577771) (lf 1116998270368808976) (lf 130304007577771) (lf 130304007577771)) (node (lf 1080987069898670284) (lf 954875283268862028) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856913489) (lf 96766418878476) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97316511015053) (lf 100067102187574) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929043885775664726162) (lf 1144013271600185368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101272217) (lf 1008918479602712652) (lf 15101272217) (lf 15101272217)) (node (lf 16712130743) (lf 9002947938064399990804) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 138551552819254) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 864791195287994408) (lf 1597507) (lf 1597507)) (node (lf 1990891) (lf 8855446078252865290324) (lf 1990891) (lf 1990891)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8560145031993947045938) (lf 4630618117)) (node (lf 8486322021408760414342) (lf 8855121781696298680336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1695823) (lf 954875282731991116) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 6125057697579801018376) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140957195) (lf 927848735286345744) (lf 1140957195) (lf 1140957195)) (node (lf 7449485355) (lf 8855364976076177129488) (lf 7449485355) (lf 7449485355)) (node (lf 102762089264516544363790356) (lf 138554572701808) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507057660081) (lf 747685508603494414) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 114910844690577) (lf 123158389948512) (lf 114910844690577) (lf 114910844690577)) (node (lf 34638441930791) (lf 1144019868669952024) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728667) (lf 1080987068757049440) (lf 1728667) (lf 1728667)) (node (lf 13872496542763149099064) (lf 93469226237994) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 972865490711134356) (lf 123158390112352) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026937276964839618) (lf 138551351377960) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16443580645) (lf 1135043461646319728) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 7674638259462424887334) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 107764890763326) (lf 10134560903)) (node (lf 31338833158153) (lf 105564660170768) (lf 31338833158153) (lf 31338833158153)) (node (lf 1071970524325265550) (lf 1080987067414872160) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9298240007368016167084) (lf 855758700152291336) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1140973579) (lf 105564056256536) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567661961254) (lf 1144052853481914384) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 974931) (lf 138550679502902) (lf 974931) (lf 974931)) (node (lf 66528306159701) (lf 1071934784022183950) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704425491) (lf 12886376515) (lf 5704425491) (lf 5704425491)) (node (lf 31339772715033) (lf 9150539907251877609496) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980353237) (lf 1080977167783411784) (lf 16980353237) (lf 16980353237)) (node (lf 17114816755) (lf 127554087092280) (lf 17114816755) (lf 17114816755))) (node (node (lf 104464343285902) (lf 113262784528456) (lf 104464343285902) (lf 104464343285902)) (node (lf 57729259987013) (lf 8855446054063609479208) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 936830091924209684) (lf 16040911047) (lf 16040911047)) (node (lf 3326257) (lf 104464745218086) (lf 3326257) (lf 3326257)))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 8781695128555888640080) (lf 40133852274697)) (node (lf 128104447385737) (lf 138550545874960) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395921) (lf 1144014372990861366) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192090831) (lf 6493893502061884063756) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 26939175854093) (lf 819747502097350696) (lf 26939175854093) (lf 26939175854093)) (node (lf 106114751733905) (lf 918828892184739864) (lf 106114751733905) (lf 106114751733905)) (node (lf 1108004269683425430) (lf 9150666024534118629430) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 139104664461525) (lf 1098966279941685268) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237015) (lf 16913031348) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 94569274867752) (lf 516151) (lf 516151)) (node (lf 1013430876934635680) (lf 8265069198701746569292) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 115457101795695841518534718) (lf 6494001601647080685604) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351843) (lf 1008919579315667022) (lf 1351843) (lf 1351843)) (node (lf 7181262859) (lf 123157383315552) (lf 7181262859) (lf 7181262859)) (node (lf 136905372803301) (lf 1098992666072997968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227973) (lf 97867943788586) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 104465416306736) (lf 1335431)) (node (lf 1368103) (lf 1144046257687216240) (lf 1368103) (lf 1368103)) (node (lf 114912724082829) (lf 131954281644144) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 8781289765007005958152) (lf 16846282987) (lf 16846282987))) (node (node (lf 5033271307) (lf 878294295977984016) (lf 5033271307) (lf 5033271307)) (node (lf 130304007577765) (lf 927820693310603280) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069898670224) (lf 138552291000398) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488510992432) (lf 9395699724) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 97317584773263) (lf 12886310979) (lf 97317584773263) (lf 97317584773263)) (node (lf 134702322573477) (lf 8855256894083166552088) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1144026468424073292) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 130851816718356) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 13087801416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1630403) (lf 8264961092519480180776) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 9150666041026793046100) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 114360215797796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 114361155321906) (lf 10000343173)) (node (lf 31338833174565) (lf 774711504548462608) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644900102929465358) (lf 138552156717132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 130307900154029) (lf 90169080578056) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797105876965343236) (lf 1080971122617221136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 4228259855) (lf 9150539902853831098384) (lf 4228259855) (lf 4228259855)) (node (lf 119311307415701) (lf 139654889635966) (lf 119311307415701) (lf 119311307415701)) (node (lf 8892402629997261095088) (lf 1071944681774759950) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 7674638256168252850316) (lf 16912842787) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730989123407855638) (lf 1116976278525247512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867216195738) (lf 1117024661869101168) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1121531563521933528) (lf 801737501433020464) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269907) (lf 131954483134576) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 1116985074618269736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 630578720192692232) (lf 15906676933) (lf 15906676933)) (node (lf 3440925) (lf 801731996895559718) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 114361960628286) (lf 13355835527)) (node (lf 57728186064937) (lf 1008900884195442704) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434573) (lf 1117024660526923888) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574827) (lf 7231979435594699227144) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5301739535) (lf 918841536568459288) (lf 5301739535) (lf 5301739535)) (node (lf 1450033) (lf 864783497632743448) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 9371864823832450269238) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 8560226076996030562318) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 99516071190675) (lf 112162266964044) (lf 99516071190675) (lf 99516071190675)) (node (lf 1405154423445192728) (lf 9150593950447406153752) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 778319) (lf 138552692867144) (lf 778319) (lf 778319)) (node (lf 139104664527069) (lf 1071961175657136190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 15100813465) (lf 136352529055816) (lf 15100813465) (lf 15100813465)) (node (lf 44535120437257) (lf 9150666016837537234984) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 10738098232) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 129753513033766) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 130855843250256) (lf 79791760605869319544422404)) (node (lf 8560081976655523119240) (lf 7822239221555506102288) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62127843385361) (lf 116561118920788) (lf 62127843385361) (lf 62127843385361)) (node (lf 140203773485263) (lf 6567707499954620760076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 44533509398543) (lf 107215269986344) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564863656) (lf 1080958478770372632) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8120901717) (lf 9372062982216054931510) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618513108) (lf 765693304271880212) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691175943) (lf 105565331415094) (lf 3691175943) (lf 3691175943)) (node (lf 12953575607) (lf 1080958479844114472) (lf 12953575607) (lf 12953575607)) (node (lf 876645) (lf 9150539935839179931724) (lf 876645) (lf 876645)) (node (lf 140204511772862) (lf 8560036937906308562980) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 1351717) (lf 1008922877850550356) (lf 1351717) (lf 1351717)) (node (lf 15772278987) (lf 139650057732222) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621465828) (lf 16376291444) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375433) (lf 104465013653546) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 114361021104176) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 139654889758846) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306155323533) (lf 112161729380424) (lf 130306155323533) (lf 130306155323533)) (node (lf 15772246187) (lf 792721504474628104) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 98966986424336) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907620) (lf 1116971880478736400) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 679955) (lf 1117009267901005908) (lf 679955) (lf 679955)) (node (lf 13577312604388730732592) (lf 107761535320076) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 97316510998665) (lf 13087637576) (lf 97316510998665) (lf 97316510998665)) (node (lf 134152566751396) (lf 105563317403672) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007691) (lf 1117005970171428942) (lf 1007691) (lf 1007691)) (node (lf 66528440393833) (lf 11007164452) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10330573028832560988168) (lf 113262785462350) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 55530505183301) (lf 9371765736944066543656) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315726437) (lf 9372062998708729348180) (lf 7315726437) (lf 7315726437)) (node (lf 3490065) (lf 6494019617145101828134) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 1071961172301299768) (lf 11074117765)) (node (lf 26940786663433) (lf 7822176171160722800656) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405666967751) (lf 1117005968829251662) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 8560036922513145774088) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112709673787525) (lf 1144021517400522768) (lf 112709673787525) (lf 112709673787525)) (node (lf 2886000655) (lf 9150593946049359642640) (lf 2886000655) (lf 2886000655)) (node (lf 9003002018649834406036) (lf 954868686333313078) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986913395) (lf 8781397854696597929998) (lf 7986913395) (lf 7986913395))) (node (node (lf 10109185075051545919507) (lf 139649520484387) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 105015642841255) (lf 8265060162915189489688) (lf 105015642841255) (lf 105015642841255)) (node (lf 794717) (lf 1144050657679884408) (lf 794717) (lf 794717)) (node (lf 8523833459) (lf 1062946279820984368) (lf 8523833459) (lf 8523833459))) (node (node (lf 10805797007) (lf 136352529645688) (lf 10805797007) (lf 10805797007)) (node (lf 4899528711) (lf 1135019267558309928) (lf 4899528711) (lf 4899528711)) (node (lf 15369543845) (lf 950367282642059272) (lf 15369543845) (lf 15369543845)) (node (lf 3227941) (lf 8781451911086266007590) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3441009) (lf 130854635290686) (lf 1122313)) (node (lf 89464347826477860678582280) (lf 1144008873016803344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523123217) (lf 1144050656337707128) (lf 44535523123217) (lf 44535523123217)) (node (lf 69826572574799) (lf 8560172030501967134728) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9731956871) (lf 1080971123154092056) (lf 9731956871) (lf 9731956871)) (node (lf 62125695639569) (lf 8855193843688383250456) (lf 62125695639569) (lf 62125695639569)) (node (lf 2023641) (lf 8855392018564662329398) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 129751902421006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 117108257235077) (lf 116561320247380) (lf 117108257235077) (lf 117108257235077)) (node (lf 516139) (lf 1135039057694162968) (lf 516139) (lf 516139)) (node (lf 12986944728738600517712) (lf 138553498271816) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139105000063196) (lf 1044949473497514064) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 106113677861009) (lf 954875282128011340) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135164195684672269221896) (lf 9372062974519473537064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 90165523972132) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309881) (lf 7674638261661448142890) (lf 3309881) (lf 3309881)))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 84122371432581) (lf 84122371432581)) (node (lf 1400875) (lf 1135007171319611408) (lf 1400875) (lf 1400875)) (node (lf 114912858316945) (lf 16913006772) (lf 114912858316945) (lf 114912858316945)) (node (lf 1080995317913796814) (lf 10738565132) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398537) (lf 1008913530189774888) (lf 44533509398537) (lf 44533509398537)) (node (lf 8855301943827363070096) (lf 819754098428919832) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6510288921) (lf 116561118134344) (lf 6510288921) (lf 6510288921)) (node (lf 2023543) (lf 96766955749396) (lf 2023543) (lf 2023543))) (node (node (lf 10268893319) (lf 954863187500105782) (lf 10268893319) (lf 10268893319)) (node (lf 139650863194294) (lf 819754099502661672) (lf 139650863194294) (lf 139650863194294)) (node (lf 1925349) (lf 9150593979034708475980) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 792723698129174564) (lf 3162371) (lf 3162371))) (node (node (lf 1315106069256880132) (lf 138552693776468) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 44535388921869) (lf 927841590339813430) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664621465768) (lf 630578718380752904) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3539273) (lf 127554758180906) (lf 3539273) (lf 3539273)))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de438287430ed1471689d8b7aa387058425f51c18a0246e62ef872ca30f02b4082455d89f611cc2ae51598b9617ea713c06f1c4d2dc6242844c96d3134c1f148e98a92121c2b6485b96e22db447481dd16e921262f791b70b351f763ee857b10b62122474cb690e66175c29f88e915a2461c5be855922ce20dc41d888710ee22143fd87ab22b246e439a515996e22db40ec8a3711d22b4427f850916e62dbc8ac806f08ea46fe1f191bd89aa06628ddc06f033146a61dc83e296e32dc45ba914d16f545de2ac870723512dc65b688e915a214fc8c38b7d0ab2459c41b8887110a46e441c8883103a1ed441684ff16d21ccc6ed87350a122dcc5b79159095e1d0c0de839b073a14840568b7107ce0e1c1c68b7b0aa210941b691770d620be28dcd18716fa156437f870f16d61d0c8d451b78c5e1d343ac51b586ee2ddc02681ce96ef0ddc8ba9127036e0092475c4fb08ea157a474cb690a221cd438487330b8e2db48c38b7d03aa2dec4748b770cc23dac33e860f0eb523a65b4873311d223ac2f7859b0c5e1d6a897c4a1225d46ce2a784bea36314fc8b351af8cc21a728d6c1570049442e250910aa3571524244856ea3530dd43b451a78a6a1d723eac8770fa9469629f84ff22ce066c8d1c83b234321dc3d5519f8e1a1c242cd519d89b21e9c4438824a3370dec0e585350eed46663a8874f0b35465e252874f0d95461e3858b6916f61d243ad91870ee946562d685faa32712842a684bea323128425f518f9e823cb41608f22a31b0f9c21544bb894212ea8c5c841107d02460a2830a811f023c0048090a313152c3ae51458bde45128c3c73310db17142d6886ca30b195434e51838bae1ce28c0c6db0dd6166a8bfc70b0dae1b8c3a4917d8eea45ee33686710b3545e628881aea2ef156417a916116ed45d61bb91738312072a8b7c51122852da68b78b68a2e306e406d81c8a2df1b9c5bd515189f2126c8a847d78fd21f5a8a9d153103945b641b916b910e22128aac49b0d9a45528b4c5510c7e1d7a8b3c4ff0ac1459628491638a8e15c28b0c6610ed537ee05a806f1bf5457e1f2915d903a456e44187f8a2b3052c0a98ad1229714448a5481f90ee207a8abc49b09e6455625890ad2111454e4418888a2a312c40cd914f903a220c3d4514d8a1a44ea8a5c1d5229305f40d751478b8a1dd28a2c70b0bd2166c3a8866d0ee9450e0c081aea2831b5c371859aa27f1c3c39a513d91061ed289dc54b0ae144e62768734a26f017c0835135907e210443d513383021c5c1a351318e161dda897c54f0a1212fa896c70b22571bb4894c5090e69449e0dc81ca83fb00cc0fe45d58baa174c27751258c3619f2891c7170eed1e2e0f885d50f15448643d911f90821eba88ec5ad0bf1446e08780c4a1f7172c87d51198ba219f288bc0a70a6d032e17a80c98192002c06551158c2a0a12886c1f52219444e30782a4a223137426f90c6a21f171433e510d828a0c6486c47bd8f7a22043ed510b8a8e12fa884c6050c551fc641a87f08f871f0c3dd5107807a0592882c6090c5543fe34490fea1e71a24879510383ea161c2c78231002a0c4a880c1f50026006c1188589062543fe3028624a1fb16bc2fd486d8d4217ea3c5c05b045d1cee3c5886c8e671ccc26f873aa1f70154118479591021e5287cc5510eb943de2c7867c8eff1dfc00347818f02001a3d8c61d0a6d0ede1ca8421076d1e3e3c787b0a1eb14c421450f38c0a170431290f18af6214443f88448eb71d6c2938762a1df0e541db50ed80b613ba875c5c50bf543a62e285f8a1cf015411650e5845208ac0098587051121663c588588f8721fc3e1444583de011c2df821280af0e5c02b84450b9e0f32309c6110c2614da871c18b069510b613081ef21c608442be857f0859438e004800b045a161c14350e1872a011c2df83b2a1bf0e5402385bf076910b61168013050d109e2168525084d1fbe43787eea1bb21543dfc86f0f7d436e2d3803103fd43663628310908f0afc70a47858f0a211c2bd50d78a8e141c2b750d58b8a17da868c5b70eb12abe36283170df52a9686a90d1154a11a42298aaea1ab43545528a9d08ae2a5a86ad0d51a9211646a750d588e211946a150d386a20d5458850d188ee11ac22f8d70954b2a94554845d1529433e5bc85e31851433613d82730b6617da865c6c50b5e1bda736ce550e4639b2864c0a30c2a0a22863c56b0eea14c422350c590f2180643187fc8bff18042be85fea1870b7460b50c18942141c27750bf848208d471a50bd8a1a15c285dc47b21730fcc22450b7813a0a3406250b58c3619fa859d09103a242c60dc8024a15f186430b8536a15b20e4855c883103902ae0dc80aaa153150c25790a7837a429640f90a390ee1eda850c53f037a157c84fc7b5110620e284ec3e90819426e1fc844ea13307bc0f88278902f223c219878d8f1a205a84bc161036142561f98422a12738e472282451c951a0e30d82888d031a0c2c38680836b14440d941ab836a13840d55091830606dc0e8508f8b5e17da319c633211b19142cd508b8c6a191c2cd49498de61bbc4a489470b35145628283530e51131624d84c50a2a12c2844c55509e614ec2b050878a7a11bc20650858aaa11e427f8564a10714f42aa846f210313fc2ae409f8136027c29b507f83d207f283ec03d018d) (ReplayFast.packedGroup 6 0x17fc0398e53025a0b6c80747fd8ab21d0c380872d10b621c23dac7af18322b445ba8c150a962bac1aa8505181a01cc3da8c1d0e9249f493c8bf9149e023c38281751b7a36ec9058e230f4e1eb44438863104a1ff426c9251242e0ee42b68c1109be19d486347b58f5e30645688b75182a152c2ac874324f22bac3d78c0d00e60d542828a4f011e1ed49288481090e1fdc6088c0f0192221c2a283e9016a20b46db85208f6b15b42838c130936150c0a981970f4e1ea44438883105a1ed440e8521037a12bc1f380ad016a0e6c2128c0ea4f3076c8e34b7595d60d542828b75183a4a0493c8c16a50315541aa85050bc246c441f883b108221dc43d87ab0e5a135c90552798e9214fc2aa927d17f205d490587ab10ee20ec2af9169181e11bc22a8a4f24ea30425bacaeb0aaa1d0c3808b752361463634a84330c464632568cad124e7489460a526786a246de382872c95a3306427e853f0aaa499c60e87490f5e49f45fc83510e0a46dc2f08ad10e5946de60c9267183a1d2493e8bf90e0a1ebc1a8853f182e49cc5279279236e303293fc2d904323c8a8dbc4fd0aaa1d2448a89190bca23ac41f883b108221dc43d87fb0e56485c3668c11236e1d6433a863916de1dd293cca4f09fa14fc2aa85510a9e303c609846f0abe20ec43b87fb181a49de2f28071073a0f92939c74924ea304493981d3183249f45fc87050f5e0d4427e855502fa245448c8c0d0bca49ac1dd92770916303c1f49279110e203c21a8433019a19540e48775036e06e426f91e1036549e64388b7d0e55470e28591c2a4ef1d2493a8c11183249f45fc87050f5e0d4493c9276a4fb0df489152778e9249d46088c0d077630643d785e524ee1954219880f110e21c43fb88090e560f8c366805f0eb2188c31f86a5181e04ec93dc0ad082149e61f49169181d49de3d78749122a1dd438b871517f208ac10c8fc4a4eb19d4071877509d22dc2939c1d302fa30643d785290aa2153c0e48c0f182603340718c11181a49c61f4845509fa15542f2839d07760f7421a926fa4621fda936c74323f715648fd526b88a2245448c846708b6303c608863f01c60fcc0e48449085206dc0dc83c9017e0092934c49b095d499e912926718292b465688874a4cf480460c5265816a11bc7514b798e8615645bc52638a8649860a99150a4bf135c3964efd8c1e2dba746cefd03763a3292ec7fb10ee1e6a92dc5e10bca309a92cc7011839495e1dd83e2a4ab48c43cb42ff8f5e293c60b82df05fe17fc80752538a8a47d2928c481181a485c60851b38a1246ca927c6e70dca2fb2926c1ef063d492e39c85c909dd49263858734a48f0e741ee51cf8dca473a922c5510a9e303c1ce8c12a48711cc60652418a521d8291bc31f246e0c823c3c007106a1e1a8e1c6f323852dae250854f16d548fe350875aa47b01b40cf523b94be02d461c4bfd949a02d45fe52398936052c25852378086084291ac4eb035948ce2ff8f668f431fa43d05231910e203a917c6e70eb948b601b8086a443156438092208343487c34e41978342132c0cb522b8dce2f92914c1db149d489e2f28c0ca40b0dd490252258a96488e0eb91e4a443198434e876d243f45ac42e521d8e62465c8a251b3894246ca90dc4cb09920cea90cc0b508b2041290bc5e50a0201c41dd845f07c5485602080c490c3218c430513989c244e2909c5510c7e1d62908c70d0bd21cc2907c175234948362f0872ca417067c0398c0ca4131b9c897c75b225e1cd28d9c6e52365473627c91cca38712842a791c2a40f05f40e981c9036606bc06d9206a1273ec412d9092a25f18e4317919e8fa71c1c1ba821902ea13fc19d87d3110e1e9c0cd814b02a62f9460986e7225d481e0ab91e0a40b086419d51e9911a1f2e43187ca96db12848e147af8f5e47a40ee8b6ca1471eac85181bca407478c3944b7d8d9a1d725bcc56116eb20dc42dc887110a47ea3d7cb6d10b61ebc5be415b82c6056c012485b96ea216c5bc920189fa155429f8561106e221c44291ff8e0247f63a191fb86e61da28fcc5df07c547de2a78760a3eb02d40de51f38d9a1d6a8f8c3f30a6d47be0ac8024868b05740124343868613b41a24b6996d21c925bdc71723a91ebe3d7871706f247545bd51ed830247ae28581aea3d31ebc5b691e786ee0e1a25fc4a10de612fa8f2c50f0ae145ce2949172a3c742ac43951e180fe01e401251df85ea0e323f2c8830fc9477624d839d0959476e44387d2a3b345ac43851d7910e209426c4b6f8e221c542cd4b6b8a1612fa568c8771076158251bc88d102b218c40a47af96d61ebc5b6885b16f207640ee81d5146e2dd4568855509fa14fc2b0817506a620ec43b87ab033e01bc5b751d58e921dda8e9c06f033d474637991cf8a9e1d728e6c1530335472e06480b51cfd47161f984469bb313f429f856096e7197c34a47af90b62de45b591c509e2472c5ba850f0a0e2dbc5688b7302ea0d4c24d854302a6066c3d48883103a12bc5b58ad102ea216c5bc835303361ebc420887b0f4e221c41287051bb213641e7872ca3972dac27884e109be216c5bc853f16da47248cd8b7ca3931554382874306e21da48b68560a38f12342b951c596da47145be837b16d60dbc7ac51c596d6471c8e28b74a38f156442d8b7909fa14fc2b08837110e22141ba855910b6)) (q (ReplayFast.packedGroup 6 0x43fa417c1f3222920b611f90be905707a486d45658a16425a182c5550ac907b60f68304874f0e441d343a987220ea2259c49b096507ee0f481fa83ff07a40ff44358aae10d2258c49b096112b624d84ac8ac715542b147698ab21da23b5c5590ed51d9e2ac87668edf15643b7443b8aae10ea21cc557087110ce2ab8432886f155c21b41f983d207e23d2c8410f491e7e420879e843f21bc10f478191021e02414c88110d11fb644087ec904f2204429480d90c620323cec8630f391f1e43187c68feb21dc3fa47c590ee1f12405c87710e9200644188009007220c40547e7910e200a09fc887027d1f8e44387e28f93221c3e447838fce1e0a3f9c7e70fe51e8e41a87a2878b20d41e24179906a05e23c9c8350f2515ee43f857a87e321fc1f8477f90fe1dfa2bdc8450af5201e425857a8a4320cc290480590621482401c82d0a412006417852089b320ac26c47f5904e13623d2c82909b10fc640083f08f4720141f8478990060fc23c1c80707e10f163fa83c482f31e940bc413f8f4604fa003c789000d087e3c1800683d7170c0f5821e8abb15542ae52c989fe157e2aa855ea58f006c18852c582fa072a3b6c5590ed91456382851495a31444568409183ea024287dc1f121f5439e0f890e6a19307cc8644aaf8b7a2aba86cc1f521b14b0e2e890b48d0707cc341421583de0852109c1ef04250ebe1ca83ae876b0e541da46cb894a1b2a0a4c4a7029108460f78210841f07bc107422f83e208ba118c1f104610a0e0f98282845b07c4116422b83e208aa114c1f10451130e25084c2897b128425e44c1894213021fdc39907f50ec61ca83b0a583026c83e43b3872a0eca1e6c39707990a260f98288850b07cc142428783e60a1a188c1f506210c4e0fa8312861f07d4187430b83ea0c2a186c1f506194afe0c081b4a57b1d248984b7b86f22dea8cbc711232d10b6145842ca4ef11ac93b52bb8bae1cca908c7350e6648443848848a5731d443a78671228a460439952b7815a042295ac175210313fc2aa819f23464202959c3f308514ac68b88024a55f0df48b952ad82ea0cea8a3c715228d4aae37786dd22f54aa63808705183a2fe4953c74924f918be3178b6e8ec718e43788762a54b06bc0d584ed00be1cdc951c5d707c94a860d781b302b2478294fc3e7015a10a294ec34f02ea4542907c555069e483a94dc2df0d394a660568424a4531fe43d4819909aa0f8c23b9228a52f1b34399515b877642741ef915b10154a5632a8694a5270b7c084529189ea0f8c1f283b909a60eec1ce87671822303c32a847d2389459e38587350e721b6c8a2483fa2ba0f723d5c55522ce20fc41d884110ee21ec3d5920aa36315548d8528f81b6037c012520b8a0a0d5403985e5241515862aa8560a51b0d443828728a517075c0d7528987e64a1e2a4847b08454a1617f8c1aa50705848f6528188b6495a93cc4730d3949ce0a59190a4d71d343a5859aa4a314a429a87608ff721dc3fd523fa47e1cca6dec6391b791fa63a491688f731fa43dc522b8a9649e2905d25f033d36f6317859a9b6f1b7c378917a910b1cb443887d1910e156444287688f6b21bc3e844afa26a1cb217fcdb7095e305417f850d0a961ed43a4870b0eea48ac3ac87310b5a43aa3dac7af181a1ed417f84af182a30742868dbd15d6140c1a7817524161e9c8dfc887110a3f2a6dbc2ff095e3054286854b0ada1ed457587af091a121c6068a4f011e303c0648073016a3812257c7b515d60bfc3d785550a7e13fc2578c171b6e14246098c0d02a601cc23985e3210220ec43b87fb0f5646fa6dbc7af05fe1ed42578c1724a230743858db6a4a32bac6ddc5552362207641b880f910e22143e9c743218d12be575853f0aaa1f4c60e87490e161dd432a8675182220742848c13181a116c1dd9081095e20dc28f8887101e10ca40ec70b123224548bf87348fa72bac27f87430fa62fe46dd85091826303424d8153095e114422d84671822303c1f985510c7e108c214839b015a42a2257c153093613fc29f85552102428441b8839110e220c416881d0a4212c425784010d9a303c913c63f0eb545de38788178dce1cd23e9caeb069e1f4a3dac7b505fe1c2c2888db68f6b307493987430ab21ed460b82ff0f5e14fc40b8a4f08f2158c41b9161910e2214863c3730ab245827e5c74322ed205e0be853f0e86074c1b98c0d0ab213ec23985e30aba20dc41d888710ee22143fd876909a60f8c02f81b48f6b0bfc48a8919102e1ed493948178a221d24385917f0eea48fc39847b585fe1ebc40b87b5149d36f65fc8dbb8e1e36de9158734902f205c6064b75904a2f92568c70f0e7120963738732902f14fc2aa84fb11d601c423a883b10ee1fec5f28511122a246437392110e6a1ccc38485d7109249141f247b5923224544128c110f6a074c0be85550a22303493583bb102e1c3c0da873922de1cd403c807f0bd21b9c37283cd02d6129c2774817983a0dcc3a18bf90e0e2b442458c0f07d219ac40b876e95a32fe460e837303a605f448a87af06fe08640e78fcb01be08a242dc1b7216120960e9817d01c607240db81b923c206d23dac1d302fa144429185290392072c06f80e306fe1c3c39c84ef0bd20f3217fc7af18322b44575835516ea30542a592270f6a0bfc60b87af18320d540ed8573181a) (q (ReplayFast.packedGroup 6 0x14fc0358c1b074a30642829081032e13540a5815317ca304c379854f09860e6c1ef8c0c80d7076c03542e18cc21db20f6c657078a201a035c05f18362bac1d28c190a0a03ac9428233122a246460a8555239220dc41d87fb03da304c2a790290d0e0bcc822819306a62fe45f286f300d6058c0ad8c1d0e0230343e684b705c20f4483242e1a3ae0b8424e8de51bde16a43e747cd981a0bcc25d839b05c246d487092b50be209f2170d1d707ba1c8c6f7406b95d6064c0ca928505e61a1c41b850501d608cc6e78efb09863c3c60682e10e4201ac3e691d70f7e46d40fc90e11de54b861e991d68f9f1b54170873b0f9d40a60f68c1315d630548e488370aaa306c1d28c190a0a305c814819503262f9460685df1e22058c9548df120e6475c1e891b520ca4b4e2d883b282b706241be871721c642cc06d815aa053472441d91a1101614143da819b09ae4b843964f038d1210ca3dac54f0a0a052c9698c0c83db2bac60a91c91076468441c90ab106e14fc2aa83a51832141407592850936054c93484b100561b3c973868705e64b945f28aeb02a64a1411991cd02ea05c4781900d05c21f343df87b503f207b47c6831520514b9e60c8aeb182a472441c90ab0a7e054c28284b124d2126c41d88370aaa305c970925f25cb064c39091d725c70f44606525fa342202c282925f23994b862ef8c0ca5bf453c0cc52dd8222020485950e38442438a96bd2d70e494b6e2a385070ad94b562ef83e4a5a7202c96992d507364b6636684c28b7f011c2df8214a5af134c1ee52d58bbe1cba969c7fb1016177c1ee84d30e594b3e2828304a59719d4955c7490ee94a869558774a22b0fa42195097862a098c1a443a5a50a0e9484b92cb212e04bc0959115074a2bac27f91c910761fec8d092cf0a124a140a5918d17ca153437684c10736303487083e50bae09f28e4c53f2591425e1d28509212e0e94950911515d613fc964883b0ff646848e492cfa30a06628e4caeb074a4a84964883b0ff613fc88a8509029646345f285250dda13041cd8c0d07be0ee41dd8e65182204442245115874a4a1488a91c9259730542a3848921b649de2848733097646442f992cca3930e948e48509250a436c39985f3183646cc2a79276a56b12ec8c881630765461657584d502ea2fe460d854f230a30328e4c3a5222a2bac27f853f259220ec3fd85090a9a11fc6068c11077647228c2c5090e1e2f9437684bb0e6e0e6c2eb83dca22b2bac88a8c1509fe461288ad115074949de96684baa30b4a148c282f30bea0e9493b805f04fa43842848be50dda4b2a8c2c3a524ee2bac95a8509230a064c0ba8bf90e1e3c0c60d86e50a9e12ec39b85b1259b01141d95185982e0e9457592a1259220f44308c0d259e0b5c08b92cd07720f4c1dd8c11230a1132966d2c910761fec41b85550a122f9437692cd25a345ac39b86ff0e16475c60e851d0cc21d9a967c3a500be4a8457592c91072200c6069277181e4b3c1dc83d1077630440718449026a0f9c056840ca59f0e949508aeb2592303441d87fb0a122f943768733259b175c1ee839b259712ec2a78c1aa56b052c952d1b3183549de1d292a115d630342819276a543142429f9096a4ef0e942849277212f425c60a5277874a30348da8aeb259220ec3fd854d0a1247265f286ed09760e6c1ee85d70dda1cca8dac3b90776304407190b8a34b19841ba876ca31b14240a590db23210e965758c1309f2150c1d291c9234910568a79268874b463420a8aeb1826054c2a184f90e3a4a1411989171226122423f848b182a30346088c1725920eec41b8839107648c485591a124d206640cb83a502ea05c40b98663087221bc1ac80950fb31dfc3ec518d982646d48c6841515d6304c0a9854309f24b2441c883b21561fec8d084b103321b3426a8c0d240b4aec1f14415982610548dad1b5181d47266078aeb1826054c2a184f9107242ac766cecd24d146d657581530a8613e47669269215620e48d2c55f03b63052766c39d181910565758c1302a6150c27c8ecd024a122423f848b182a30346088c1725920eec41b8839107a48c4855886124d212c41cd83d90d9a46940ba8bf90e1e10528d2c1530a8613e49648839215612c43669269073620f443088372462155424d91d70dfe105660d8551082a307432f8948882b154495e87490e6a07043ac84db082a14da766cecd231b305428685490ad9410e32f84329d9b2bac609815309f23b34056886e9d9b2bac0a984f90a864b2441c90ab24d24a1402f839b181a0f641e8883d10c220dc91884270c4646940c9817517f21c3c821918d0bea04d47668c1705ae099c34c82cb1f894696575854309f24b2441e8861106e48c42aa849b250a475c37f918d026a0b5c179869f182d463606680e3038a304421c86550cd61dec60e51578b620eba3c0c7810f2144562849096a1ff19ac60e50e5869e4ad286dc6ed17c942fe01b803b097942a602984eea1430eac25d50978a8e15b26ecc18500492dde2058433246220224a4c557231923ae28892a4909317a442448878a164a82441c51122cd22060c48b7690ff06248da48778aaa469243ac49b215121be2aa90a090d31b744a4486389ea49da429c7072409212e29d9156908b13f48e448418aaa23aa0fec5ab03f920d62aa8dd8906707cc87248318b3e) (ReplayFast.packedGroup 6 0x4bc61fb866f088d4bbe07280c4a5db209c42652eb8e021d9a890d0292242436a974d0ab24514b9e01b8088a5cb006c0b252e38f1e224296cc03508494b462c486f6a2bb0f940c2d15d095905260c28148a59f48c421c52a5a052448428a527780ca079a939c4d50e46067a8fec5df23f9490e28491b30dca052c25d8199073647fe26a83dea3fb0f941f1839b09aa134c0cc872502964b628dcc4ff0bbe0f941f184d509a606648dbc4ab0e4946d63a1918d8e021da28c2c66b0ed943fe3669272888742bc22183faa1b70d4c8db50ad81ae3b62814c17506a6067a787c3bb08693bee01d83b09ddb177c5b442fb949e0bec861901e9bb3033416e81069b9f293c17d90c31c91193e2da864e907f035c608406580ca114441f8dcf1cda306a0c5c18b1bb13bae286856c9bcb13742b64dcf83b620fe0328c15107e019460a8c0d08b630441f98de51b9e306457584ff08a214fc071844b0caa19d460e87010ac220dc8b583730ed93b9e0a992689dcb42b42564de5982a01949218c169b9f30540328451250a490c60b85f505e6306c35e863f107f303c2338c0c8fc3054c609854d23191ed685588390ac11e3651b843288170e74934840b06472034410415b887228dc3b5406ba4d242ac41c855e80cb3794032848d182e30340ad8c190bbe120c60883bb15d6140c2448c0f00d60c8c60d833118261346283913a866315041ce883f24d10cb63c688648647306c0a5854b02a6304c1918be482b70194035815a8323050c0e4415ba29a306a032c06b15d6305419692cf106e48c48b5806502de135426b817517f2056c60e837d0e2e073c0e580cd01c614d460883310ef9056e2aa91fc80cb01945758c151bca0cb4967883d10c220ec8d087fb107242ac41b916b246213fc2aa806b250a06640cd835317f22f9429f8c1b10de02b42688c130a9e1bcc0ad8c0d0f9a3bbc24587230f6a305a032c32d1bca2bac032805f182a4b3c41d87fb17ca373c60d418f877647e2032c06b15d601940c8818f1c450196575832d182a379460d8be5259e20ec3fd8dcf032a019235fc18300490cb660a8c190fc22bac27f91c910761fec1968c13230a30543f0832d1826306457584ff1bca472441d87fb106e4a1435f90db1836153c93b4ee3839214cc22746d386fe073a35fc55521b6303423f8c110776122c60b854d0a1212ec1cd83dd0bae4b42196cc190a7e2bac27f8de5239220ec3fd8839215612c493486cd181a0e74607847f18220eec9028aeb1832472441c90ab09fe14fc934928509621b34606839d181e01ac48a891907b20cb435f816f032605d47a78bf90bda17cc3878c1b17ca49149359097063e1d8418486328d7f4a1460c8aeb09fe37948e4883b234220e4855853f096249a4606839d181e11fc60883bb091616a424d88370aaa066c8eb86bf1dc6307438386d29dc71bfc3668c1b0e921ccc3ba85ed0cfe183c92287588663195421c432da50a306457584ff1bca472441c90ab0a7e12c49348c0d07b20e74607847f18220eec24585a9093620dc2aa806b1dce3bac0c985ed23ae1afc19683290da50cb660b8c1117f20cb41988ee51dc6440c331867f1dd91f8660c814b15d6054c9528c1282b7058c2aa89151232056c8ff8c1c82930c1c0a4473b8b760eca369d28504661b4c1ac873b0fc13bce1dd84389cdb152c2b94e638a1a15d26f7c3e9086937960358f628f9f157c85684b0874b060c0a4412ba2ba0f7a058c5d1046101ae0ed8aeb074a30643e78be5016201ac0958505182a472441c883b21561fec8d08c1b1b9e066426a8de518261bcc6068e6d07c5379626a853f09621c8c1f18c0c9b9f14140a581531826153c37984c3073630341ef83e50776177c6088485182d1f3e058806b024a04ac0ed8aeb182a472441d91a1032e06ec6ff40b183b62bac1d28c1901622f941a98bf9032606540358125023214149428915123230542aa853f239220dc41c883b107a48c48b590ab0ff6218460d84d11826153c3798c0d0f9e12142458c11181e1f341dd83e902c6056c87f84328f9f3034379854f0312306448a8919182e177c3da87cd02c6056c60e87010e861d743b4853506da07423e6c4c321c20c9a3dac915123211fc60883bb07ba0e6c261894902c6056c32f8c1c89a3126c93484b10e424b8c3fa436586ca1f9a058c1db016112fe0a59191082b1bcc5f241518a8a054c8e6839d082902c60358aeb074a30642828c150aaa14fc8e48837107220ec855880b1836019426884d7031e2f9460680b11826153c37991b9182e12142458c11181e0fa43f3873d0eb902c629f850524d20f6492f4065a39220ec8d087fb1072200c41b92310a7e141448b8913239a066c609814b02a205343da854f17ca305c37984850916130c6068c11181e0e6c03283bb213a0fa405883dd081610cc3c3885710610f163c3880680d7076c03543238a0e12fa035c06b15d60e9460c8505250a245448c8c15239220dc41d916b23420f141a98bf903120c8c0cc84d71cca044403d808121660db41be8c1d096f1d0c3b4432395d60e9460c8c15078a2f941a98bf9239220ec3fd806b1836141494289151232052c0a98c130a9e1bcc8c884c309ba0e6c60683df07ca0eec8da87231822438473180e308920c8c03d808107f20c1c01243c595d6472441d91a10ff6)))) (q (q (ReplayFast.packedGroup 6 0xbee60a8c0d182e11cc24b82fa96e730546068c1708e6304c032931701d605f49818c190bbe2dcc607849901920e7405a8ea122ae3a725b9c065182a304c6068c1718364c5c0be84f308e614ec2af883b10164c0c60c81b109b64c542ef883d10c220dc8b5855116e60fcc8db8c1d0e021c9436692950e7a47ea94ac5370eb206fc3119295089d46de3a48537037e13442274b7380ca30546098c0d182e306c98b80eb02fa13cc239853b0abe20ec4059303183206c426f84db0bbe1fec41b916b092e30441dd8b7307ba4c9460e8701236e3c42992c8372462035c21c84350caa0f9c991c77d2633070429b531780ca074c527531589ba13ac0d847838f06001a2f9c5f30b354c4e27483b909c60f1c1f185370bae1d348a08736a61f0fcc22753038a2206c294cc0b508de21ba865c31d21960c9a92cc4ed036547f640a883ca2c705f40d94eef88aa4452715c6330ec12dce3a4925926052bae3b0862305ba1a7a268c65525e912fe1cd9268882b183c328406595d601945278415097e134460d93130a9630342b8857300de141c22884870902304c6078c110a8602d41ce915a907f141c8b147d980a209d2268c065149e305c26884771819134660d87d9082a134425f47d99836305c6098c0d26262bac0a98065149e01bc20a84bf229a30642ef915f181e150c2a587d903321ea43d6913d2156180493483e307360eec60881bd08f60fcc94c47d995d60194527806f082a12fc8a68c192626177c8908bf909aa135c1f187f722d649b49538c1c897f305498c8b7318321f646098c1b0a9e305457584ff00ca293c20a9285239220dc41d916b0ff6468425f8c0d00de40a40cc819717f2135426b92a707be0f8c5f28c1d07361c8c3798e2b1dde12ec01b874309be20fc04444bf95d601945278c15239220ec8d087fb106e45ac5b98c190fb2304c60d854f09fe1054942814b097e2f9426f86f3181a130c037839b205249cc1ef8bf91c56134c953803b183a02243a1883f907e438a5b9c7d91826306c5b992850bea1b943994b738fb2304c5758c1509fe01945278c1708f2472441d880b0ff6468460d854f16e647f460c4b738fb2304c60d854f15d601945278c15182e11e48e4883b09fe3034037930e8fb330540328a4f0fb24c5c5b98c1915d6054c29f84ff00ca293c8e48839107642ac3fd91a1096230340379315032d2dce57581530a7e019452792850bea2dcc41d884118191f665758153182a13fc0328a4f182e11e48e4883b10161fec8d0886f016602bc9918aeb09fe054c0328a4f239220ec8d092850466245c4898c0d00de06640cb817502e205cc3ec8358a64730348dcc06f23714c860ba835323994c7e1be81caa63b03b4437531b9bb2072298cc065149e4c5e23a8c0ca62b1c8c3db5313882a2bac27f8505182a453460c53118b8a19fa8afc39d0a82457c9345203a40612c28fecc0d00de47f2987c7fb2342490a986c04107654bee1e590c0a5e710cc51b8766a5d313b40e552e38bea1cca96fd2df096120fe1b687688f6f0f941f184ab237910560328a4f15d620fc22887b7181a01bc2818c1b03ce15a42b584870902303c60880b50a8a456c1cd839d082a304a954c1890e2e0df41a352738a061b34261839b07ca49cc1ef52778a6210aa914c03b01113b3638b837d0ef91fe606681d08fc3035c08047b7907e01945278aeb182e49dc2b4856b18361f8460787f9183214143db8c130a8a02d425f81bd227a303403785df2451105620a84ba8f6f2bac3fc8c190a0a1f846078065149e150405a8153037a1edc40f8ecca52f4b8c8e647f98fc2306c41f92770ad615a494287f9182646cc37284bb008a1ccc2f983b28ff3019452787e1181e02d42a28aeb02a61fe45b987b703792dce57584f9103e4a5c25847f9a4ee2bac0a984f900ca293c3f08c0f016a305c2eb8c0d00de4bec91447e1983620fc93b856b0ad2305c2288065149e2bac23d8c0d182201bc28183bb0fc230642ef83e30fee1fe43ff87fb22d642ac3c7885f25522dcc6098be50de612ec20d93030eb12dce954902917f2054c2a184b10d9a4c0c3ac927d0c462dcc60e47e1983620fc93b856b0ad21f8460986e50976106c3ad47e195d649dc3f0883f181a11ec60883bb0aae140c0328a4f00de126c97486ff0e1e2fe40ba92f2a5d349dc2a18aeb0fc220fc6068065149e01bc2b592e9182d39e63808e78a617140c1ce815310e94c26044801502c94ba628187350e721b342eb92e909614c1e9358536a3534c1c7e58bf90e1e062439b84ef0bae46a2983cc1709ca138c39b844f0bae4c1632a90c30d394c0e39e87491cf2307291cc6cd24714bd616e869ca40b12c40cc86cd09aa481290ac7370bae0f8a73cc65f0ecd20fe0328a4f15d649dc96d8c13107e303c0648153016a39e241fc06524ee306c97a92150a9615b426e92db15d6293c606806f0c7e399441f8eab807600d4213483f98262bac0a98065149e022400a804d02ce42ec41f8eaaa60314c421492ff884601041da52158a9615b426e8c0d149e11ac22f8c0f182218fc1f990bb0852108c04c9214a5eb019460b92f5149d4bf62a5856ca5f7151489e81bca5f31c4c18486caa5ef147c3b352f5981a11dc17d4e799826303c0328a4f15d63034037846b073a380473c8e9d006e0ec2979d19d0331) (q (ReplayFast.packedGroup 6 0x476c0ba819b033e052c02f832104f60c0410b8338a6270de48cc8776a5df092c809529582ea07645265291a5222bcc27f8c44a52313e42798af4a50b01b487252458fe61f028fdc6790cee166a8f1c5b7076539460128c1b837203940e44c178bbe1404380855907d20eec32f84331026205460b888d0a3a1d9a032c3cd09dd018e728806500c6143c89d8c1a864712b41918412a29312b4861d1e30e49425605a8f51873a39ea7a6c7e71011305e3fd87f507c605bc60b47a58f4a21ea728c06303ae01925f2c6c30df1018e03280631836470c5f24c1d8c7e18e41d94c198132031260bc05f036530560c081b298271d243b04c118a9a464c25e86cd07364b5a208c51f0821303e40587fb25ad30368c585628c5f18e43174bf987d21f9a5bac04107612da627681ae949f14cc21449198082245e2dd83b4922b0eec88a48eb8a221f862fa87388f6b14ec2798467073a01aa0d1c7b5096104f61da85b70851018e031814b0346303460a8c130a7613cc8448839227a42ac93484b1073a303c60d92450c7e04f2031cc0d182a304c29d84f300ca018c3f08c0f08ce0e742af8839107642ac3fd84ad11d630640d5805f07ca179439187af01060ec47a648eb982630343f08c0f073a305429d84f308ce157c41c90ab095a1b3441d87fb00c623ac03247e180c6303460a80650fc211d48fd8a4e9227015411847e1983615440d1863f00c6303460a8c130a7613cc032855f106e20e4421923121561e8448984ad07362bac60883bb0356017c48a8a4f0fc202b448c842a9227305460984f30a76157c41d87fb106e45ac60d81a30c7e018c606855500ca245c48986cd16d2306436886cf0356017c3f48c1d0e021d0c3b3929121e61c8c7a84b738bca499a5b4c5510c7e01948b7875917f21d247e58c1c922b452403240638346303460a8c1309e6422441b88391076210c918913d0ff61e848618a4f08ea306c48a8c1900c60e749228c0f0c7e04f4405839b248a0e74607863f15d630441dd8919085602b43f083d90e4a1c043f48c1c92330f9c0bcc0d7086904f61cd8c150a761b3425581bd015a01a693b876080c7304c60a84f30a7630340d19089107242ac41d87fb2186293c23a8c1b122a30644018917122649a425686d10d9e04f41f283dd00d2018c1dc83bb077a30440bc8c0f029e02d4843871f87da0fac1e24179834618fc2a8847d07e62bac224842900824bba09ecc13182a13cc29d8c0d0346422441c90ab10761fec8618a4f08ea306c48a8c19095a1c8c09e8c0f019202d474b413d98263054279853b181a068c8448837107242ac41d87fb2186293c23a8c1b122a3064256871f0e461b3c3689269093618fc2a8813d07be0ee41dd8c1108fa0fcc5758e51089210a401d92ee827b176c8b5855500ca063448b891300c60f4c8eb813d0fd2307442287430fce05e43b3860b100d24560328511122a24641cd839d248a303c31f8aeb18220eec1f1805f00e21ebc2fa930309da1ce2575c47d212924661f28b7500e217d43d749158bae2dd2271c0710bca2da20d1cc0d182a304c29d8065122a246460b84730346157442187a1252a293c9898be5250a055c0ae817d09c6017c03e802503724c6a271cc15182613cc29d8c0d182e306c2718c190bbe4a545279313029611cc2ae8839215649a492284b10d9a20f443081a315d63074716866116e52bae3a48aeaa62730546098c0d182e138c60c853b0aba20ec3fd880b0bbe068c23984f300ca06ac02f83e507c6134c39284ab1de14a5660a8c13181a305c29d855d107242ac60d81a309e6019448a8919252a052c93484b117ca4914366815702ba05f48b8802501be4c168d381c8a5eb188c34f5295834601948fdc1ab229302149424dd9810a06aa271c0650a22068c60a8c0d182e11cc609853b122a24642ae88430f4245242718a4f250a05f40d9805f00fa00dc6ec81c90372050c01250f1a1e218aa271c0650a22138a8dbc74923531c2c3ba514980ca373e288914889c74a14268c17d05f702140d941a3982a303460b8473182614ec279855f106e20e441e916b215621840d1814b24d212c41ce86cd181e0bec60c8c1b0bbe49148618a4f1b9e0fcc2688c1d0e0219843b386950e7a188c3ac44d189a21d24271844f236e0714272877c89c713a427193229b9f30546098c0d182e068c17d8c192186293c29d847309e6157c2ef8065034a20f443088372462125c6088dcf0776198c0d450c383a6019217dcc13181a30542798c1708e614ec2af88392156068c0a59269073a303c25886cd00ca069c0d2883d10c2210c3d0883b0ff620dc8b59231249230740e98a4f05f60fcc3308b731bb246a25b9c47307b24bd217dca4f182a303460b8473092e30446e783bb0cc60f640d4c43901e61a720d1d285182a303460b8473182613cc29d855f107a218442187a110761fec0328b7300be021452781a9034630642ef83e307720eec60883f31bb24c1422741a396e6068c0d4c065250a02145278083182a303460b84731826303c24c80c907620e7405a8e9c834701949428b73010a293c03e8083034606a402f8c1b182a303460b8473182613cc29d855f107a218442187a110761fec48a89190aa20bec1f98dd921660704989844f21861954084869b015a188c21583b50afa15fc37192490cf9) (ReplayFast.packedGroup 6 0x603186070f122dec3c385432522054c0ec8001125224b46288a5718aa1c0400287d3111244f485584b10d9e1b44391800309aa05c40b98193005615642a181bd005e02cc1ac87f708ee0f8a015c5590a8649a443a881b104602cc3dc936c8007054c00187430a86126c0cc806700c201bc02587b3103600ac934404b8ab245ac8eb87670cbe196c0f6402b8e86150c24d81bd016a03ec07c8359074e1fc442b890d10ba45ac09f835d0ed1001638081530a86480c3808559125a24a40a985430d9e1b44001819b032e05c40b9806700de00140de936d06b2206c93440058e8645843d940038e8615642a1849b0f4e1ea48b587e7227a1d9c32b81bc8003018c94887890c0e2dec0ec80970a86054c8448839215612c493485a90fda1c8c1aa8721072220ec8d087fb101644f441b916b0aaa126c3c1800302e205cc3a1802f037a1f9c3b38001000a15e444c80b50cbe46e43f740038a86054c8448839215649a441e88611076468489e88370aaa126c0cc91d707a2012c0018479235d000e01585430936226403a87910e8600bc3ca81bd0fce000c20080b68f07150c0a99089107242ac25892690b5220f4430883b23421fec405913d14be11e48dc81bd016602d41d387f110ae243407c819902e205cc3c1490d8d3e442434e47eda11220e441d91a1227a20dc2aa815310ee065c92f84d702e205cc01585df0a861e0c48d802e8f070e4452f893f037a0d6605a80af074e1fcc003409782a64a442a19089107242ac934839100c61e1c3c4860716f6076462f8a5b012e24cc2a18153211220e485584b124d216a441d91a1227a20dc2aa8329037a02cc05a83590332135c0b88173005d0d66036806f06b20e9c3f687da812f076452d8b7b18be24cc844883b234220e489e88370aaa054c43b819709ae05c40b9806726d900be1c8916b0a86126c3a181bd0fce1d9c017809708021e0a3c4c7870c0e4a4403181d90f122bd457c8ae9144642243828479106e210c41e916b0f422184573890d06f624da486c90d234a2bf2486c38505ae2314461874923aa24343bc87150e221bc48fd859b15e2183c06b92190ebe154457751af85ba46ba9b1c0a3004924363a4837b0ef219549b4478980c61e246018c512642447c43d90db0bbe30923c4c15303b2150c8448837107220ec41e913d2156202c3fd91a110c212c493486cd072216a49b1935f26d611e49b7875b0c4646fc4868c070d9e1c8c8dc81bd0d2a02cc05a93648caf02d4057865f0cb6195c3c28788a6df0764844883b23424dac0a9936326be150c41c90ab24d20e4489e88370aaa066c0cb84d702ea05c40b98067121a4db68b5854309361d0c0de87e70ece02d405787838cbe195c3c1536b949a4c8452d5363a112150c0a98839215612c4366883d10c207643a4837b0ef219549b1936908f24d9a9b4c75b070a188c16b869aa6cf29341a98a5aa6c7054c41d91a10336065c0ba929500de2fea9afcc5f2642302a97ac5ad0eb524ee399875b0b5a1d6c3a4870b0eba1dd42a884148f0f018c30392910d0e1e1c387837703120d2c97a9089218e24ea97ad2f526be1b9c573535f83121c3c1bb933592760d2a97ac8392156062438783770696150c0a984b10d9a24ee39985cb0eb60e142d682670bf51e1e0ec878712762bd2863c6e717dd24ee601817502a6182c62a87070ab2150c24d8fcb1112222c85591a10fea49a40cc83d118491e1e3058543211220dc41c916b21561e1c258815312751e1e844883722d6182c366878712772ba449bcfcb15f91e1e8448839227a20dc8b5860b0a86054c3c38c0b037a2ff42a8875d0e7a431a3efc5d705ae1a7a3c3d089107242ac2a1815324d220f4430883b234244f441b8555093605d40cc81bd0e664d8c3ad85d708f203e497a460b86f64af2303d2910f0e312c3ef8c530a86126c0318555211220dc41c883b107a45ac855880b0ff646844308afb126e24ec62e815303b20ddc258926914ba1b3c3688479237221bc05980b5074e1fc43038c610e021d0c3b387e70c16196c403460790ae1c5c303873d0e8e1df4403862b0caa176434a460790ae1f9c16e93350d36181c31553358c16197440347df98a6422441d91a126be2bea3c3cc4b15f64a4499b8c5300c60ca40a985430e3a46c441c883b227a42ac3fd91a1096249a41c885a903b224dc52e8479266a065c0cc817102e606f405980b5015e001c3c387f30fbe0e9c1ac85e30f6d4cde9488c5302a6018c8d8883b234207646048a5d02ea4cda9b2c3a70cb6195c2bd87eaa6c7297c528870707a2475a9b0c2ef07094d7e604932118b94d76292856ca6af1b9c1c2923fa6ae1d6a8bfc74922fe1c2c91f8774a40b20e441d90ab0ff64684902523d86aa48f29add1db0f4d4d6623e844aa6af1ab4399535585e20e129a9c3cf0e554d461a78c06a69f01c4083534d90864d2e3d08106a693035c21c53478a76157a9a2c675088d4d0e2eb869ca68317148cc51b988f246e299fc06f0bbe448299ec7770ef6492499dc7390ea21d3c99cc5c50b5e166a99bc199266b01bc615533385ba404a998c3550bc20b7c997c06d04bd1fbe3f783a6a65b00fc10a532b8e0249b2994c5b50df54c9e2da93258c1e166a3f7c7ef0f114c8e40387f1074d4c4e38b867926254c6e1aa85e10e5d4c5e41d91a1106e))) (q (ReplayFast.packedGroup 6 0x102a74bc5491d2d458627b8501166145563318d86a2a345442b884df09c2466a3d2c7a50e594546294852706f64ba4884c37b0eed1e562a48794a1df32c42ef8c8ca18f150c0ba9260a14719043ad4e97891215ca749c50500de40a2617c39d1eb9308e2c78650983f0fec29b43238a820e741914aeb853a4324153493ba46210da49bc641054d24ce2de8214924b198482f43d38bbe48821e8c3731eb1067624d83d11036208c85591d70f1e21cc0ce83d30e552486320829e898b011487744b380de42021e8c49b098a12cc1e8819d0f4e1e3c8eb887d26a50f461e883d923ae21c4395491f91163f2a48ec5c90b8e13ba48dc53b0961243648d890d09fa14142808b32923713cc27c84f5166524365a784ff1b21230e2d792f487c30f842af489b8b720a6c10a489981c6072242bc7010e0a2a023f8c39d24d11fbe39491350abd1fb624085728faf0b8c15347d18fae22423cac4870ae51e4628a8787a3b23f2a390c4790ac518ee27e886e812f018c000809703ba311c5798c45189618ec5f68b7b189a0ddc9ab935518921ebc1aa802e8c77076452a8c010c7631245f6853f124a249c390884518991c863a4837b0eee1de4388862f22f6195e378875a8c7714fc5f68c010dce1c8431d873300de17d487287ae8c771d6c31f8c2f08ce308a2bcc54b090e18fc9809168874f18fc57541ed8bca39a204bc06303ba025a0a8c0b52615025e0008063012e054457b8af503da2ba41d38ae716f62bf4373863b15f10f863e88836874f0e9c57a41ed83da2bf42a183a715ce1b9c4228af8874f150c3ad86230c7e2bbc844883910060764511846f016a104c1ce8aec83db230c462874903da1c44317875b074e45ec3788ae6874f0dec3bc41ed86f647520a8c0972522018c2bc865702a2054c2a1929107c21b3425888230f1e07b41d38c5103b20ddc52b93550f5e196e1aa806d032d0f860f683a718a2054c2a1875b0c7e30c40ec837714ae4d5405a87af06aa01b48518196874f054c9488543184a431c495892f0e66175c2fa85e90bde1ebc9358073242630c41ce92691042208c300878f237a0f820f6c1532522150c8aa81ec82db154431f842282d305b4006816883db0ddc0ec81ed005e0e149aa875b0d5e1ebc31f8355019230d49328a5a83db054c2a181d906ee4d5c52583a717cd05460a9854300c607b4601817502a231441a9932122a21ea4366913d0eb6076431f8a5723ea30c20a8c17502a20d3c5f787af096f1b9c9714151925624bc0a9854322a21b3439985e90bde30949358151242630c20f6c1530a86018c32d81d903da135c0ba8c07096e480c366875b0c7e03245fe8e9683db054c2a187870f0612dc3c886cd09624b7c41190ab0f7220e40f6855e896f301c380835521121ebc41b82f122d60e141b684b68f230d4c3ad863f253230d23c3d36710ed1e0e0a988768cb7054c2a181d90cb605d494a83a70e421b9c5f1465b82a6150c32d83a70e421b3425892df2156017c03688390f5e157c17885f508a211bc84c86bb0d7a09ec2e8860f0c7e248c8a047218e6617d42f485ef0f5e2fec48f891d24d601b490990e508de307a32dc65b0dce292a32dca4d0e6617d43d7834f239a1e9c8ed88531499195e2bc92910002018c62786570c76315a32bcc4f02a6150c0ec8a59074e309a2bcc153012e4a442a1800100c615e432b872116f6315462f81d906ee068c5bd8a5f0d9a0e149aa875b0d5e1ebc31f865b06aa48ec064846f1d251c860a985430e4224bc4958c0318a231540ba83530e0a4c843a491510f4e1b348ed875b0c7218bc8ea877506da45ec19b8301232d1c860a985430e421e0c26a817518161d241bd87790f0e195433a86cd17fe12c423180d7259e206a3c1c54302a61c843c184b125be208c036878f0f5e4d7c178878986f60e123c1c54302a61c843c1837b26be468441d90888f071b343c38c0b18be0d4c3c147878e921de41c286a50eb51c860ec889b113a4a5452f936722a20dec390478382a6150c8e6915123421b3441d875b0abe11bc32d4721a3aa1b34317875a8cb718fc61c8921124618bc8ea465780c6000494880970af2195c497892b22fe315232bc0632522025c0a9854303b2182c52f83a7185915e60a98543189e316c5bd8749180a05d43058c5706a64c848a887a923421b3489e90ab107649a42af875d0aa230cc20281bc812f018c04b8afb2522314c2bc8c5d0c771c048448607906e16a68b5926c8af3314c0a9854318560e9c0ec8a5c874f01bc420847524090d6617a838483db03ec0de413f869e410204bc09715f502de385877725721dea04bd2910a8600040318153266e31646298939127a31842aa871706f21ddc3bd85270e7a14c43a7867522f6310404b855f08b630aa04bc543093620dc41c87e7227a42ac1f481bd24d230dc056839b0c7610aa033c5cb0461000603181dd000101861aa87ae8097002c044402f86e64102002c4f50815000603192910c0e0004622853f0ac220dc8b5800518022dec3e98c4c800b4a44622853f000a31242b0883b10162bcc1a985150e0a436c36685d70bc21ebc5f69317070200ae1b79040800b311429f92910d0e158441b916b000a00ac387924f06ee062499a402b989a3f2c6004005a49e24ea000c0630c0e1e245bd800115ea2bf4001c81d2111) (q (ReplayFast.packedGroup 6 0x1c441159395002a2fac18993cc97d747542768efd0a5207425a0c6cd24c525860878127089121a63a487791c9e183c5a0896123aa2dec43491bd17d64e545fe48699c9e21a418086f10b720c7a7f8c00b0036059a7d1c009002a059a727c86912c21d243af855116f647543bc8b410eb6152c3788e4f17d61c445fe81f117124d549ca801923f6125c9384e4f97d64d845c48bfc8fdf13f423687ee97fb0d8c7d14b898e2a08aa5a0c35d16822ff43a4877912c20e149e08e4f11862e22727d1d50e921de438a92bd0d4a17dc7fa4bfd9682258443491d50e2a1d243bc92bd0eb61bc45f5838517fa0bbc17a93b11fe92fae0f9861b17d60a1a5fec9610e921d7c2a880c90ef22dec74d93c117f92d064b087490ef22dec5a0875f0aa24f0472780c91d362ff65fe832b06c63fc2727c961070a2d04434875b0de20bbc3d78245048e08ec7c982110072393a5a0c38512c247543a487790c1e4f3c1778b40a79f0c043a4877912c20e1430786a510d20be41c393cd0ca215443ae86f31f17075404b4b4196821ebc122823b1f154f3610486f1063d4f2e50585df13a546f600b801916dd2d062dc8b41042125863a489610ebe46f414783849f470d747d153b585c60e12938caa506ba415a4b0c961070a0a2c8dec35d06c63fda85bc29707092586434830112c21d5c18f4961860221a48ea87490ef21d6c37889611682186c152803d063925863a4877912c20a7c153861b23792e0e50389d308ba27ba4b0c8690eb61bc418089610e921de48ea82e305d60ba45c182a50c361a0c5f5c01f16dd2e0e5bd91d50e2a08ac434875b0de215442a587110e921de485b80c7003e02648fd8b828f9f13cc3e74b83954a12547fd8fd3057e3b6a4b0c551003a003c0f781f3249a1d5c14f82a505d2031a434d1d50e221bfc95e8b7b10d214e42a7854b1706161437d875b121219041c282e312d2251c4b088ed12ae25925c1c8690aa2152c2a787490ef24af45c1867526aa0e1417582f50f5e292e5f68a4b17de2fcc5f48beb17ce035c9384b8390d215445bd8b83070a0b8c177903b26d72f8c5258be906de4daa5c1d3b523aa1c5495e93b117063fd61ae8b8986c63fd25c1d2bd170632b45c485e31911321e3d0884297072e0c5c385e5190d2e0e2f085df17054f260ea81caa76b1d243bc91d509da1a0c009800b003e028c859511d98d62dfc2f08c689d3302d4084495786a212ba434c7490ef21d7c4348385051e4f02434d1d50e921de43af860f257a410c434937f113f07541c34869a76a47543a487790ebe183c26f92bd208643445a0875d0e2a2dec00e81ef10d224244b4889f0c82192c4b280c712ae0a7405a82e3223a23b42f0836f1d314ed69da93c785d20e129dad1d50e921de43af860f09be4af482190d10e2a13a49da87490ef21d7c30792bd208647541c481df12124dfa9dac6a50ca219fc23f83f3276a11229e2c47b0ad94f0e0f1913aa763230c2fc4efda3aa137c3a48779257a410c3af90d11df940ee8ea84e509be1d2495e80c90aa240ec821537f89be1d242a7937f21a3153c37790d109754dfe9bf801f27610da61b48f34a783186c14253bf80fa00929bfc54f0e922dbc377937f0eb14ef61238f6e895f13f42f084af0ac14eee10c8f24a76f09ac107502b8df64edc354902aa76f1bec2fc902aa00b401415582bd1f51401680282a91f714ec626f8b41276e2dbc00c93b0a077027c9af80c4a05740ac81d872320714dfe26f937f097616dc9db53b98c1e03149da81cea76f00840118b6ea76b038c33f53b3807a05aa5a0c00f00222dba489c5d1122528a6514846f08f22d02514ca2f08da28a29d8c165004a0e5425e53af89fa15829d6cb0f0a7e46fe8df8560a5431d242a792a0a75710dc28b855ea75314f42af53a786f64a3a9d2c53d08da157a9d1c0e701ca00929d0c099018d4e7e0379376a73b027406351a389fe11d40378305234640a29cdd18b2361011e021804709794e662c585910cfd4e5e2bf867ea72b08c438a85d10ef94e4e8d891bfa37e20da950c75f25421d729c8d01f024a3a3a87fc80b234243fa9c7c8610d35146e28d8432a71b146c21a538b8a0a066a99fc505267d43fe28290ff0a294e2628f8432a70f202c8e050ffa1fe066a9c2c6c50b6a1be29bfc4bb26fe46429c1d08b0ebd4e0618686c90d8e1dda9bfc04502c94df639491d90ecd2f969358be4a6f7002406353798baa08c29bbc0b508d604029bad091030e0744859853326e70f24224418789d6061c224937187f200929b7c44d089613ac9b6c53303a14dae05a8e9aa6d30acc79453678b0e17da9b2c3750f194d7e01e804109791e3633583bb07d21e343b7528fa5724a3a950c7490c5e4a82947d28f26a74ae40e781cd030e42c299bcb6f0ef54cd6040807b0049226e01f889aa653026407444b388ea12ca985c46107c14c062988422a5eb028c34152e98a2a44d48d852cf8792038422441a382a614ec27f81a2a57306dc0c181ca874b06dc1d2508d8c1e423294ac5512523192c3af526589e64a62930c1d90711213e2f380750f26213a92fc1b70a6d493e01a80c6a4771154902c3e9086d480e14f91f5854e46f604e8288a37314fc422517f8c821d7a821d1d50e921c443ae93290ebd1afe0c386be9e0711a41f483bb2085102e23483e91e06) (ReplayFast.packedGroup 6 0x17b42f951bd8b8a185c2cd511d8a1a1c2c99e50f38ef64cec3bb50cf8a1e44ea85bc5050f0e436a1dbc0410b6e0eda846ca8b1a1e11ac680504380be042281dc26d042140d669f866b1a3d40c62e5822aa05f16cc1378039042140ae134902aa05b0c6c39a502b8b96014411750059a8219ac6904ff58ba208aa7f5c05504513fa601b808a9f77172c7dd4fe780a208b27f2c05104513f8e0288fdb8b9608b27dec4fb19fd3eee11680190b353ee613280511f6f17441164fa18c6e166a7b8c61b1ee13e2641b8f7a9f0f1ce439a85e923013dee27993469ee317443424efd8ba2439a765c5e105b60d4480743358a221ce2199c33509ae0cca748cc0506a2315a744c05b00aa1122313d0dd0c4d3a1e28781e123553a0e335876a9c9f0eec22d84349c6b143c0f181ae9c6313f427d8d629ae300d408593a097fb2ff46a4845b1ae1303e2368c0e9a87115c22e8d46981f11842398d4297fb11542338d4e9713183c3264a4b888e113c08a849893cb14242a786e5097525ee33983c7088d25ae2a89306924f16c401d83b4924712c48529252864713d419149118b5a16d4398490389f6116c2af40a18286028401248ff89f60c1247dc59f21e5227e24282ed0d6d225e0c4837703b2073a434c7050bca1caa3f7c5010bbe303a263c4610cbe131c3b384c909a6157c8fe8432898f22344478815231610cc263855e8eaf142c03f815f035914e627d847307c10a168fa8284865f1cdc0d8830f80764b4a065c70126f9009e175867c80032dec95e874923aa1c4406580270b06008c00880010ebe1d6c2a7854b0aa21bec1879355070a0bac17a821106261d5c18e430fa3aa4af4000875b0196009c3a4875f0d9a15442a580190e2a1bfc5bd8869045e4ec429c8011003e0e1444f82e9018e23fc187898d13ce240c3f788b8861f007c00880c7061e23c448088fb065e225a187c01f0022031c187898b114a25ec2f08bfc861f007c00880c712ae0d444f2830f116d23fe5038a0b130623fc2f0890f86a208647e3489f8a7224c449a89110f5e255c497486980021d243af854f276a0e1c04b91d50e9200043af852909da4f223abc14b1246249c4979265113900068ea800109da14a49e480010a9e0e1c04b80010a9e032c01380230022059c3ab886923aa1c5438887490ef24af45bd83850046160c1718297064e0c4c815896a8003227c000430f816a086474140018002032c01391d50022164401185830e224af45bd8313061e410c4878651216e059c18e490f8e921de4352838491df0a2414e430f8196009c8ea87490b2247449bf4287850e3e3c7bb82431c690a1e1438237049e38fa143ce5304723f1a000c0cb004e164400f864b050e192c3a491690196009c8ea86230022007c38a84ed0ef200049dc81d9018900063a491690196009c1cc8395084a114400042bd90c220f2000c0cb004e47543a480230ef2195438884df257a2dec4988935057a0c3c1c3838523a20b5c0008927278613dc2a1892f0abe4e3c41e42bd90d23fbc1af9034819723bc15e91d50e2a4af417182eb2762032a15ec90f03e607bc007801d0579243e43482e903e607c40fa90051fca3e841588fda91df07d4434903516f60dbc48742bd853e0a7432580c6819721a40f981f503de07c447780cb1ef63e1c15e8f7091df2dec477836f03ea21a481a40cb949607cc0f881f50476032a525c1f303ea07c4525459d8b6e16ec3ad41fb83f6093412082591c5d07ee0fd8253047638e20fdd3bd1c61009e1c291d50e2a1c440fd80270b3a422c3ad85bd17120a925fec0b51d491fbe05a82191d0d0cbe05a87ef1d0e0cbc74d4b898e921d7c294877923aa13b434180a303a116763a481fb17fa2e242ce4bfd8aa219143af4b8983f61d248ea84df21a23bf41c34a4b9fd23ef415e902e92c31ebc92d90cf18ad16760fd80270b3a47543888b7b12c22dec9b549618de21d6c2dc8fb705f116763a491d509be43443bc92bd22d219d49aa86a505d60bd43d7875f0eb6152c3788a4a81973ee41af8fa0804f1d24013916905d6032a013c74923aa07ec461859d0afe2e2438a871109d21de47dd875f0eb6149437885bd12c20b8c174828d0cfe009c2208b7b270221a47f78b7b270221a47e082bf1d95009e4348b7b0e921d7c9c085510a4a475427492bd08922ff404c8e4f004e3e247f181ff1d220d7c3e08609205e21647444fe39fc63f947d08fe9065e44727ddc57f0c8e42342da80c90eba043c0938525089219fa7dbd3cd17d70c9c557c145062525868ea871509d21d243bc903b05ea258433f41fb971221a48ea87150e221d243bc92bd16f62dbc8fd917b0c06183c30d875f0eb6153c2a5855117d617e455781fb06260e1c00d800d1dfa393e17c80c7054907ee55781fb1d223f9c2d3802d03fe1f0442c862b080e123c5fe41fb955e393c5fe90391d22167c74488550f7e3f9c0fd8fbb04a23eda7f3cf8706be3dea7ddc23b03f53a46818835f1fd53a262cf86910c49393e24a81271d220d7c7444aaf955e0e1c7278efd85d2077c04b4e4f892a2a945fed02d1f760af47f34beba3aa1d243bc8b6f0c1e1d7c2a782e31f160e1a5c4c86923aa1d243bc8b7b17d619b433b860f0c362e243af91030a9615449b08495154a40b41af8fe697d747545b7874923aa1de45bd89130e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x31a888d1110cea12042928527088e13a43ba491588a62452a75c45d0d3950062a4847b28024712a74c47b0add539e287856ea9cb0eac9ef432d8d3a0cb421c54e3891a15d296bc46925ad53862f085df1741537e3d08822a9bb32e41a88ba0a5af15041ce85df25ad536e7478e4d01da3b1aa6cd0bf03610ebe2db83aea5af140496b54d7830206c2a6ac6f10dbe166aa69d48d20c9534624092daa99f451c2fb54cd815a0a728a4c4f72291532e3668724a48f11a4923527b853e0a74311927aa97f4384a5f83b2a5af12b441090ab0c0221cc96b54c98c3e0feaa63c459213953162ef90daa98715f433f510b8a0e442aa60c46b021152fe2db829ea97b0d4c63154bb8296496aa5cc50726be51faa53d26b294d52de2ef8c70a96b175c13c51118cea12043f691110ad913362668800a96716b42fb451784020b9428b54b18d9a4c6aa57c201126d52b619385b527e103860708024a9571d248bf40e18316088403d80e129530f2402e54a78ebe1d7436e908aa94b0fa491887e72947133488a54a1807e511aa4fc231078e1744227549d8b06162c2fc546b8afa51aa38dc58b0b2a1c6ca09549b8b0a16342fb54998b06162c2fb50fb84e643ec13e53d98b160e5c2c8839927b1525e1a583430e260c4256dcadb00e228aaa4ac2e307191a8e3518774a92701bc716549180e639a2a47c08f1c5952362ce83aea9170d4c63653b1a28e4ec2a44c0430425521e100832697d72fac18f54858afe16043a95483828a0c42a40c7190e26422a328c5850b261942a3ac5df28e90166114822b00b21752a3fc50722161cec92d547d90e245ac8d2547b81520a22611c5811845145e03d822104e5104e0f781f30539103e2078517082551e62ef90728f9b1bcc3e6547784fa09cc2e5908ea8cb51941aa8353172951d616e9220a8e701b42f09120a8e308043eb546f979a0b7c55d546d8b72084a326c6150c9951ae2c3864ca8d31854144546785d60e32a32cadb06a22c4aa1bc4e109be0d24a069436a8c70134043512386f2448aa15c705285551861aa8f54a8bf2224936545d85be2f1aa2cd459053d516e13a942304f951662bf8284a8af0b7451654558e2e1deaa29c5b50b6e130aa28c5810b1e1932a27c4f70a023542902c66b01ae481249dc3e901ae24eaa26c4552751512e17a838aa893438c01254478b7a084aa22c623054d510e242844aa8830d4c382880b0faa145419b86cd06020c82a1fc3c9089d50f63a4875ea877085ca0f5439853e1d341425437844200923ecc7d904f950d61758384a8670de41c2543186e60f82a17c6310b3550b69b582010fb31f64044542b8e0233caa14c03507060d2c08f942784ca01440454ee588ce0e74772855ea84b1264225542380a208c2a10c1ef06392a762338a9ca83f14140cf872d00be175c13d541d87b20422a0dd0bf035914662ef85e11479104628c84109e971c641e390c09e5f3d2c1af8f2ea8330fa41dd9402a82f1c143808cc8a82b08041395413872e128c2775411817202f40124b6989be2da2a07c17f00b950360fa81f1069148d626e9234a817013401a808aa06f3fec1b190368e5f126c2a08800830b06141ee47278e4e1324397515f88d2177c8af54098eda28dc902540783020beaa02c327063a1b1418954038e021d0c32f92f2a80313742b753ff890615bc26e84e108924ff629981c88fe315043f84fbb83e23eea434c35110d1255e3828956a47b141491e52a58a0a4a9298dc505263544862829120814b1494052515f89ea457a198c4f506614fbe28293ee97fb303c5fe4d4388c2350a8d2c70723491f3e29d87cea1b7141486d50298a0a40a23d1c3930f450fc61c983f0a3eb16ec8fa53c58a924f129e4c17d27914ede01c93b6a2c314148b053fb81460a0a98fc50d249107f60c4931e83d307a40fe482f851e20ba364c6c70b1e162433f86c90ef901ae279853b00d5496e283925aa787143c9e1515183ba45429fcc54b1dd54fde02b90c09c6b060471a5371889a112c1e49370a7eb157423993f3907a218434f44438e2a1c448cc917b0ef110ce22d83bb08650296052844296ef0fa45bb53f1864e0c7436286f6a7df1c141a9872a901b11bc209880d1ef54fb60e9817d036645c48f04e4f87d2393a9f5c4a3072e144438584ee898f1d0c26353e98dce1d6a9f3c22d06914f9604285faa7c7038c22753e18e0e14e2943c39507324a1a9efc5070a8e12ea9eec5490ae14f6e3858334a0db0e542ca85830a1612f425d81610df11a3683690190d1a41ba9ecc67d089d4f2e1358210a77b14d43af48e191c2177c46a482da796281a0fdc1fb277a20b47bb824b1c7d4f5e17885f504f54f56174838ca7a7122c0b653d185e20e32191c46b06454dfe38b937ea79f11f40b649dd88a205b44ee845508ce273a4eec9dd08b627320b6c395073205b2406c80d10794f0624293c0a79b0e541cc85510c7e10aa9e0c399072e4d129dec1fb1c963e0c11c8fb0a77314448bb539584da48da9c7c50909794e0628884a3072e1c3c9bfc18109dd4df60c4834aa6d70804171827ca68f1b9c2889248a6770a5c3ad5307933a0e744d3527184020c7a06ec0dd07f21122308cb890c9a18443ba440b87761514281839d02a649a4198881b2462102a932c6550bae1ad292dc547097947d625c83b48be7) (ReplayFast.packedGroup 6 0x15e42989584a5e719ac97950bfa17e54bab0cc547217e51fab0bc6eb2c2b16b439956138176030c0124bf988aa4ea45fc8836a6470e4499154538e161dea5d9d453098610849864adb95b62ecc039806d15312b6e56d8b30ac2316c41da560f8a1e15d2b06c35d06c63cc29b4c643084d3d06b068f4126d23adab06d60d05760b2c791560d9d660ad4757560b818a026c0e456098026002c0454f0b8026002c0434031806200cc7855607831256b4b02c53503a1580e0f091e4a3a7140c8e9560181d601bca4755ff808a1092afec37b000157ee07184852b9557e60269328abef05f40d993ed022a57d60db81c8abe70ddc0c493c903aa06dc050949709be439c1a395f18b120c42af7c1e323c94ffe24193fe86d305fc0e980df0391092e1b48f58847308e41258fb48b7716ec98655ed802a006c07455eb922617449cc86810cfe49f42bf9198abd3197cadf55e783de07c413955e5853e1d843a68288abc7077c9ea55e1ab6a577e6438104a26b13f42ef855d226a1c92aeec1d502fa1c2c8cd55db8a2202860d981af009a00dc05055d98072575e2d98212abab129c250816aaba707548f355d18e021d0c1b98538a0b30dcc3309058ab9f14fc29c541b8a16057ca0d55cd8d8a0c32ae5c17d22e2072409c81b723c1522618d9488ab93028c14444cb899613541f155c780e211ac73255c5a1b6096481455c38a0613540c983e296db142c5b655c18de6489a6a7c4631a9d56fe918916b2b55546e0a5951aa67b0de438b8509267956f610c82d2ab071c34384859b2282560aaddc675236d4e3e28887348df31bf49c786f89eff3dfc7c782411ee556e62ea8064ab6f1d248c455b58a7a11bc2b14bf98aae14f45fc521987d2116406b843724aa4862609c54f182556ce0a18164ab63128425286fcab5f0dfcad3555d88ea5572ad6c7170ef956ae21c843709a64bda9ffc0e327fe076c2928529089256a627581c888771db451b843aab4f05f40eb81ceab4b30348d255a381d655c468084771a5d56862888181257e45bc3878ad1227e44341388fe30691567e2468e62a40f481c0db93ecab3b1c2c475547b83be501aa27c1810e1e5032850c6e90a1242829ffc1db27fd21a62808868814b14cc052491b89e6246a256c4f30959502e27e944e8fe313d43f851038216502a30fc61f28f5440619f910122060a22608c5011821490e2a79242a1ff0d4c87f419d8a06067260bc457182d1ede28187b6835311940d449238a86248a271c50109c51e36229878ca6cb1c1c9b241878306061a8aec4f522b94b7e27c92dea2b7114c8ad440b88ae102a6a7c47908ea353aaccc5092b31566e18b86c50df95666372913eab2f107c3b0559584ce0bf247fc47511fd564e0378e64ab231c3439c558f8be609f25d9ca3f00de2ecaac6c5b50df939c673880f91d89556e366884a90a70d3c429543f87e650fa7e8d55b1fa2340aaadc4732ab5561e0369586ab1711e494255898a12464a606cc0d111d439603990e4ab0f0d3c0cf55858b76108aac1c5ef0e65548e5448ba705be548aac0c5a1078952f6a5e8b00a5ab0e7496a557f85b2041aabec1a504f5410e0569042aaf72a0c2318cfcaae355c454184791a0555e62e7867eaaef177c34a55758856109c1f98496aae711d422d8a86aae311d42398a8ca68b2ebc2f28071242e0f8c69083b9268950860fa9420aadf2a448e18a88aadb0fcc225556b8c961d82ab4d2cf004912b629d84acaacf129c2528312aacb0fcc23e8428a6b30fcc9ac5563875a12f2ab0c355095d557e02f936a9ddb01bc776555d80de041aa86c71706f21dea9f7c5d727dd4d161f9847d2689526e1e38b709fa311cca4d4f959076202ca864e619cc23e5411c8fd0a187430c258555b88c233f2aacc2db2441555e1e384eeaaab1d0c39755239a4e548c5d3525989be4962aa9c5e124cd554632580629b6f1d249098db70ee9553e0a984b0aa9b54140315525815a5492a82c64b01825412aa5c15318ed5526007802102c9551e2349418aa8b521c03155438e9249d23e6c14b0f995506200872eaa7f11a4781865f07d20eec40992f30a3a1fd2a9ed0e10985110e2218776aa7711cc2368cfaa937116c68e5099a9364262a9ccb0106aa2e02a9bd1472966423c3ac5535a82204c28fac04523e954ce26e8448aa63195493cc5df24f154be25e873b232122163808884a9df1544060864b29dd54b6021820e9c574be4715552b9c5a3c7c11c8f2aaa53052c437552783ea07c41a65525826204ec06684510869548e2f0869caa430af434e51c78a96471aa8fc6f32215547689d84df23a9546e366910aa3ef1bcc8fb55198a9e1f32909c7492425431686291c0aa2f1a047b55515829606aaa89c64305da0a9aa88c3bb08a60f7aa87c5b70b6a12eaa86cc71170221d4631550b807a059aa84c2ed00c5541e0608062aa0b080417282a687430e841e255038a0a0d4c38287a4a17311fc85c436986d23d22a80c3531ea953fe2ef85e51755352e6a5847308b636126a5cd5308c2352aa7ec46719fd2dce8c5890290eb14045b947c3816a0e7443a413d827a10920f5c7c303d553ee04282e5036609f4139817f00cd53e6041815d035553de24490d6a9eb0164a79c2191e5553c637a83ab098553be1f9847f0851538e28794e2865b198c19654eda6be)) (q (ReplayFast.packedGroup 6 0x4eba003ccc3000e301226ac74923a1001e00383df85d205ca1d6c81b246224520cbc5470a0e1bb49ef95a7256905ce0ec838c82e3150caa74007a486330c0b881970a9205cc1d68cd9199a07740038b79162e29ec41f90bd19be33bc2a1954f104230143009495242e2e621d6c54908f633ca0cbc171000e2de458b8a7b19a6065cb268cde832f054c27c892282e72de4b228b1682e331a4661800716f22c5c673853f09fe472441c90ab2a9e337c3e68cd30a9a210c3d0883b0ff629ec0b98171199a052c0dd806f2ca6130c0848cef07360eb416b83e50bae17945cc942d180905ce0038b79162e339c29f84ff239220e4855954f19be1bcc6784171800e2de458b8ce70a7e13fc8e488392156553c3e6883b23421fec89e8a7b13122614666806f0332065c26a817102e6570c1ef85a3037a02cc057877f0fd60ea2b29c6ed2b111f360038b79162e339c29f84ff239220e4855954f19be1f3453d564f806a0224b25c013018d59162818cccac7711ec21255558a86054c0de4007800e490e2288a7b198633c4b1d8ce70a9633ce0ee85728fe714340ee8574800f29ec921800719be1fcc673964b19860334366915119e61564678875b21925554080810705ae5912aaacb79162e13e40a985432aaa1e62b25ca7b16f22c5c0378ccc8fe7592c003d243019a29ecb278ce72c762de458b84ff239220ec42187fb23421e8400387cd19a5001e2548b79162e26244c283fd2ca633340a5806f0202065c0cc80b3015e13540b881732b86001c1ef85a10fe60ea2b29c6cd16f22c5c2a69589199a33bc0379272aca3077489d564f9986593628381dd227633c2982c545016a531a921d24319861b340ee964d19e244ec2709304ac9b152c678524394f6339cb1d92432c97337c5bc8b1702a614fc27f855f107215546619555aaaa3012921cce714f658ec5bc8b170a7e13fc2af883b23421fecb258ccd00de49cc677924319e149ce939814b032e066439195c28f9b592c5bc8b170a7e13fc2af8839227a31a41fe92530f9a33c2b25c54f19e159262a78536ac8f422c9f4563b88ea3332b0cc511240d2de666189872c75262e0f1850f02c258640d54987930e262c6788c69180a2de46778511102e4fa438687092115590e04181b0a85714449f64b798a7e590c67984fd28562de2aaad0ab096249a43669554956f1b9455b5645815a02d46028cd30c960a8ab21ccc32bfa33c2b20c511010a478439c8735094e16bc48e85faac7f577c2b1563d87361b34256563b99ce4f0c67846198c320feaad3c5b10e6146161b99184aaab44f41cd81bd19e202b403495fd19a633cc200955480d315443258068a91311043404ed782fa569a76ac5bd29113b4e0fa81f1068539867698f75048e3982769c1f704a6398270bc45f1c2e1aac7698ed69c2f3b7476a83d91c2d39ae735907907b241aa769ce1507b23b4ab1ccfd305963b6a8a2d1450d6558de16c95bcac6b05ec0ab9178ac670a740315631a7d6272ab17c6f32a3e4b6c9ef875b02c6106e2db841b07654a6e2f0929a8fbf4fa4399838d0c461f7a04dc09b018d58b600b801d01d158ae2528310ac5305f40e4432d81ae0cb2b13ca8f05ba34dab12c5e3153d55e60bf90a8a9d3014c1e653b189de42bcabc539b8cc219ac61e52098776155c281849b02a6150c96f81990d9a1e9c3d691d70c021bfc92b85d70e612aee48e83b50a1217fa55cc123021e072255bc5090a9e586a559c0e3112d1e8e0de9253015e1e8a0c8c17d03664fb40898190955b06e40e44a9986ee0c4a32bc749276118e631c865695131444385817d03ae479429185270a5213bc8d4805703911d8e0eb960e8c5f1d242a595b70ebe1d8c36f862f22f929de380913494cf1c3c1a34a5583020d1a51fc375208128ae2a494e8916745bc95f803702d522c64588ab71456295451f939b15761d0c1b98aad116528ae52a8a3f0bca2a62459ca2b06aa141444248b194ce29dc55988b31162482455c4a55951229dc55981dd1512525452a55f386a647029cdca771566454454452098a1a152c9f486e72c2e586a53bd20914ee2aec1bd8a88a4132a2453b8abb00022ae255ac37b03aa05f49e481cf23362a9e26f80a094ef2a9c53b83711f96223c8c591b1155a28aa553ca89154e2ad49048a2b06ee46c441b916b15722a24533874326ae2adc1b9918ca413574c5444aa795720dcc3e98aa7111e4e6c51545f98b8a19f42bf85f8a207576c0e74aad95722a9e9048ab714aa2a24afe8abb0e864f0c55984fd0e0214fc1f095f3154e1544b1291031559589622d8a98a2072a24afe8abb0e864f0c55984fd0e0214fc1f095f3154e192c22888b311620fcc21480c30176299c8818157004a039c9b9510387e605f40ea81af035613742249495220557ce54481d527862acc2368ab5071a0bac52a5209abe622344308a892bba2aec0ea9209156a198453393e9104a0e3431185d705ae1a5a904c8b11166482453355f39512577455d8511116622c47e587d324da29dc55a86ff030245dc47583772be607540e752098a224822b11c64127d158864448768ac3f08042f98274ac3b11ecab655a783ae143cb0e95a680b7016c1165145a28a1d3c8d4561d8142072aadfd5bf106d586e3ae87330e6a171c935558582ea0d4c0cd4579890e18fc2a5875f0eb6) (q (ReplayFast.packedGroup 6 0x106e4f286e5008a106c3ad4c2b8e9254da604c50d22ed2fd61dd845d0cbe4e249754afb80de177c23b91c110f221ec300911f19e12ad611b900e8f9b1b7c3e64a5d8d9a05c249cc53b00c51f86286870f0fc12206a448f6a89b3018c26c8c0907a2314c29dc1dd23cd0f4603184d918122204387853b15f646c45fa8189106e45ac49e893906ee0f4462c87d318c24cf404b919a87a31364604870f0a7624f449c80b72256318404b83d0910314ec57d91b1106e45ac62e888126563182440c063156a13646048bf506fa31746eb8c4114ba312c26c8c0906fa14ec57d91b110861e844408e7b0caa581c066955d185539ee41e88610d3a177c6154c4189b230241be853b15f646c441e8861127a24e40ec8ab305de4a3c669944b1882081c040865518b211849a1827c9baf2ad426c8c0906fa0b5c93084d918120df452e82dd18974d5462c4ab598ba2ad43d74c3783b2225c77e8cd2956b14ec57d853f0f5630aa26cc4d917e922062398c2a89b3220426c81d900c5136626c853b15f630dc62991b1156a20da61bc83f09b12ad629d8afb236220ec40591a1185614ec57d84ff0aaa45ac55a8c5d06a6375c4c5c1750e0a436c970902889b3220429d8afb02ea0ca4625849b09f2150c0a984d918a646c49078837107220ec3d7916b2156468403182ef1dce0664615805f073a262c61b80bf040e04c687d8130931724f449c93a72395136644093ff2cea31041dd855709b1220629d8afb1102314c52e8175236220ec8d0898b1896054c8dd8c2a9317262c62e853b15f6220462991b1106e45ac55ac5090dda49248e5498b8a762bec4408c5314ba468c61544d98a762bec8788c5d06a61414382817509b2475c3c78871239a4e2c28a951b18952206031853b15f643c462e835303ba3d5229dc0630a7630244c58c532ad224f449c9089106e45ac7e58ab518c114ee031817d1316314cab4853b1cf6297449e893903aa0ddc8ba81cf1856033405084751082137c421834b0f4201544408bf502ba06ac02f810705ae0e2aab4d5691895567e066963eaad3018c0be850b03aa06bc0b08bf4aa57058426051cb9f963182806d52b0f5d39ee615817d1cf6018c8068c6106f6073c0718c411316314c29f893d12724e9c06693c90a6a116c1dd8903106e48c421c865517ea1df40ae8b68a01b018c0be8e7b22e2262c629893d127214fc8e58ab301c630240e48fcb0a5214cc29a81b71116223c806880b231630ac62e84fb10ea2fd42af87af29f21144ab451cb9316314c29f83730e863104741888f2316240c6154e7b83be018a4c5c98b03c2472a4c5c0631316530c61b498b83c659d45fa83fd1316312c1ce95b91cf629728e5d6751d0e30dc0318bf5131656e46178c4aa2cb0584b2950f180c6077428691cb2cea567c28691ab186e1c74b3b91650aea0e7424196712b723d723a0c1bb1cf91cfe34d873f0e8243c28e5ca5d0ae215248e58c36a80705f41bf81ca899b500c2668888aceb018cb3a93c3185559d6b3a8062acf7152423d8572882b10543af56798e0e1db2b3bcc5d22ca312ab3acaed185645346148f5506a6479c5fd4e7b816a032473d412b8a86140c0958ee6ace7076cacf567195f631646258c2b081631028ddc503237559be1be9454ab730ec477d81aa97ff2ffc1a98af0a9871524af744158c1e530c20a4933808e24caad3c1f103de09d2876d0ed2b71061627a839d08a60eec0c254df82a601bc3f894df1d3155262fd942b85de0e3292fc8c30bf54036a1584a724bd3f8e1a48fc584d23f8a793c39b074f15441d34f199e4e094478c4f8d8e1a17a439c4f818f424dda7bacf75201a3f1411a8f8c9eeb55247c0823d1ee9552611b82491f5d214e0ba8852a253153c25089e50dca46cc3999129072a16c402295490e1a1c24ad9859b24d6569a81dcaaf06260c9c006903aa72b4e5418f4c238e9643e46114e239c463f94792566d8dce48fab32c6e72cc959ae2c4871906220d1a984c037261159a604c907caccf153c28486e52421599691f838cacc7077c8ef50c786a6431a17dc1df05f518863368620acc30de41a5565f80de0eec06b845f020e495421c424d9f8e09347d553418e16514c9a08776acbb015c0e8565b873a456ab2ccff500b214b48d44fa99f3e0d8c7d443b1808a0ec2b2bc4ff2b0f05d4ac345d384563fd42e9877aacab08ac7fa8715255513b60e781cd09da14d4884564d84563fac114858b00124d4ab22c1d903f94eae27f806d05b2118c06b81070f2e1e74918883d2755570e24392daa41301bc90455bf8cd60eb290cc66b2431569e3098758aa9f46cc626552588921a129e5c50b09754bde1339158a237026488d524589563d72921c0392795487601d91e2a3a73db487fcf670e463d52728c085036933ce05682a699e3132c8e94cefa9f20092673c17d29f206cc0d7849300fa055c7284cdf83ae20fa66cc17521fd07a692281e8875b0eb43f84cd383fa14d47664ccd80de117c0804cc38d7e13ba634c70f0a222b4487e8734980b1c2c9248749236e1b5c39c875f0c1e17ca5ccc3bb07d2549484e4b7985de02140984b178776117c21c415b8cd6056a53dc7430ed52626adf8f7a930b1c2c90e46078e0e181a491c7010c0d1fae3ea921a8f9b1d2c97c4607920619ac41b923122d64bdc21945a38c0e) (ReplayFast.packedGroup 6 0x203c1b28687033a207c73b86870a22162c483947b18d1241e4ed86870b2a008c2c5858300320c4c4c88c3d045e241c2fd85e318a539de0ef858b0b0655249ed481f932e0e544e389e5103e45ac288926f02fa25e47e59630903f26bc22d8f89134d0d961b2881f03ae49824e7c88d102a4d2240fc50d06ca078cb0795ef0a52201600f801902fa458c0e4811501d10d96286819d06ca273c402965113fd20160ce836503ba06741b28e772502143489d9151215a150424d83e90aae054c402881f0fe22762940c3e9139e14342ab88db22a2594493790ad11ce232c39783710e0e588273bc19d06ca39dc904c54903ba42f273bc50d2ca227a21b2c50d11a649bc4e78979134e0d944ce8e77115246ae0ed91aa9cef05d44fa89b708ca1434904899686cb273c4d3849b11a6054c2a1850d24de008c2ca83130022059c2ab801f07fa0fa494088a9018e02d49298e7706ca1eca940c1db24c345344e350ad8e86287a61ec1d3187922de23088b713bb067422d89dd13b141b61ca89f913ca28524fac50d11d127ce24b90ac93e31d0c32f876a93df0e5450789e513ed27b61be92bc939f0e54008802324b64f7c3768164933f1c3c940497d8a121c3ca09495d8a121bb4260416d890e05b246cc6ed25c106760ce899e8f17151c836419d93e64d0c4f7819d22a227d20cec78b13e24d0c4f793c311b24cf44be817506a6257438280230b2a0c4c008855924c2077441f89ed02ce273c0ce86cd06414d0e99e897d0f1627c4afe91b913e94cf63c589f10a7627bc29f89f316f627d42d1c7010b454b86285952a8f171e2c4ae52818a1a504a933c26f2bb122be1bd83868f174a0445789f30b33008c2ca83130022166437393e917d60c840b381d5071a0a5c3c548afa5c222bc00880190e1e4e041bb926711b214344f789cf011201bc23a8e65092e4d5c4f952e193e64a5e0ec91e715e14a061ca89e513e549be38792678312504a930c3950296054c92d89eca4bf14b427752498a46247291bc4fb250147aeaef855ea39714a49de51a7990e5572878c6631a4543362a784baa07718f4a1744af8a7e12bc26b8876a07316f4acd4fc18516490a748cbeb0b1e514490147df8dce1f7a0d4c1a924ad388604c937b2651387670e83631c4139ee1dd839d07d2544493784349baf05848f54cf18e8646348b693ae9867599c1ca89e497cf46c441d8f4310164684ae24af18dce4fa49ea91df071a585c3998c2305de40ec576d24d246d0bfe3d782ff065233c40ec964d29e50bfe3d7821917ce07641b6837b05fe0d3c1a88afd15ce2be43838fcb111622343ea87cb15da0cf40b7838d05ae0bd457b866105a603340e485290a6a48bc26c4aed8f5e2f9c1bd82ff069e2bf47e5888d0f9608641bd8afd03b20e341b682d705ea2bdc3308363059d1e2e37393e90e66585c9ca838c85ff0dec3c581d905fd1e2e1b687af04322f9c0ec83290e0e3f2c445888f0faa462c90d8333067605bc0ba9171050630cc57c8dd70f163fac7fa81c90a5214cc85e844f15ea2bc429f855f08b62bb26ebc301184130ce0ec87af04321c1c1b68fcb11161f5419d8be702ea486c405955318662bda678c7af03e607c40fa8c2184323082630c2491f69317610c8fd498433f041b18fa697e3247439b4be782fa07648b887af0652136420a95fd05fe30cc62e851122f206cc03f8fe518c22fbc5f88091041e33c461085fb18a6178c5f34c53a072411c1958fd49843160c2c295f70322314c7ba80e308e611846104cf18b161634386964098c3144440b88250e1a497a62ec7af065231748e1896118c2313c62b8e911c621ff2630c3750e0e1d0c7e5888b1016318462895cf18513186a05926698bb2fbc5f984fd17e23166a3e955298a757dc0c895ca80cf09cc033827c988708c48664c4185de0e0a61ec17d1ca130d68b691b09867477c0314bff86fe4a3a17fc4d917fe316c17f806305e60e3217fd1df05fd2ffe20a8c5509b22ffc6058c3315fa30d43d7942b00c530d629f920f12ae052c0a9954f18bd30ce26c841518aa2ffc605853f00c630d43d78c330aba30b261ac17d22e225144a082ef010a06d40d5888718be314c0a58c2d189a44d43da86cd17ee30e40ae81570aa200941b480df0a6a572cacb8b78986720ec4058c0b128a2504616887518be58645fb4bff8d0e018c1bb889715661a0462183830cc6118408d8f60949b118432f8988927314a48d3441589b224e45268c4103b64ffc2a5922b2276137c5ff87490eea3a5c20a4bffa4564ffc0ed8c352276143c28384f12cea152c74b857308a22ffc62d8c3d18661d0c9b24bff97fe310c61c8c4d08162bf25ffc5df0ffa2ffc1a9941915dd30d689d850f0a0e4534b3a8c57187e312457c840b1d2e30d2625c88d102a2452620ca4d09b231046258c5900c659d42a59151278620fc2b9845118ba0d441a987af15fa0dc41c682d705e20f4c57b4c5d94b6317c57c8c491f9605d40a9888b234246ea62ccc412cea312c03191512786594441f84f118b2317c57c8c491f9605d494b4c59aa022bf41b88743110a17942ef87af27a22bda629c7070e0a317a625d14d188307740314a4d80c624e426c9151278607746058ae92cea45346038c41149a58040378e2d071a09c41788f670bbe001a620d15124564ffc340939b1ed5)))) (q (q (ReplayFast.packedGroup 6 0xf841b283950022164400f858b003202242cc88d5010e2304038828901d208b406b82d91c2a382c7048e0d092e0b043588e16810f0b5407583e100220064044819d098e118c04383650b22007c2c58289108e035c118877a8b330d941f082d5010e131c2cc860b01d6004400c8089033a118c2c885950046007c2c58289108e0c4c11893d7092e40da423c3792a1a4d549cc477b803e006407485910b164f5c24b867f1d823af41608ed88c171c2c0758011003202240ce801f114203a42c58019045a164400f82890b2a008cb30831301ae382c7088e091c1e0cac16093ab11e1166616a80eb07c2004400c8089010e067426384630e16164400f858b0b0613842cc87390c161dec2fd86a7051203a411688a11c7a211c72148a180de01b447c477b810e1c2c2cc84e10e7216442c5877a8c17067423185910b16182c3bdc5f50cfd182e46a80eb00220064044858b0b0617ec46086a713d516661bd877a898f0d9416a80eb010e1c2c4d7819d07c20dec8848535098e260c46e8011003e006404489d300de03a406b836f1c25131e00f8019031203a40e84359810e0d941ac860b135d0d6604382d507c206741ac860b08c646dc32a88d3210624ec41b4359833a118c8db839513ca182c469899d134e3dec41c913d2aaa4e6405693cc810f228404383e106b2239446b93e90c9623121acc19d06ca0f8416a83591216118c27f8305106e45ac7e588a1098e0e54008802312ba279437389590b32059c89c8327116e1ccc387837704c60d2a4aec0eb0022008c00c898f24de14244ff81670112257440fc1531c351cbe32593e8898f242c1f0881f11a5021e485819d06ca0f8416a83590a7a0fa426384630e86155c04388df259220e4397906c810f0ff40ce82d51216118c1b283e106b203ac008801913224b8c043849113ba230446a89eb80e239924eec74313b926461f082d501d622840ce890b07fa0d941ac87430d9a1bb4248899113bb13fc2318df117f1264629e88db11aa257e2798ee492bb239403789d892b30e544f29623012e5992485c8a1033a0d941f082d506b203ac2ca80230b0626bc50793e90dce242c4f1845912b2281c9ab962325c62a645764959833a16442c586870cbe19ec24a90769217192c4974907ac1a3d12464c0eb033a164400f858b0032035c335868501d208c460648a186ca258c4b783e11192067416a83651322118c1ca89e512be4b2441c90ab227a13fcaaa817102a6494c056890b0d9a01a44ac435991ce284423184ff072a472441c8973227a241c929886f13d6287c05689450dce01a216ac2d511420d6445f8973252e287a483c3950296054c4ae8a02916f162c2c185fb0e650d6645088b70b22162c1bd945306b219fa465c37b06b122deafe88ba91430f844698365135e207e0ce8997072a116c21889e5138d0b561f08365033a0e543a182d5135e234c27f881f12f21c1c1b88991261626dc4e389dd13ca10c44cb481f935e06244be899708b610c64d384ff072a054c437806b0f9e02b498386cd138e01a403142d58eca0f841b2819d0b22162c33586850862207c46e88a1019a0b540c4897d11b6235422d898885ab19ac1b985950046162c00c8313119608c43839185111a1f2c16a88c505d222dc1b18fbe916f0aa4804832b20210b562c8801f05120b5445b8fec9143164400f82890b2a008c2c58019112e0c4c4658231181a22847f68fa5116f0cac7f948a1857e0ab446282e91f65207e3b2858b0b221a140ce83650cd60dcc0ec881f06ee3d5a40fc1d90cd61654011858b00320c4c118881f1ea63d1c1958f28903f0dcc3a18983186a3a0a218c3e10eca162c2c88685033a19ac1b98431112a0044011818906ee25f4458816702a63c12218c365116a0f8444a819d114a1c1c8c2888f2316067445b91c887c30d940ce8557072a16442ca8023003e162c00c8511103e241c194831313de2644aee817d28261bfc62988b5117e1d0c1b88c690ede222445088d91162126c2798801046203a43428c0d08620f82634d5dd117e19ac0ce4c5393de0754aee80230b2a241c1948313103e06742c8801f0b160064144823101d21a1406b8c0d1d620b047574c0d9d923b3c1958ebe95e33cd41b18f4893e73f34195903e93df06741b28907103e22a40be9631135e118c4c88955981a3f2a483c907270225e2483c81f06ca241c9c0819d0b22007c2c58019130622942318955130e577433d80e912cf198c4f9495583aa4f42498c01f003207540be80e9039d241e0be881f00220064045851103aa06ca40fc365033a207c48389312cc64e040034931920e06741b2881f03be25541c582f505d224c24aac907033a0d9440f81df15e225548ef89f9143244b44b3495595e225540ce8365132227bc1b687070e8613ec6344955872a274446c895495e327bc279836d06520d940ce881f132216442c5801915e21d943a1870718a6021411783e108b623e433582190d0a3f62634c45b07c12bc61b2819d103e2bc4629c1df0a22458a578c19d06ca207c48389ef15e257744ed4af198a6175c5784c5383be4f6c8ef8a1895e3116c02f92370ff620ec7bd49ef86ca067440f890703be477c50349918a7e150c4f74907920e20dc1b2819d103e264429f84611ef615741ca89d113ca27624c8c1df2702258c5788a0e920f) (q (ReplayFast.packedGroup 6 0x67404d80c501aa05b4447918b120627520b6d5fd071e286206ac0c51429032e0b680c50136032c06a93c31429035606280cb0136067400885910046162c46f8a150b3245444fc81670cf628640a9866b1e2d032e0ce809b01aa03142c8858b0cca19ec0658a030cbe07747b540cb8cca067404d80d5010e0f440f18505072a007c00c93df0b321b3450f90ad0cbe032c0ee835306aa263c48283770312073c62080e88ccb454404d43d1a7861e2c4ff41e391b6166447240d5802212a401180d502ce031404d8087033a16442c591510cf652640f1815311ce238433241e39e263c5c2ef865f13b503562a1809b2786126c0ce855722a2287c856865f1cf22224445888d10021fec40a886107d227a474389d901aa22ea0b6ca0f02da026cafe81e313ee470c4b141e38a86126c2c880c5140e021c0ce8557072a162c33d8a110e86197c73c8889111a200440a886107d2278c2a89499105a2e0c4e9906f0776125c4a480c1125d05b62c880c5140e026c043819d0b16237450795fd0cf628443a187010cbe39e444587fb101614140ce8557293220b45c189d31be6495c39683bb03261fd2062c1e302da0f4446e80110046007c00c877b116a20144f18847018a190c507875b0112274c03789630de6059c40f89f6908f4f34507480587a205b43bd88b503c60674008801f07fa02d422c80c7116a23740088019011212444e9806f1c011dee0b683d1141e026c0b683d1033a4f4c4f195fd14220dccafe8a110e021d0c3c689d287a3026c1e886b183b2477a1e8c09b033a0f4445d853f2bfa22fc38093af106e45ac8c243d183c6026c0ce86b1100a1dec29f84fd08c6157c41c90ab07a257f44a28a0314ba428a402c53f08c61dec40283d1943e0f441bd82eb276a50cc4829285131d2016afe894512e61bcc851477b91ce57f447246b18a7e0674231839e898f153c1ca801100461ac425e41e383c6598c04d41e586ee0e2a0f1c16d03c6079445a41e383c6079604d81d503ca131c04d81d5033a164400f858b00320ddc06b8231051203a43428eaf1d620b0475b44c79262026a0f1c09b03aa079445f853f108a078c45241e5803e00640f2436586f64f220f2c37b01d213b20f1c377126105b60b6809b2bde14a40f1960f0a1e20120b6c09b033a0044011816d03ca12348e3883f02ce239426389ff13b20e54229839d02a63c220b6c09b033a155c0b6877b11ae235444a854522a207741f488e7107e1d0c46d849b073a0d923bdc011003202240b6801f018e026c3bd81dd002200640448023107e059c42388b11bf62742423c39502a63ba473a839d016a22aa3bdc9cd115a0774a4947678ece177c2f289008ecf27542f088f88d63160c25d4669a74a47f448a46658cbe41e2305c1752a0516661ca80110046496c9ef85838de60592263c9e9086b076c74b4431891603049b442bb88a60fa41dd8178845f128c1cb850b26fd06a622983e90776245415d8434813706a404d88a8835306a4043822f135e076c47b89bf072a00442c58583003210c474b883f11a6265c2fe808d260e17940398e5e87430eec22983e925e508be043819d045e0e8429f84c68743118422a83a1136d131e4df849f93960e7e38083058e8613f4a18422f810e06a44cb89c70b06162c2fe88f7137e179400c92a712f208bc48741a9810e26fc0ce809b115206a44698431135e0c1424f42bb85960aec1638f9e860b265c22d84fd060a20dc1cf916b071e272a1cfc997073e0bcc2c58019106e48c44e3823107764f4c4ce8eef1c9e0b2c15d8fb4893f131c24f89c6898f0674043809b115206a44698591136e02141ca858b139619ec32f94991cd6265a24fc09b115206a44698085093e137c9cc92aa893f074c8b144318a1e078489d89c68353026c4548087033a06a44db8997086226bc24f83a18742267224fc3fd08a612341ca92db260e4192218c9b7132e116c2188395132e116c17989bf0a0a271c2a789510de6130c0a5886f015a52bc031449d83b653da1f0c48d03b6435a1d0d3d3138d0e7e95389c6871f1d0c380866b0ecd06a60d48687013622a4043819d0b22007c2c5899708ba5264144867f0cc63ff4837806305ca408c1568edd02323d920d4c087073e26fa0cdc37d2c0d026e04d81a9071e0e844e387490352234c4db8087137e0e7c282839524fa25e40ba835321b621ec88f9321033652ec4d343a1a44a271a1c7c09b071d0e7e2ef8996871f06744db846501d6164400f858b003203a433f89668353067404389bf136e272c32f874325d6222c3fd888d102a21844cb80d588ca14042ef83bb0351026e043819d013626fc4e587010e8603544d7846309fa14fca1840d58e86265c1dd80eb1126155c1ca838f0022007c0b6899d018e0fa422c80b50a8a0f8492d814b24a61ecc91894a50fce10d43348665093a127c6e280d101aa0e7c1d043e1933a15141f48557134e4c1c24d83659e9a4c1204dc365135e026c4e3416d872a00441cc801f0a9223a42438507027a108c32180c4813705b44ce899707321d24251854b0a6e03ac0ce8011003e006404d80b5244a234c04480e900de035c6fc4365810e26fc0ce846309fa14fc4cb89c70abe20dc91880d71c9e1fa44ce435986fa49f40c49604810f0d6404389c685ab035cabf4087833a0b54263846301d6) (ReplayFast.packedGroup 6 0x38a632585512ae9056e06b815a9c3f07540be9103258913061d984c093b7190c21880c1091622ec15190df0c3e276a363c30d2b9a1b1c9c74e1780120bbc10380669c2b14cc29480bf08fe038c212803b0265384e341829e9c23076c8a64e0f9076202c41c90ab09f612b41ec87248137026c7bd4e0ba43e1a52704c50d2789237e8d088df02962562700d0ed069137ee2ef84770d3937ce0b48973063d37c69ef92cd2215373e0eb8dce9b8b437c1934db78a22205a6a4c0a301d1351e6a38e651d6a03cc79d4d479a8e03dc07f8e069a8f387c07a8eb2992f2b5c5c783531759324636b86ca98d31544214410f821e4ca2629c54d23e1310607d8e7e983316cc13685fa981b1d7c2a880c697eb1bd48c84aa5954a3d8a5bcc74f0ea245ec99b402b86a600aa37cced50df12aee111834a956b002c972496f86d24ac24b6d4830691241e28484bb0dd21cc2460cabb0bf512ee2d885af0975193e060864e8ee31d2429a8c7f156a4f248a88b0d1952241c5378771031207445bc8c8b0caa03343a4896d12de149c03788ff08ea20dc42192310f42136458b93770202325c64880ad1182110432492b296f354343b8c74914de14d49e48b0d22a232a429f8c6d02ea1dc4a298cb3291612cc64547718e9231b4537836f0ee21d2429a93c9161a2fd40e884e112da25bc5bc8cb321e644e25fac74922a232a429a93c9161a03341c282d719162e0e8d388fe96f3522c82049078e922ad463f85350e9e1d440ec9645039a31b418695c906de241a59fc00d01152ad63a4837b18fd2976385850d263e16bc39c4a37a3c206b21e6c5cf0799287e21f83cc943b05f40eb81ca8df311142de86f894373bf4a2a4a15853a1362509c205053a0a7c32480c693f7129cb1549f988f60fcc97f92b28c4f169c313882a93ef06ec6e849ef80261a0a251c4a509464ce24f5c275049a1eba4f4c4a509464c9a088c11128c5279e2e284a5094616b499249e38c1e19fa4eec4a1094e542a4edc54d085127668708ed50975275e2be857f0cf9275623a84791a91274e27a91dc880f101c238846d1535101e54a84791a8d101629284468807100c74f9065080e41a2201c40320ea101475344038806102475149d19016468490549cd88d639724c8cd07073a34aa4c7c67d224a444a4c6c8590c55260e2a4854b171125ce0a2816692cf47ec8db4831936e0b74454459f8b3e170441892ed0bcd258e0d2964b25cd257e0f895ea91ab11a446a495d91ee36da4acc5052b0906162a081848c431d4431044ed86f613b24a2c1df16f124f627c8ee69277169c88249318a7a257a019c5ab006505c627c8170921f152c3f6490ba7b20062052c52b014902a605494c8920b15348504901a782006247cd287003123de9e7801891e3548c69348e78aa238aa470c5011dd9237e0ba944091bb0b8ca1648db8ab254fa46bd40729f5235627b92d4919313dc86148c580121f62406c53d10192306989950c800b150400248bb8182544a45cc54b22fd0ea62a394b8806700cc1d448b7946e2c5a15ec69d057a3dea456c70d0b960cd2455c46f2bc1229601a8c189143169c83f48959f1e091c7b942599ed63da43448f6684af1534ab1424389264f7424b42418482090c849825704aa38fa121c2411c763eac12c8fc68483090c44a823f0482394a44ac2431c8a091c8074243847a09141218e4a849b093444a8f7f047a09147c1424d9142093412482511f6122867b98f6f04ae3dda44ac23504762ad2449ca29145a2d542388b3e908f4fec0e681b905051a9e2e2861b03e60dec3418685224a002c00f81b901ca1a9c0c381c8905b0624a4b47bd8f7a0d5a40fc81f1e520abc790481f856a0aa47994805800e08645ec478b83c2538a3bdc51103aa458a3b3c16b004a05fc44340b38a8602cc0aa81bc8cf70804865466589be4aaa264c81311162fd21e8c70502ea475a1c7c4bb063612f20f1c0d71dc106762a481db217903560a5920e818b115429e84c909a6157c8fe91148137210c3d08100810f178c92b4019810e03140f18a130032282c04d80d52bfa28740ce853f0fa6223c8c5890313ad00660ce8087018a078c509809b01aa57f450e865f0b22162c33d93c303ba52644eb883f13f60e5400880191eb63d941ce83d913ce38a474b808883c70314043809b03c626341bb94351269078e04380c501360354afe8a1d0b2a008c194831303c6076446488b883c7519c49a40d5810e031450d40cba3164e92062c0cb013614fc0ce80c509fa0354230855f106e45ac0b6838f107a218491880870b22162ca4c95fd0cf6276c1dd85df03c50e3e0ce80cb0136031406a838f010e0f42257c355095d0f4629f88e512de24f427e84610abe20ec3fd949913b2177c3d592372abe24121c7c19d0196035429f84fd08c2157c41b916b02da0e3c50f819d010e026c06280cb0a7e13f406a84610abe20ec3fd838f07a2156ca4c84970cca177c4ec4665813607547af43d183be52641e88767127a276448282e9246e3cf412a8f4e87a3162c00c808505de0e0c13d837904610e3e0ce809b0196035429f84fd08c2157c41b916b02da57f44ed80cb033a14fc06284fd01aa11842af85df0776021ca4c8837107a218491885910b1619ec0f1c591003e0a24331869d08720ab47fe416d8e8639e206ac0cb0a7e))) (q (ReplayFast.packedGroup 6 0x35b46a29387099123b69e18d0c918f4544686464d83ae143c60a887f006e38d2266c1d7255e488a0f4cb73111d021e22e8355218a021a0d6c1e9035908ee11d8e3a871f0a9c14e950f0c99084e1bb928e83d343841c740878a0601cc04341ad808e2764a23953c830f05b41f484cc8273076474b41358a1e075c0be81ac806707a401940e1a4b6107496d407f890a038c12a818704260bcc03f81ef11364cd409a407f84260bcc0c380e304aa01fc0c480e104ea09cc350933516e213a4a0640e181c601fc10982f30272076412a848503e24cd40708135017a018a03fc21305e6038c127818700fe095446381f1266a09f43508b71079208c2463c2f304ea09cc2eb85f500be4cd44a389692242231a1fdc29d0f5d093e339949a842704e40c383fb03b2038c24280630c7a084c9b7844b16e21aec0e1852b0a62137427483c9078e2b6493a8735049e038c1bf936e849f43649f3421380c618f432086730d422ebc476822d1fce0024109824e91db0934120803928d90fee0ec9508830f04e40ec83fb030e542424286b91212038c242813511da00fcaeb48ed8cde0764476806292130764094811d24ce0a9c031418787f604e4071825505e6061c9338be8830f0bcc0c381ef03e60a7c484418785e6038c242813507f617c412a8c2104c6061c9964c2181c609541798485026a04e40ec8063053e02f4341937097d3047499a82a7121123b617692028807552c58043fb8272076424295090d7904e60718485109e19cc09c8009001e3b2476082ed0d4a08b420183fa8b8745043ad44039d924edc01f813287f70fec099803b1d56100c5f443fb806a403209cc0e3027213ac6e285310a66062442781cd07e61494273866f07f504e624280e304aa170c427867500fe07242998dc509d2073c09c82f311da0e341bf48ed912e253209cc017011a04e417a940d06fd01fe0718255090a074c0be884f039214cc3418dc509ba01fc2e1894d15660bec0f881f5128e3084476407f80fe1d5c09993b324693b2609c8035026d3b0612a82f3266a04e20c3c0e3026a02f4a08818729513ace11e824c98c3190417684850d71213e071848508962dc429995a88b87038c012818727fa4b3a1fdc53707f619d4358837e8667086419942b183be3762155cc6506a62c12154c01901c60952024c0490b86213a12ac3991d6509261248fcf05563e9a124c2a905623fda11ec23d049240ac12a9013046a3f2212ac23718c108f67c88f8504aa08f471b902b1ef1093e1248f911f0a095471b4249849e39541248e4c849f093c9774ebf872e0e64223801893a715044e94ebd8d72171435e4eb78a9e1d2c36e875c9d6b3fec83b82c11fa53ace1cb8dc500313ac628990ec9d5f003c010816728413a9e09a8e9fa5ea1ae273ac53112f649aa731c4a12c91392e1b98e2386de33b26e2c4850891307e007802102d52f262888f8d2282560c9c74bc3802a00240b54bbd9da62acc5dbc019251d16fe28585be976b4e4c6324b9581c6510a452c035114a582a5c9c28327f624ce05381c88b7f153c2df89332199130e2a784c29723183c350910e95bf0fd44b54ad9923a17f22f4c5e92281083e01c820e95ab0104b084a9985ae03fc0798e70948715f49684a39956a56cc60f4a218e0a44d2440d2f50495172e2e58fe71ce91a9e3538f191e491a9e3538f4f046e3c72353c23b048a3c6a332c66522750a3e036834f1c4507e645781eb870e0ddc016c02d05d20bac17181eb14922f6c5cf81f90ae63d8c2a48471178107ae7aa802d107e392c1c382e905d60b8c147800717923f2c44490ab03d63dac3358bc328022ed45de87f10a820e740a589d31eba1b346e241eb800e290c35381eb15be398c1a98bd6851f3d54016838705d60b8c3308f6b13ae391414781eb107e15cc7318f630a9643a437b847723a62eda0f5c6a70d0220fc23d81eb172a2e4c5c8815115a91a9eb0791e5291214a4b14428f805a0ba41718a21147207e4b07402d9c960e1c1b682e905d60b8c0168a431442292451c8a410e0e0b84447918b211222c412cc17d1bad00b617582e3005a2f6c5cf8bd508f23d8c0fccf55070e0bac17181eb1ed607e47958feb10663ae41638f3483f33dac16582c11d723cd414795c904b215fc2c385fa83d739147fa94891e563ae419582bf1e923cd454c801b0d0500b61c382e905d60b8c56c80071102198475c8f6b01a63fd479582bf1e6a0a2c14686a71e3e39fc7b3802d03d607e256cc38705d20bac17187071eaa3a7c3308f6b1c8a3fd4795832b1e922a645578015001a060c0db8ef10116072471681ab2912065456c84771ec53a7e5e78bb524da45b447f4e7988f24d348424e7788f2577c8424e75a57e17fa72fccd31dfa073a522c4790d3d288617482e314420b8c1748e5f148a2902735c8df111529167358a45229a291a735d1e71eaa0d4c51c4e5f85d20b8c1758a431cbe11cc51e4e5f89fe14fc2af883722d60ba417182eb14861f4c4578a489cbb58e483b4e538a6a14a49484e4f9daa499c3994e4b870e0dec1bb82eb05c62e345c3866116fe3d547b58ff51e560cac7a4830d1c8b162487b4e438aa255aa416d2b90312073c416966b21cd2e5e3b891229103001c51c8b97173e11e433088811ec538fe38587710eed38f673f81bb1de138ae0ef807f0355) (q (ReplayFast.packedGroup 6 0x45cc2998e2b017e57fa155d0df0541064628882ab109206444588213289e07548a5877b24de00dc43f42139b42338c29f895508f236620c8c51103be452c3bd80370322513c937821291e33dd41fd41918ef6452c01b8c3d0a22578c0c882ff12fd23765018a01004906460ef816b071a0084011819090930aac29f85cb116207548f38849188e313423c8955180121268a581d523ce05f42a8872f0c96394c048875f03922bc43a695c88b97172c0ef93d50a2205f48a5877b252e30f45c980371fca05ac0108023036e57dc0e480e30d02352c75a45cb8a224ee489f86d70b950aae15581d50efb519c26c45cb8e1e2b440c0851103be51ec8bc85cb12d90aae8a5877b006e14447c6855111ee35ccaea816b004206dc9088bc90dc62b7a03ac30500ea0aac4248d2b11ba2c948d88d2706fa062463b883d10c220ec40587170a7e156c3a492bd0efa34a432a895d1162079c23c82dd224e073c03188f10d06033432582012c7e02b4152495d8aa2018c32595050ec252c45d348dd964a219e8d8883722d6349c3e98d2c909301d4155830510922374433895d13421c5c1bc8189068e0c24b3082172a4e46c442187a110761f145bd855b13fe36744ec88b108f20b7426c89a517960804171822315e602b4a388a150c2a19242cd4af38c7604240a5805f0cf64daa4d2c3550bc24cba4d0c075055621245bd8d9892bb2dec65048dd86f21c5ca2987770a6a06240fe81d12cc23bf49da809690cf2dec5a84849860a1b548d8883722d61dfc424886b1b36367c6d091b110861e8441d87fb101614fc62683770312192c433853522ea07440ec80cd116211e416e81072c7e01b40569471179921ae3e9926d0e02365a433c5510c961d84366931b179a5414458847911c23562424d1b1106e45ac1bb89090f2736643e98da08eff328c3e98c9c8dab14fc2ad8b4d16a61f4c447837723161b5448685608dab2c144848b50855701d4182821d055631dc38b89a312ba34aa301c37d16f249f2155c2ab07df14fc04983039a5a33c469442ab98ee0c14695814d8e1e154447b814c850314fc1b98cf1189108761bb91e7286a025a10dc53f1946168c64f414da2ee1f3437384e1281a2122049c3731a5901d629f8305043a0aac65f8b25236205d441b883b23b6202c8d089a1134a349c1b788dd1a524ba41a987052be6436c814895912ae0cdc19d85dd0bb200a40a6830304361b5429f855b0aaa219c435857b0efe1e4c30182810e8e024c1f7807505121f9c07581e71ba52376182821d055632fc592939318ee34b446e8d2a85572bcc6bc8d7515e635e470f91b110760dbcafe837b0556237c6ce42ab8556327a70fd5fd16a135e64148d79236220dc8b58e1f000e1f4c6724e1fa36220ec9c98d9f1af70dbc46f4d7996262d4c8dc8b4e95e72bcc5898007236220dc8b587d319ca35d6afe8ce295e72bcc3858d751af223741b78d7b06f6025c7ac4d7b8a7e2ed26bcc771221135d65798b0511ba2d42579c82915e64e4c6d0872f18992bce579872f16a12ed61bd88af276a07646ba88b091bb15443a4922e8bcf1544325943c843b0c1410e8cbf0bce2c9446e83051a524ba436692131a55179e5da85e718ed2ed665f88dd964a21369c98d2c90532ed465145e79a561b9c909421d8d0e14fc2ad83050d6222c446e890d0ac220dc41d91db22d6202c8d08d0d0fd2338c2ad890d0a7e22c42b0883b2342202c41b91db16a205d4b2b8d9d25d2468c1a9870521b616841b7833706760c0c10e85e7109a20a436a4d0d9a1a33949958ce09a1b3f2c5a98d9f02ea595c1b783530e0a2f3419d82f1287523f66328bb51946327c1bd836f05570aac82048dd860a1ac46bc8d7311ba35dc57991b11076468467188b12cae0deca298675003202dc00b81f1001e23f404493d691bb0c146b98ce31ae622c46868b53236220ec8d09657189a23745e64d79976a3284afe8ca29aef0deca1a4d759aae2f2c23a90e491bb190c2fa9471018623726b9c63f27d135b617583889a8b4e4c6d04d0da7262d425dacbb5160933be3b891a899a305f48938cee9303020c139497f930225fcb0c4c8f8aa21b9c9084c21818219241504be9889e00625b9c21906a23f2259ec08f1ca92126424873293c348f426b956093bf14d493e49d98e2e062455996450a5e3ac2484c6e7227224224e7c14b237525a63828353283d23b620e82a6918f11e4ad2453b903a4212182cd0d1af20c140ea8b3d0a7635cc4768cd106ee46c441b916b191e06244638d7b12124cac6bb49098e1e4d5c37393e90e660e141a5961725ed23b629d8d73060a07544768b3c860b35144638d7b121235dc380853b1ae614fc4b488b108ea0c124b4c96919a2231c6bd89091aee1c0429d8d730a7e2acc3588bfd060925a64638d7b121235dc29d91b91ae524266bc89e113be242459e8e1f06ee452c3bd8037191e36dc412838d0dce4fa4384870d0b5a09c4b23821117d5242648491e719a1242629d8d7311db231c9c98d7a918f3434afe8d788fdb02dc71f453b9af214ec6bb850d12d114ee686853b121235d46a2922b1162231c6bd87010a96077473687ed08a235b41dd91850cd6273a29dc8ed167a0d4c686853b19a124264638d7b0e02276448488b093b3231c6bd870111da2cf457d8d4492d359446864909a7fe) (ReplayFast.packedGroup 6 0x1d721bcc21b1b2600b418285452bfa36541bc8cdd1f96326c444888d0dce4fa494b913d10c21ccc31188b10bae02d462281bd2c46052c6c7948708e2517434f437984360ddc4848c9a8503561c9ad8852843b031c004803500cd086e1bc821d19420a045828c9f17da19043ad86cd25d231945bd821a85030a0441486d5236220dc8b5877e85032dec47e421d850200b4182837911ba087435888b12b6a20dc41d91db22d6202c8d08d0c92ff2d446a28ce291bb0a04afe88dc921b39fca3380c891bb27fc4fe837b09b2068417587918afe18f4106920285030de4486802d060a0a045a693a5106e45ac70f87d316a50a0614083788887001c9c98d9a878b30049c98c4c85030f148d8883722d60a046cb87d31b3d0a060168305236220dc8b5828107be22c4221932b1b35110e8d8883722d64cac23691b110861e8416e8e9900de35621e2d1b110764684405890d078a57f46ce8d9909b2338c86d95532052175caaf8bca878b00b418291b110861e8441d87c516f61c5c6ce8d9909b211b40c483df2cc222c410b80b526620b745798bca86f3364c1bc8d8f1b222d2cafe8d95078a33743c886cd214631121e2c3791b1e110c3264379993636440168305188a57f46ca83c506f222c423887d306e60b7444692210f3a175c2f08e992abe2f1a140c2811899213e33a884e916f0db4a1a45a98b521eca322c5510dce4fa4322961a910b11f41d3859d1ce91ffe8c2866b01ae22da1c5c3e718d104e675e86b908520fcc1c5402d82721524af78139005a1ffc3ca8b4d1aa63a5c4589601292a311a3ffc1dd027300b41fe80751b1e04e40ea838d08870bac622413987fa01d422181391889110e1fe80751696110c6ca802d1b1e364462282eb1b26489c366879119ba19361bb83848887454422144298d7a108c56a8428888700b41fe80751b1e1fa46c941a196f2110a0b6c5df0cbe06840b6432d88ba55da019c3771da61932016c02d082a00b41fe8075188900b601694c300650c0e2ef808787760b74196403387fa01d40168087060600cc66e8d911b2a3f2c44688610ffe578c45847ff9b2a35442ef8477235d0c0e1fe80750273326c3978d92810f0ff403a802d010e36440ea813927aa22c209cc13903d70b741b987ff1aa104e60198d94810f0754155402d805a45441fe8075005a00ce2f38d92805b0ff403a813903d60c0c0168b5319ca36546cf850506a61c141fe81dd2cf635646c395f30bbe155c22e83bb010e21e43058bcd0c0208041ee80331bbd00b61fe807503d60c0c1e281dd0e8600b45a78b13166245841b885df110a5254a32402d87fa01d40f58303078a07747aa838d292a00b4a32834f19c11ffe23b83d2878b2d2c6c88cdd216e177c6a841eb83d60de617481d903c907ae1bc83c511620c0c46e8b531b3e59ec6ac85051b0e11dc03785df24ae1ffc30083770f1e21e41c1920b03d523761e2837711b9249e23b947491bb0e0c171808f15b60dcc71243c583ba0de618183fd00ea2d2c6c88d95121a0ddc9da8bc70bc20d543fe4303a41204e439783fd00ea364a09cc13907fa01d464d8c6519462c142a48fcb0e0e222c40581dd217a320caf98c9e82730c0c1fe80750272326a181c8b107fa01d464d8ca3160a15241bb81dd217a320c64f870115f60d540f583828557060428892bf0e1e45bc19a8735221a3f8a05fc18906f21c5ca29927d2cc24ed429a8efd03a101d61828075017e0f1418182aa83fb513c9c096188237192c3a48ecd06fa05f42a880c103a645c40fe81cf0d0614cc08d4849840233ca155cd2b0556018a3bcc5110e6e06c47e2834a89db277c0fe44398e1e4e3a155c4ed0e923b3432a837d257a34a46938835106e20f49188861055622c423c82dd0d3a177c67f42ab8e923b3432a837d02fa074ca778849039e34640668439077633fa08dcc690856046c15544ed9a4e34b440e853f0aba33fa181c305017e0f1469587e91a5a14fc6958c77029a0dcc18143c5817e018c3bc80bf060a34ac6938cbf0bce13b21e0c51d0e8e0f140bb83c123ad225e67f88818d9a44d2424c47319fd13b629f84ed1a5a1d0c383853919fd1c8629f87208ef302fc18287791a5504de321848b086203040e981368ef3018c65f853f0ef234a442287e91a591de6b118c76826f0bb4155813b026e249c97a86b689db0dc4696438b87ea1a1205fc075032202fa1b2c1df27aa13620c8c17d03aa0dec1b284ed23364ae429a87170e220c4c4408778817f0c1403a8191109205f40ea80bf11620ac46cd8a031402367c23c8835189a210c3d0838b06ee45d495c81cf1ab2033405084df0696328c02a8cd1179a51bc9a7438b9b3e366c29f8ce512ae07ac1c642b18a7e168c29f8d9708f2158c41b916b10d502fe0ea817d0a7e45c405f89a11b3633946cf84fd0716157c41d880b2aa62f3404282b11946385c0ab88dd01be25140608c4c8717366c228846112fe361a05fc1d506ee02fc44b811b071526860ea817d0a7e25b427e886b111e462c2af84511a9625fe8b883f301c64b3c48581c9089255b40db8e150b9e19f42c9802492db1d0c29f8ce11b2e0dc438385391aa921261828075032207544b695d3109125b662682eb12bb07541c648498a7e21246708cf106da35b460048498a7e2114a338c48817f077c1bb9175177a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ce25a9c22304e92d461dd8453246237ba3aec17d03a60724294875c969f1dc493e4b4d83021c5ca06837d1566074c0e78e5f01c6006428d48ab8a1e078445547c389ea1f0a324c6491f412d2e320820105ce248449b9203013a30342c3800904622602598c0ad00d117c62be85f128b50cc61dd845306612c4e0ae9642960b076c2764afb8a9211ec959479385ce1e4a579c0e3176d2bc636681a295bf079c2764adb8a8647348a7893c95ab099c559c71706fa4df2501d2ab0c6a2dba500c0352c12031a499c68325ea24ca0bdc0d72c6d019600a817b00c927fe14f94a1054527f6a2793811105277e2a5943c8eb324442a586e30eb1236e2c488da93b346648d449a186563cda4c3d0dd127525fe06b846505a6041c34e821700be52d24b6c52f0391243629481c891fb188c9f448db8b1e19fa46bc0e32171225e2f1869c90ff1b9c98f486ba44614a450e48679836039c01247938c7a17c435e4093805a031404987931a4a01d4592853f1a5234ac9538cbf02ea0d4c63b8867116212cc67f486786de0d4c38281750a7e1414aa18d1908aa513484088371076017c8ed880b0676085c10c8063174e428c17682010d9a4fbc13b4793812600b46948b25018a1fcc8888d19254e48ac65f8cff11621e3606b83ef8aae1414749845f07761e9c918938d07a1024e016809307de3492049c02d1a5203140168d2d0e02269c4d180930e8634ac67f80630c8215e445c875b18ee0c14378878d1a32120473a40c5818a00b4693449587d2115c2a286610ab21f4c3a184948c23035c58b40c5818a00b4694460b8a92488a2b7c2192436554a28dc1d3280e13746ec8085030245c4a7c8157251e50dc012833f020b037c02e40c5818a00b43f981051a5a146c2a5856f11620dcc433456f8a1e3a1c0f083050ade33fc2418c171a31146e01681051a5a34943c98074820b1fcc06292250fe603140168d2500ea11b427e93a510861e8428d88b105ba02d408280cd01ae34640be84fd0a7e269c4d1929900c6052c63b860b197e1c144ab8ba70402225c193460b8e920df476687cd0c15146e0be807509fa4e9441b92310a7e1d2401681d30a3632fc38286111a32038c0e4852919fe2df489a461180ea00b4331866919fd146e1be8ecd039e195406680e324763462062c611005a031465f8d271a521fcc0168b2511ae21ac0ed93ff10fe33fc68c8d2d0a361954332486b90d6235e458933f19fd21ae21a83048c2300b46948b25018a32fc1a9870502ea349c692853f23624ba44ab8877106e1b345d38c770296476c0318201064a0c041b78336818b00b469487f3018a00b469392a71a5a1844182887f10d5061e3a18559030d21fe9ff8d192a8e33fa308c02d1a5a349c308886b9162024c433c92719fd184669381db27fe122468c86110d0233fc22e8f60818b00b46948b250fe63494433802d1a4a01d459291b11072018c4018c770a7e349c0c4837d018a22c40f382dd016a073c0668e76818b1d24766865506fa062438b87cd1a4e11b44d389a310d6346406283e92ac22e9c10082e506964b0c93d486b8e92038c305c6790cee074484594d5248110de331846501ae1a6c21b81050c464a7a28dc5570e0a0d4c2ef845d23820eec438860b2462146a0c7c47709921fec0c747f3805a34aa0c7c50500de063a3efc6050c4d09a61a58e6504d2099480c456b89da0df40c487170ad649f4b3785352cba497a3c9c53d08da0e7a2e5c713068d0ac62f0955883d717d4100945a817f3da414c8e7e80674e7414f402d80661ac445880bf005a0c1405a81d50d622432065c15d1c5500ce01980cb2bfa366c05f93c31b1e075401683050a8a07ac458846f23ce25544c341eb806602fcaf18c4681973664019c0bf005a0c1406588b100664f0c23881d50b9607ac8f3914b02960ac4390909f24a50ac666e8fcb1936223443087de83d7172c9e182b103d636422e5d5fd278611c405a81d51b2a1c8441c8843227a1e84929814b0356017c109c2dd021100ce06580bf0b961d940168305116202d405f81d502fa084c01987f3217a1dec29481c90cc235c4a448ea8806711c40198d9d19c60dc416e83d31aad00ce4ff803284271d9445881d50f26452c3bd803713fe27f46c9887f04251e4e45882b11b25172e0ea88af1b41032e05f87932786235c3b2802d060a236c23685cb11fa21ac4b6888f09fa032a47ec76506ee2acc3088681091e0dcc82a48dba78607549ea8c448f27235c05f802d060a1d944ff89fd0f26223c650918b240e13c428793a51b25235e05f88d72bfa578c62648d786ca02fa455c20111ad20a6033877f8012592a308c6110cd619846c24611a2aa366a265c4c911b6202c3fd84cb0326470205fc0bf03ba00b41828611116202d473f80c92c9e38b4a4a8ada8c2307749ea8414892b22244468801102a528a221c58d0b2619fa1e2c70b122218421bcc0b51155086ea128494817f02fc58280bf04360de45a8802d060a57f45a98545252e23744588b1308de255205fc379043600b418291b1106e45ac05f95fd078a20a45f68377286a1dfa1e2d5fd09fe1b9c9f49297116202d494c814b064e23741e29623052e0a6c22182dd1d1d23761bb8908817f00b4182854509b202fc6718bb512fd02fe8d884d9106e45ac1bb80bf286a1e4a36ac5250a62) (ReplayFast.packedGroup 6 0x503443381c89bf31504b2d40fd81ee03f46fc40fb81f639ba7b9d0d3192d2cde7b9806d00e22cda7b9ca9f00e628c264fc29705f114f629e8c9e8c53183c88c405180a23f6c314808e8ca716e414d8652806b23ac01a44559ee6119c22a8cfc9eef042cafc4d8997fa356c6be84531b113d6e59383531981350ea1091808ee71dcc7ad4c8383e60dfc9a946cba4d61b2c8454c0f981e350a1ccc1832be90e5e1cb83991905012e009804a9eeb0cd40444f739a02114c68d4f6f89ce06c2611c6d718452b462da96149407191c50148ad84c616cc8ac462d86e634d2314cad1115a08c22bbc6290aee18b27b2c32b14c13d8608e924e9eb714dc0538682809f013c8544f59952201c46834f57a48640bc2de87329ea7142486f4f4d8a4e43d27a3c52724ed293e2948a4e9e8b05f40e84f3d892e50fc24c4f3b8b6643aa203c477080d0c365f5830c821f01540874211845608a42be800904213cde3a588c323793cce30d9310835b141c0d64f298022007c47b80c6978f07bc5e34f258026002c04645cd8b8a173439c4f218d7e074278ec5cd0d093c6e2e285b30bf93c6697a861b0c3e5492782c2750ba2516a01ac03504f93bee0c58348976b2ed426e93c49ddf139429687749ddb34446938d030f6a34ba486c1d712193ba6045808f0a2255e2773c0551a912a5654a89d588de2752772c5b9052e490a54ec61505392a5654a846d15392aa60968498952b2aa42398a948b6f16dc9864ee1998208645d44d6f9a1e34941ce8d0093df27bc0584d4d8c3e113c1e4949e921b05f4486461d8c3a57226a1cd431a9a11a46b74edd944e2c7c0388ad68c2b185430f911705111ec630f87b08ea718743a94ed98a8a345273dcd131a6e34142058d1e988f01bc28187fb234239ea290c49b127a311c29047d98a1e05f49454035806a1f6211fc23f1ef13b3e639839d18e13b26681839d1a21028605081ce9d8346cc63b4945815a25126c2c4a11b091ff628285e10ff90e866818d111a3a1d0c1d04ebf9d6a28ec0398a829d6b01bc0368ba0830f115c0c34eb18cc219ac68e4e9786da2aea747c15300592f360048203179939ee8ff91ba9cc30dcc4934c4b86e6312a72fd39f1a0933667e58cd9111538ee16d95bc9c6b0e0c171882c8adf0d442b74e2b8cd6116406b94089c4b02d45d14abb8e322aea70fc683054536761008d9c9c331c0417091d92aa5385e10b827484ab0064071825512150d16100864105ce0a9c490809d068926060ab830707490d161008981067e08841a2831c9c031b347214def837207426efd1e3054d2606100898128292fd63a88527045e142c0b08bf4930326049df4dd38736130a6d0c5430a8a0c126cfc9d713f10ec62d889f882db11740b641359df60ec409a4d9d9be6521a4bfc66312fd0c0e23283029b37052c02f8134921b24349114ca3a4d6328a6ccc06f00e22b921d4c5070a8e4d7c0638ab50751167e344859e92c700d44b144d183a61342648c709192124f62a1893c8cdb19c433686750032166a6cbd1b70cda19c4add80192281262e282898a99cf13446734b9988a62e626cac50124e5364eaf3958e91c311dc4704d919d7e45121e8c50507a119a627d86689847308c3ad4d8f80be39826c3c1cf224e03a26c2c09f29d935e638c92fa9aeb03bc70c498d931a1f026b6c6f529c935663318914897712ec2fb4d57a4aa33326aac6f30eb518463358610982719046094d5388ea25525facbf50b35354638c955699e70fa46794a3782fa074c8b88a3697d30e5c1cc8be89a971bcca434ca3a11647da4c2c9850db31c2c2f786ed0db2328a6a2c2e52a6934363748511061a573404885812b121302651c70b0ee245f24c1d26b1171239e385850d1222260a46cd2711c8607d49354731a4d6239a374c5110dda05848b288d903562da465145ef8a121ba42f7873099e7114c787430f8dda0c3a672c30b232d338e33194ea861f44e41874ce1a3024b8a66ec2bf1e55267e0eb817d0a8e506c66e84a10a1a1c3c4cf944f22de4afc86081590fea43b4a7495f1069133760b08dce99a357b4848417b8cd605ea187c6ed02c223648b29303061e1cca197c5090dda058419788d899470c3c39b432fa2ca0cba06ec6ed256a12ec650407f81ba01fa625c66b18963a0a650c70f0e6d327e23390e4993b513c9c08886878717d41e1873699371d248e74c8388920062477c70f225518de31b88ee988f0e6c6234c4989ea114c73d4bc982fa2f240be8c4898cb190445c82e72871313623594de98932c4c1008ce722c6219c325807d265235241524c4787ce108a622d5f500fd118e721963d074d05e62318178976f2edc18f4c1782ba082c18e4bc7a33e3e1a459cfcb16fd1fd60be8c1b10ce2f1c012478584323f0a1e1c70d03d70b9c0f5421f88d601c474c4177843e1e140bb83c30fe922660be851103a64fb445981b7113129563878a548ef31c3c0c08778981b016c1a44973808a25ca600c0c100d12fb6a85803d0036031a5e6c08100cd2f2e0a98b0882ff05745e5407982fe01e40d94bcb84160c9a5e4c07d15592f1e4b69578955b2ab401249f98a9227e25dec47109ea01c42f1839d1d3249741f24bb7a4720c725dac47b2389016e27785d500b52df68cf8736916705f4288870f03fa45bc45984a7028a38025bcc73521fa)) (q (ReplayFast.packedGroup 6 0x1e8c0038af70a7e46e44aa8b5d0e5e28a23d1c8dd0b462d72199c35106650d860b987d717760d8232cd55500590d868d8883b10161fe46dd83610cb2211c16e89428cb30ddc9da87a30cb229221b0c7f91b760d8449f47f9a36220f443088430f4220ec8d087c5107244f427f8dbb0ff2231c45e8acd05ba11e44d28bdf04020b8c16690430cc63b1c4038b3b1b1922f68d8883d10c220949f48ad10e5e175c311881d117e22f45558ab7005a054c3da8aa2918f317c8d8883d10c220949f485d70c46297c40ec2dd14891fe68d888430f4223741bb81890c9a2b3416b847918be4ed45ef806d020e3a640668d831ca607423ebc1730a7e2eec463881d1aca28d423c87211072210c41e913d0f4221843fc8b1d12ae2b9457e82e304020b3482186631d8e1f5c5a48b3b858e0b2c00a8fe11f6a187ca4f47f98e4220f443088430f4211e41bb818915fa4ed457285e10d3e188c8e587f91675207640e8834918f2eec0b98bc1118e2d946b28a35104a4fa423c87210bae188c9f948c78a7e231c330882527d22e44876872f1126126483b4bc191ba28c483c8b64977705cc94b90ca928714fc8d8883b2342278423c88430f4220e489e8943005a1bcc2a788e117760b8c1008d4b20862fac0a5890b0b0216244ac925311b2335a4a1d1b11076468441c90ab227a4c840a981a3127a555492986cd073602b40348cd6927f46c441d8d7b1815211e54094c515451e8e29f91b1107646844f087a3005a153c4708bba8f4746c441c90ab227a054c0d1893d2aaa494c366839b015a01a45e046598a7e1eac551436186ee46c441d8a5f05ba250c49f8c350cb2198c32e83610a9e23846164361805a025c3d1884706ce0d847984c35a36220f4430927918590b3623c82cc900f0804a02814b10de494c0568d830c9651c23d1d1b1107244f429f85550936054c0d186d10d9e20043d1880695e32bc40164b459cc600b23ebc201280a052c929863b168a02b432587d6918f14fc51888c716310b3616e8d9882e70b3416b817316be36cc3269393000d05ce16682d70c9a05cc73c82dd186a42fa0b9c2d702e5391e16e8a329acb0b7451a42cd859a2d7c6d984d921e635945634e158296054c70a83269acb13fc29f90ad236220dc8b58d65265636ba6b2d1b1106e45ac3f183770312299c180874306e60dac3b582c71706359270ac6ed00590ba617482ef05fd0b3626c90f31cf246c441b883b108620f48b587a110c20b3485f84791c2a4ed4171820106da366482190f11d8e33e416582c711be3ed47f08db52202430c18f4e15a36220dc8b590bf1c2a2e747238cf8859b46c441d91a1106e45ac29f8377059a4ed43e98db5159e27845f050f383b20ba47a150f188f246c441e886110861e8441b916b0cc246947238b9d05c608046cc4e47a36220f44308479235e20dc8b591a50bc6333a166c37703120f7c387834b1cf246c48618837108620f48b587a110c21f4c567847921e20b8c10090e31ad60c9c6cc92e7170601bc1668e46a1e346c441d91a10ff62f84766802d03461edc6b54e7996ce41e451949a588f2595c0368cf71cf24a6c16589a4a087033489b90fa9b331a7434d85d70c4609f482182a69677041c6cc8b3aa1db288c4638ae8a1a747a471d50cb83b2479c1c693d505de0bfc3d78ae928c2301a862c66114f5430e36686ed2183068c01650bf94fe46945674e158a7e38548d8883722d64694567958b17c1385651988c716cd11fe1f9847f259e47c40dc81b71c2a009285cc007264234da856d1bf000d42863a190a0a15326dc4d99618a14311cc2ae853910761bfc26987fb2429427e4cb89952c31424e335965e949f190c060848b149d2ab60be9635155902860be80a12589421657c9393180d37be00c80e900aa2a9a141d3fb1bde0a0a840c84514612a9e7698aa7069541e640e8720a0df34dcab8839ea0db45c412a91e0826308040e98085026141a61aa920c9f7b13cc7de505583e64d8c859413185ca03040984fc3a9fa01d23dbc07308e6178c3db4ecd8942142402d42bd88c2198c15e4bf58ba63f0a43cc6ed0a12328206dd0b3004a036c0f391268f8f108c54a425f86a221d42f2807110f21f1c12f433b9a0e21d45d742478e0a0dbc814817521b60d4c02f833b0bae085c1239055175d10fe111837d22660c2438b817d0942142c5fa937f21da2c4c7668057087e4dd282ac20105ca09da81fc47508de33ea6cac1611b2940de1a890469b2b1534a7848e188ee01bc40587fb23423654470502b82e200b2808cc7b296e31f2807c0071972177c6624b7798ea035c5314541873a15045bb4fe38a0e1bcc7f14b5196a22022806c2dd1c9940265d7834f198d3ff61a7807310a64d6c0cf4df989ea37e26e3cded1bea10246e34e058e1e0dfa6bacd751c093fce0a98b0096ef0eec5bb4f6d9de249147b64fed834a42fa7f3c06f29813f8e8688df09fb30b74331965e9fa70eec037845f02551ffe38087fe9f9f49f46634fcda4524b627e3cd131a0a274c6944fc59a2e46d4689405380a642ea7dfcd171f9632ea7d9c5d719413ec627c815303313e9e28091f89f433e845944fa58a1e30527d0c353000d3e7ea5e8c7c9f230634869834f19893e3e7e58b109f13143c8b14c4b8e86312a7c1c57f26cd3ac675890f09eff1c149564e6f8312) (q (ReplayFast.packedGroup 6 0x1e3c9908b9f0cb62a02166c2eb0c8224d4b1186b115ca28d45b28b1d05b2068610c83511f5501260fb802900020bac29f8791034250d41bb837b19f201240ba86b1159e12cc6b541a196ce238c472837b0341083631e920283ef08340008029214619640148001041a0bac326943506da588c3e387650a7e0b34b11855b21461bcc3b2853f19e207dc570821905b2023c2898b371b72016471c420d8f8e0004014853f0d5e0db41bb884109fe33c417a820d038a519a106c4ff05d61d0c2d08a47173a1c1c4a08bbf2532052c0a98e15005a082c10685090dda13024a0cbb911fe20dc918916b0c221dbc5e2865526b1168627f89410b4201b414082d91426336c66a847d011e333c23a8e48928329fc0ba8ffd1541210635783770f8e0004014853f15c628cc58d82d9043225045a18a1b10822ce250dc8430f42087c59c494194662b8c17586431672023c0388e39126b3fd481886b4917f14fc2d18b628f8f1ac401446af800250d401442f599ea2b2c1408bdc800300a400086af05ae0bd490087c709b2231cafe865914be1d6c036863f142630e2357c00100521abc3e387890f5e1ac41aa8a5f100b0b6480947c789b257f457e46afa4020002024ccf9069e2f82000c00100920e041bb8029100a1364463966d26a23d52024c00106f60ddc01480490d5e13643d78c0b1282317c9078c331d1d1abe1bd8afc809300041bb80290d5e13643d7863923620e3441b809723b601244298c068d5f00041bb80290a7e13645748af90d6225546b98a2308de2bba000c0290d5e1364000935718bd1abe01483850d5e1f1c84246af80520e144028ed3117e1364463863911ba479c32c8935012e1d6c2d091d10d5e39d461f4a13a106321c16548bf85ea136446e8a5a900b00a457c87c7acda13623bbcbdf19ee2b341a78175096635a22d0c66b2755131e103832687cb28a456642cd944a420451a42cb88de3a620fbcb1d0b462c62014c02906f600040fb93b509b107de014837b000207dc5af8bd90f8e001c402836f069e2fd20fbc1f705ba00a41bd8001098e2bdc17181f70b42080439088370f92210c3d0883d10c20b2c27f847901d6410c6cc90910caa50140a58663059a25a466d929919aa50fc9738066859b13fc0fb8af700520dec390883b23420b8c1f28479000233d40ba836f03324c7476142cb88f203ac7238b1b06de0b348218ec312fe195416582c7168e3eb46a68fdc8b430dec390883d10c2210c3d0820105c61ddc1bd818915761c5c1a383091da6080417180eb000223941b082cd0afe1954331920303362d1c2da90c901ca00f450944c787ca07dc23c802906f6000429f87c7098e472441d91a10b42595c6bd8bdc898f131c58d47c78d3200a23bbc2dd08f2366432a95ad03361d4406695c9299a39da34cc37b1566286c1ac43e595ee07dc23c802906f600043859453225a1ddc9da8655070a00b429a874f05ae13cc7bd88391076210c41e90ab0ff61e8443083e502e21b3439991390b8a3cec0e890e706962faa1f2cae3167222fc2f1807116861a641f281090c460e6c0568f4683ef2bdc01481f70f8b0dec9da43618b364664ad6861b0c1e0a7a0fbc02906c22bdc51c87c706f6000429f81f7159629fc4ab8a4683ef46c441d87c510160dec0008ab3042e291c0fb8aca8f8f46c441e886106f61c2ca2990c30eee0e1432a86170e6644e429385310a6a0b5c2eb886d0b8a43ac0e8869d0cfe16c422087c694730dec9e34969a36213fc38292e90d9a28e212ec17512d107de25785e106aa4c6c0a586cd064e07dc16d825c95ef00a41bd800109b12b1636688af82960c9a1b0c02906f600041b083df14650d860148ac5115e0dec000853f14664d841b04ac586f600045198ab306f64d8461b48af8e1644ac04b88ae948b2f5c4228bda947320ec405835321b6175c98b4a299f9629f2014c55b005128662858fec942f1a1c75849db89ea491a442c88522d11f5e27287d6934b0e5c9ba454188a615024c5c3531efd258e6078d88880f03ac20341ad8a8e06b24a1c11d12c516fe0eb8f888b6f470c2df4421884216da49fc74b1921231e3d782f100c5155e2688bc88783155c1e0443785ba10da3b3d5d5147105963b38164851f0ca4147407b80f64b7245fc2df177922f60c08c9c9133513c44c488591ee2212032c4a700c9211e47b8c8e900f0bb44ed47d789b61ce23d1c70d24951d660e995fa82f70dd40bd40dd8a120372043c477010d1bfe28687588cb31b3437990c08b4333d44f08b9c807b082c193803d0539131e5b1895715c50d8657c87af12ae2ba20b9c649054d00a60b9836100521e8a174c64b28724a52024c6e71d6e153c28484c717d607bcb0d40298052012400382e9272636c456491a31acd0ba600391b1107244f49f48ad105d21cbc9c98a1714322b246c08ab7016a1962174c0072726316a024c02911ba0ddc0c48049276a1bfc5ed88071b61012662d88dd236220dc8b587d6805346c441d91a1101620dc8ed855501d6076494b91e71bb6001c9c98db121b640a428a895906a6262c1b782e90b4200a47bf8be70091201e29f87ab1acd1bfe8d8883722d64cac8d8883722d61f8c562874306e649b43b586ff068e0c041b582af058e2e0c6b147f9a116516465147d786e646d462b47a386c22d840b9853f1776) (ReplayFast.packedGroup 6 0x1bcc2a791f7153a072e0569529176505be00081eb095e036c58880b7165613f429f840d1076202caa98ad72a0a2c841008b1f02331ed456289308053046406d80b703d600042ad837f03960924320802903ce0b3495c80930de647dc49c874b0e9a073418995c9049500a608c81eb000202dc06d81cb049219048d88839227a0dfc29f836705da024c379854f23ee201c49c874d24060804a9e814b037a02b4151861d03a205bc0148876849346c441d880b04c634ec6648d3f298a34220e5c0b70491046605b800107c612ba06dc119254e04640f580db0c82062405b80010ab609248d8883b10861e8417a81e7059a024c37991f712721cf40e581c906da03341d58d3f152634244e8847500de2e0c5d8810105ae21221d5d1b110861e8441b916b0a7e33c41e189bb137e2a3c1d58e5f1f890b368d88839215644f441b853f0aaa126c0d181532aaa24f436680ad073601a416684b71a2d0bd605b811901b609248d8883722d607ac32087cd0312000429f825505da1e441b380930de6153c8fb88070e7a14c43a6920303de0804a9e8ca3062a1c641a3834906da17445ca82f5078733c481a876a86cf46c441c90ab227a20dc29f85550936068c0a99555127a1b341cd8c0109660b368b587430fce10041b98fc48493000429f8b2b0b462cba06dc0b70002156c08c818903d614fc2aa80db23620b3441b883912721d6c8b5913d0c9609240f381cb1bb607241b690c91f8a3cd41b387e7078654640a581bd24a60ffc54784c1873e2a4a1e1d1b1107244f404983c302a612de9298a92849300040f580db0492153c166875b0c96191c31191b1107a218436a92b509ba12dc69d8d3f1a1254ecabb865527c6285a25bd1b1106e45ac29f83730fa633c469b4249859a1d6c32591b1107242ac04983c3127a345c1ce8d08823312bc05b800107c604640f580010ab62b7c4e3871703120df4a9382ed0f22180a08cc001016e12bc1f1837d0ab659bc93e84ed06b21d4430e81e701c6046408b8d390cfe34842e884610492407a1f1d1b1076720dc8b5819f9a7a4cac6a041739a721f4c6a040b783d6000405b8173033e12da104d0e11bbd067e3739623033e46cc4f2850909aa052c0b1839504c62724664920f176208041048beb1c8616041d94263a36220dc8b593930fa6001a0cfd1b1107a218437396230786067c3a491b71c864fa432a862307c6054c693826300e90f8e8d8883d10c21b9c8db86550ab61ccc2eb8eed2a761a520cfd1b1107242ac89e883722d6067c0a99555127a02b41cd806907c63efa25bc173016e07acb1180010a7e2ca4206962316521b9c41b883d22d621847c78b2f0e9246dc72193e90caa2c84311826388da4aec34a4173816e07acb11818902e612848d989e510f2098c0b185b1118105ce0f5962313da05cc00091b1107242ac89e86e72c460f0c69681532aaa24f4056839b00d212ce68b83e38f6a34221e1d1b1106e45ac1e187d31a4d0f0e3a191b1107242ac89e883722d614fc2aa849b2aaa24f440080ad0736100403487d31a2105ce00080db8a7e2ca459787d3111e462c20640b7895e036c05b81eb000205ca0cfc84d197d05ce8d8883b234213fc0b986ed0a120f0c6639009175e05d40cf80731a0d02de06d84af0002271c05b8d410e8646c441d91a10ff620dc8b584ff0a7e1554936837309ae134c267876b1d061f9c32a8d2107ce2e545488d0708ea46ec037815307c634ac2eb887881b7000425780db198e05d469c91b1107646840f5853f02e61bb42598a912b162ebc1008327139e341a259cd390dda331c9c98d410966345425b820105ca3a4225bccc7175e14f468344b38dda1284663853f01821534683847321ca2ebc10082e517d60a9c14e874f0c2905ce6638175236220ec8d084ff1a56068c0a987830d9a0664804805f04020c9c6838fa32376019c1728a9081b7062425791b1107646843fd8839215620dc8b584ff03d6000429f855b1a721f4c6a0837d01b634ac0d1815324d2264468a817303ce2a440e782dd019a2e0c68341738092271c387940d1a0e1edc5d7820105ca2aec060817281b72acc387818901b63b32257c001165910362ae8b1e816f0df44778eaf016d0efe12a88a8877b14fc3da839d08ce24c41de83bf029e103436786d10e3d0cce18083328757153c31f83a7075611f473a876085eb2ec468487ab1a7d0826373874b0e9a2fac2f9820916f90bc665d93211a250b3636686f303460312131c6e70e1e50342a789e512fa21e406e83ab0bda1cc206dd2a9060e2acc110837d0e1e0624a06897d10f21bb406d826302c60c9a10ecb2915ae2c444ab8b2a83ef2e3c2578cc483d7000403140299f22325a000c02900020bc4166820103d61ac449b89210c9a0274174821c83d70004166802905e21e2417a81eb16ce33e401a81f683d70bd41668029000200d4259802900020b3417a88bf006b080417886b10bea07ac9b588c50b0e1c347ba803500160a2450a44b3a36220dc8b5932b272633d217ac377005250d4166c02900020bc43c484d9096e19341c2836d059a0bd4605896918bd0bd6178838506da12dc9c9853f19e2301a166cafd0a7e33c457c41f792d236d2024c3090b950006014800105d607dc02495fd0d62588c851864d0d9a1bcc01682cd0a7e054c0b887771046)))) (q (q (ReplayFast.packedGroup 6 0xd2ca14804d1f7209946f7808b05f2292c01d8e288003000401580b701aa156c0f380771f3e3d5203bc0770056000408c8b0081ab00ac2ad80b703ce13b403bc001005632040158001160246c441b80b70ab6079c29f880f18f601dc2d18c7c80ef2c044a68c7f01aa3bc461981688057000c8d8883b2342000403b837b1c7e1dc405b8199224600ac9aa838505d61ebcb2b8be2805729840158a6c8333000c8d8883b2342000403b837b1c7e57f405b853f14de06640f584d903960b8c5c541cba36231b40ba883b2342202c41b91db19662e2ca45870504ba085c4c5835d067106660008b9700ed02fe01f80c680ef000c0cc81cb09fe02dc000853f039a01dc10e80bf03ee14fc67888b70345087610e92e322522bc210ed1b11076468427f853f043a068c4a3864118662bc43ad40bf996a31bc8d18c8c80ef14fc000800309fe066405b81a300ee46c441b916b107646840e6824705c614fc8d8883722d620ec8d082471016476c05f8cb518de0dbc12e82171315091e0f588b3048d01de0e5853f0002000c27f8199016e068c0e6807705c644a41c68385005a05a40e281531dfe3ab416e80f71962255400340778a7e13fc0e691b11076468403b821d89fe46fcb2b8b8c839b29c48df8a6083472f8c8df8bf683330ddc0cc93550002000c0e5821d033206241bb81cd0c820bac3ad91cb0d9a27fc0e881a30c3a187c5a241cd97ee46c441b916b26562fca0ccc1990006072c10e8001049246c441c913d107613fc29f80bf196232d45fb82e3049606f494c80ad1926154432582a30c3e10ac1cd81cd1919092e8d8883b02a600b42a788e1191909260cc8003039608748d8883b2342000429f80bf048f32c465a89e1171902fe8d8883722d61f4c05f421d83120ddc3879599069600b40d1864d0d9a48fc3ad873315a24bda0fbd1bf18d507aeb2b800713c231aa0e6c475188d072e00081cb196e000400191b1106e45ac3f184ff0a7e46fc3a1837318da1364678876b06ee06241758cb314ce405c18082af06d5072e0cc8001195e000c000853b196d066600191b1106e45ac05b800114e21f4c53541838942314a0b7cfdb0e65036e766834a819f46bc33082dd0bba176439f92ea80070004067800100062c3c57f853f237e13ec581400380022c3c29f80030b462c2a001c001000600b4acc8b0c800700040018aff019e13cc9d640d38ce619bc2e140038002033c0008b0f06ee00045738003286a2c2205bc0d300022c048d8883b101605bc63e80b701b6318c86d9011236220ec8d0932118ee4ba43668063182631fa0b7c0d300022c0405b811998fe46c441c90ab0ee2326c0318c77127a4a5476740d3800202dc46595fd195e02dc1bd800101a646c441d880b01b638fcafe8c6d1966531464540db80022d3c05b40cfabfa2c3205bc1190002036c0678c81236220dc8b580b70e860dcc741876b00c631d432a8c608233036c0008c7e819f036c067407f890a0464275818300fd046607191711889036e35880b681ab052c0a98ec0816f000405b80d518f636ec64040d5816e033e0008b00816f000406780d301aa02dc00340d581a600040ec8dbb27aa2fda069c00103b24f5457340cf83b2479a05fd1b1106e45ac9958cac816f4e4c6584077800e36ec63740298cc20dd44f990328003036c05b81eb0002156c0148077236220ec8d080bf0e92033c0f380d501a6256499092e90296024c36684c323ee390c8518a95093210843a040d38e9246c441c880309fe26ec4df8a8f01a6024c37991f72542390c3118d371a2611e494c80b50296374c20740d58e9246c441d897912ee331453980d30126153c950800711c232e2069d1b11076468441c913d0346054c36692531c860bc2067c029017e1d2403b91b11076468406d80b703d6000406780d301261bcc72180d50232256206ac1eb005202fc05b800101b601dc06780d301261bcc85187491c8647dc2a784a109fe32ec003846d039603540fb811982965462069c749236220ec8d081a326421b347218cbb02a61ed465c40cf805202fc3a4807709fe036c05b81eb000226ec4df80cf09421bcc2a792a123ee390c69b8d1308da072c06980d584020b9454e40d3998a2eb406a9518819f33140ba91b11076468427f80930346054c366920f03322eb402f948704020b947d18066817f01dc06d80b7000202fc69e91b1107646846638a911d26341a05fc0b70002036c03b91b110764684405883723b607ac69e8247198d01de01480b703d600042ad88cf11a62cac27e84af0e9205bc0f38a2700ee1bcc2a792a123ee390c4498b21039602d424c8e7c80ef000405b8b2b0ab605bc41a883b1016079c25780db16221c1427e88cf005207ac04980bf039a01dc85186391ed21b3436f89310e4a4a34336859f1ed501de05b8093000205bc5138b2b09fa14fc0f580db005212bc41a8839039a4a640a7913d0166210c3d08b1111a22334594821d12ae080408c82dd06f20b2c06980cf0f0201da0e6c5e7164102fe000816f144e156c0f384af03d6188c320864b16522c8405a82dd017e3d0a0b7c4af0002234c4678029016e07ac0b78b2925421fa40498b2121461b344988b1e82df00a42578749000202dc59584fd01b62c440f5853f081a20ec405955315ae0804a8282e5164211b40b78b250942) (q (ReplayFast.packedGroup 6 0x4ee07581d50bfe04ec17c81f91eaa0596716825b1ecd04ee0ea85ff0356052c279855b2112212c41c86cd215604ec18a8165034309040d08a45000d068623c82dd041e3ce44d08f2282cb03ac7fa82291fd63cf46a3413b8356055c0ae817d036613745db8beb03ea16242c785951c8a08ac0f595c9103e463a03cc00102fa075403b851100b21dec02f914b005203ac03c811500ce001c93f8b8680cf00040ea817d0e4211e416e884300ce4d2a08ac2f91eaa3cac7278f1f046e07e203cc17d03aa144402c877b229600dc0a580eb1bae035408c802d2112212c42186cd0f422fac03c800729e62f6203cc1ef0ef6017c8a580370a2207540be847905ba041c066890b03922ab429795790e1a019c60c873280cf03347918f41057e24cc79640298a7e01e4014806714d629c453695d114c9044e28c962480cf00a408a807900ee00040ea817d0a7e45c412a813b000e044c17d808505de376484c8e310a1606840338c4321be010c2be858902ca085437d81b7180207240718bfd0abe20dc8b58fcb196104ee000825502fa07548b88029022a01e403b853f0ab6044c17d808505de376484c84f10a16068403390df0086059462181b70afa161c2c481c9042a0a2437d80e318021a045fe848f0abe04ec41b889b246245ac3e981a9115a1a348778cb48353323464c81a919250686004801502c9044e0d08112843b226ca50875a8343578c0004113800200a408a807903aa05f409e81a1022604b408f81c90a5214cc0db8939239641b42da86510b2e1bec212850b097206ba0d0c00103aa05f40d9850b005206aca9680790bfe01dc3d7821d02d600540d0421d8012068611486a6827b2574000402980f204f429f800100ee04540ea817d1bae00b4124802903422b24003821189e646fa0d0c05f09e607540be8dd7034253e4171820107060db41088837107645ac3fd83e5048e215c55184730bbe235489a925715561b3455885510c96306caf242118abe15742288461152a2a5c2a8864b18360fcc10895e4834307547f281a103f208745408b731599087627981d5043a0db4123888b111e202c8c5855d14ea554c54f421d82fa073c0268fe9049506867f281d507060db410e8a4915022b3416d81a0843b13cc10e424787ca215c170421d8bfe08742398a75147a386454f4029827a296403c813d00ee098c00081d502fa073c12e824900f2000409e81d5054209ac03b92b9280a297c132824703ea16342c9802911450a8603b800103aa0e0c131c36d14be14fc52d8a510e86215c29c425d827a00040ea82f90719092e045800d00725012124c13d00020754124949514b201e4000817d03aa092484c813d292a297c0d5815702ba06cc26e81150cc2091c48581c903d6472c3148f6a849300040ea8115071a05f46eb802d027a06ac03c80770bfe0be40fc824b03920924126c31b2675092e0d5814b2ab624e2124cfeb0d4d091e09e889d048d07ae0be81ea848f00040ae8157027a07540be8dd7005a03344338a4d14a508c603390fb04fa51dc1398225039252cc928421d8abe20dc8b583e510ae08c4170821d149108c68da8ac8843b3b2c1588a808423245c211413d800207540be8dd7022a032c1c693d50422044c096811f039214a429981b7239604f4328906c842300040ea93d5071a0bbc065825500ee08740f782110399087600081d50356052c0be8115019609546eb802d00f208740e681f52ab60c7a10ec00103aa0e3417782d727aa01dc29f822906d2472c31182ff12c2001c9fa8bfa841f2e6c1cf8b9e83331a2480e4115822a066453740599fd625b402c419986ca000208ac00100ee01e40cc811483d70724a0790b0833307540be8dd703960e3417782550196578c0cc81cd022657d483641cda40e13740be9171035604148d641cb83ea16140f785970dee0c7a0ccc211045602de2c48a4317d501e603b800122960754288877b016e0464048817d1bba3d543d180791e92508c7b28f2a80f34a5c03c40b7833202dc5374199816e000403b811583aa05f46eb802d211220dc8b590bf158d035625287091dd102de000807703aa05f429f80b71bae035401640798a2205f48a5877b006e57543d181d51ca201e49ea82311c9e04540e48535036e05ac37290d127ca1cca08ac1131d661eba05bc77b03aa05f405b81cf03920db40db906d12e2254c4a389650e864f8205bc17d0a22075403c914b0ef600dcaea937904aa45c407180b7110e25c44a989470c0e256a05bc77b02160454071825502fa0754728914b006e14442ad8c1f02d6576c0e681cb0aa602dc21391f52c221cca05bc5112b1a51b486480b70e1a492439b40b7833215fc9f280b6839b14442c4870900c9072e60f810b0226045401b95d5039607345fe81eb0ea6187c29b41eb83d6393c15041eb841e23c20e6c13d084e187c1da90df2c2230844f541cbab1a51b4864861303321c345f841998b3616b405b4119871a205c9f486e70e123b945f540298cfa00a206ac4f303aa05f46eb963522961dec01b85110ab63944836929700f208a40fa85850b1a07bc0f985930b2e0ed49f28bb717d619f485588391ef6114405b81c90a5214cc2258963084a193c21140b78226042c12683fa80ef574c000402b83aa05f41bb9127039e45d40f2815d0a6606bc5b481ab09ba) (ReplayFast.packedGroup 6 0x6e410842138a7e13f4ab8855f10761fec4058a8d1a062eac43184e300c6380468842118caa1d2434e869505ae018c3118761062e384a0d1c5ff1e2606ec0d18d38827701ac014813b000105ce035871d0052000429f813b02e641bc69d4173800200a4035871d0ab604ec29f84fd2ae2157c42187a110761fec405821102e6505c03194870d9a1c9489a900f108a34220b9c55b005201ac27e80010e3a04ecab8853f0abe20ec40587fb10861e841088233107242ac89e883722d6063419494210982018c10094870d9a05cc6a586f1018a02cc256839b0456126410989cb14ee265a115cf97208a16ac3de907e842726040be92950c96394c2a88e290a6249ac21180bb01861c641118abb092e009473781c5078e01f402e42118e3a17fc0998f1320e606ec24c8ea5083e068c3ad86cd0e4a1c045498d0909c62ec20d1ca91175e3d64949413b8e3a074c6ec85ff1ece04cea7094ff1a05032e0be81d322e2260412a81ab28424782035c02900d631f40998029019601ac5478d3700c611e40008d0509f604ec0a58161253234a469e8d130f9e1d24700413b805201ac682813301962a3c69b8721107a218442187a1107242ac41b923100c600042ad813b23861d2469481a304220804a43831d280a1b34ab381b71f8e15448f88d1f092e10da108c0291a0a2a3c69b872110861e8423c8bad0bfe0b7c2f1807105fa04240568e8c834700a45478d370e4220f443088430f4220e485584790a7e59bc32a96270d3a068c5d694870d9a246c25681bb283904ee014806b1a7904ce01480cb00d62a3c69b8721106e45ac3e98d3e80d7032c099806b005231fc014957100d6156c64d806318ee179c24c8ecf29a501ae000817d0e160cbc9a38511005214fcab88fbd0abe20e441e88610276052c4378d071a5634e454889c1138a02d4057849b109601ac36683a30e6e175c0cdc55505ba021c40e869d0c0a18ac32e885107e215ec3a28800827714fc0149571000205f4385832f1f7a157c42187a1268e066c981805f02761b3469c8a911a56212c0dd821282774c0c28883270e6e09bc09d419b833600a44f68c7e83370004288837d005227b455991330a7e55c42b18839108620f489e87a110c2066c0a5910d062a06f46508d391522018c05685d72b2a0b74a22869e83371444a6b805f06fa05f4024944f27d627b43bc86eb1a722a4416e8107019a035c0cd91fb1a4104ce0658133042108a629f8fbd042b32048df8c62842300a45318c7b20f23202107c02918fd07f60fa924c8267032c09941cd8a7e331c1088d2a806700cc1534133800200a40be853f2ae2158c41b883922d644f485581cd0266470c3738fbd03d607dc0a58063064e080409d41f78a7e06f403180ad24a63efc03a84bf00d107ae5498fcb14e504ee2889303064e0c8401c808b002a0c4c25287092af104ce0e6800102660c3c09d41cd800200a429f95710ac620dc8b593b902e506a6288817d036645e401b963527021c3ca278ca10fea059403e8271212e2ab49948d492c65059601b8fe91dd201344b6413b805214fcab88fbd0abe20dc8b58fcb198d04ce0148d40819700a40998c7d026600a40658001238634a469b89bf1376074c0be853f240e341426e813b175a37640a587b52a9a344a09dc2db0bc6068c15e86551a3e038c7714133819604ec3a481650001015e0be81d322e2173c02b81c9036e478451b93b31786287c09941a38aba11cc2f1952082cb074c0be8e510e16144439c914716f104ee0658029000204ec0f785971376513c4a686e717d504ee014813b1a7e34dc29f87d3111e462c2ae8d048277032c00080290a7e04ec09e81648323074ca01416598c631ec640870706e21d0c29c8c7081430dfc050413d82fa074c8b888bd2702226209dc51103a61ba40fe86e7215258644d3916312f2272c4cb84f300be0dc485040cb800200a4048cd3d1386144463f89c7240d00a60148191000101de0ea817d039e032c5794029800207540149467012214fc03b85a317ed01de00080770052024409d8cb5000201dc0148091027614fc0fb84fb191104ee0ea817d0d8e3d24a338b9306c63cd2048c00103aa00a40be8dd7005a13cc03b853f01220e347aa9467070e231c1b6813b06a233c4605413b98be46fc603409183aa59943be40678356057412a81cc805300040ea817d00ce04f4171802901d601dc09d816504ca229471e80910351059609d800100ce075409e82e300ee05f429f81b309e2068a09dc00100ee00a4033813d03aa0b5c0be82e317263cd409d853f1bae53e4016908910861e840f5805f04ca33740b241eba11220e485584f3035638b40a5884b24d207ac79582c1057e3dac75c9489223631047b141eb84ce3d9c87f83d9185104ee0ea82e302fa452c3bd8f57029609c4132813b0d8e06a65f181a19eaa3d241958f2a82cb041c23c8475184d04ee2888dd7005a212c36687370e122faa03cd055053d019e01480eb00ee00040ea807900ce0be40fc81eb1eaa17fc7f2816480cf04ec03c802900ee00040ea817d0a7e019c0d981ab0a1602442ff8bc30452068209dc079005203ac03b800103aa05f429f8dd7005a04ec7f281a905f207e40f5cf551e56091491941a980ee14fc000802900f207540be8dd7005a04ec033cfe500be019c003927f1489))) (q (ReplayFast.packedGroup 6 0xa40008b4d0196052c0488067020e0252033c05700022d34065814b005202440ae825513021c740be81d322e201ac2ad93ed251e00948f084dd06da037c1b480670a5214cc29a82271b8a046c04d87cd1b7a1d84366891b103642ac8b588391f8a11547bd409b9a2a1ed468340918a7e3f0c1cf8d2c80af00040148057012231f400081d300d600a402b809100fe00640be87570a1604f4686894d251e2614014837e8123470c0484095932a1ed44cd40578002074c035809500fe026c014817d0a7e31f44a8894d18c631c42888e5118ea2e04481883722d63f2c640870b19de596402b82191bc213ba04ac0290002025408d80d91a0a34a43da8d1281b3427c06c87b5134e268cb0c40d9933a266cb0c4095813600a47de800103a601ac0be853f029645e44dc89bd1a0a34a4662849b02aa053c08d8d1308ce4ea4498839d106e20e441d923122d6200c3fd8fcb1a7e213c68f83bb122a2fe4679909d07ba17043338745012a0364ac0411b805200040358107826e018a04dc029000204f46948c7d0052000409e8d05137e26ec0be81d322e201ac5a689810196052c0ae87b5004a344c1b48a4f00c501ae014809b18f6026c03584fd0e3a00a429f811b020e04c40b980c50276052c63f854f14c64a640318c7318c6085432587050ee222043b0413b800201ac38e8173018a046c09885df0a7e13f401495710abe20ec3fd880b013605f463f854f027505ce035811b0262177c29f84fd005255c42af883b0ff620e4401913d0136298c4a7894b016605cc63980b5077a276a0b9c06b020e04c429f809b0052318c38291350d9a31fc03184a904521dc472141078a7e01ac27e8029023655c42af809b14c631c441e8861106e45ac3e982dd020e320209dc50b035e06c46088a18826300a404d8c708237026c035871d0002074c08d8131010a04ec062850b22c504ee000806b0136046c0988085005231fc0e984fd0e3a05f429f84a90276157c41b8839107a48c48b590ab10c225444a68c63202231c47e58c810e9237640d9814b09b649a41cd8ecf0aa211fc63a83bb0cc6541c4a4413b805200042288fd12a7611cc07183f30896235c4cb899509ba015a098c02902661c742ff853f1f2a1574a6e904682370004014806b013631fc0e9871d0a7e04c4a038dd909ba142c0a580c5023631c43da8c728237235c7e8839f1902046c031413180d6026c014853f026215746384131805220dc41e916b10c22e0463887d319020b6c083d5312cdd034616e80d7020d02be1cf8bb0813701ac27e871d0052000429f809b0296058406280d12ae2157c41c913d2156246c93486cd073604ec0cd87b5015e34440de8b3100c502be035871d0002026c0b080c5029600a406895710a7e13f42af8839227a42ac48d86cd24d20e6c09d819b0f6a0e44368883d10c2126c2ef813103461d240b98e43150a266405741a380d61c74062853f09fa00a4ab8855f107242ac48d86cd227a20dc8b581f703d5066e29f8a8324a606f40318b3119f504c604d814b00d61c740008161018a14fc27e802901a255c42af88392156246c366813103fa20f4430815702ba05f40cd837d0e2e59bc95490e30caa0c5434e82d71062084c82a90b3013258ca0cdc13b0136052c035871d00020584062853f09fa00a406895710abe20e4855891b0d9a20f443084c10eb6188c40e413b8136052c035871d00020584062853f09fa00a406895710abe20e4855891b24d20e44368883d10c244f424d8d391522270468389910bbe02be0de80af033504c604d814b00d61c740008161018a14fc27e802901a255c42af88392156246c366855b0bfe04cc098875b20e6018c3258498826317fc01480011522341c5d780711ece069473440d180020344035871d010a426409d813103a605f40b982e5040208c20b9c02900c504ee5a682550a3504c6035871d0002034404290990136052c0b080c50052271c683851b0f6a018c0988d1481a30004014806b0e3a04cc0e99232813701ac27e871d0052000429f855b0aaa05cc09d95710abe20dc41c883b227a42ac40581a3284207448e18749018a126c1088a8d136226d468189b70166018c1009487063a1b3448d84ad029e0e6c76483a30aa238a405680bb0186084c00394052ace1c140db87251c1e47c429b85db013634741f380d110021d141e0421386fa1c5c4c09448842301ac38e800103a2470c062849b02e61d240d182330a7e13f4014813b2ae2157c41d880b107242ac4018837031a156c2aa821104261b3448d84ad02aa08ac0318201063a5014ab3801b001a06dc12087e707ce14dc2a88499018e06ec751424187221d143a382410bb2177c2ee89930af64c8c3dd83fd016a10444508499018e3a02120c3910e4e1c94382870312ea32e41ab83a30fb908ae29f8a83144229ca109c1a300525512108c1d1254e05ca0e8c1a300d600a409d957102e6074469c80290a7e018ca4386cd1a0e288466341d186fa59bc1ac8ab325ea257c220905706be3fea0d1c53f00d613f4014813b2ae2157c41e886110861e8441d87fb101605cc38e80010ab617fc09981a323861d24062821303a2084436687250e4e1c14a6e8a7309c62e3a108c21109323c3483884ab0376418c5ba8ea08423390c03141d182fa0df438b966f22660d2c77e81d10a52) (q (ReplayFast.packedGroup 6 0x403c874921462d2c36689d319724a345d04079a53214fc2b08839227a00a46838cc70e0a01e2048c02900d6015c29f8fbd0ac2018c41d880b000233ec65d8d1510ea1d245a58ba280ff2a0c4588a85152224c436690a300c5012603a8067008200a47de805700d600040be853f254e2a442b0883b0ff6018c68a8d2b1a0e271c4318049175d01e605a814b0052018c29f856110761fec41c88030aaa126c059839d1262218c0a79087101a1b3436786d107260fac1f68625290e21545c788f302ed01d601480670122019c03a80290a7e3ef42b0806310761fec03c9299029611bc09b893110c61b34a4380ae80f300a403a853f0082019c67d8d1708ea0e7a03ac53f0052019c020805715062a1423384c080cf01040148fbd00d600040be853f00ce158441c90ab00c6041c7e386cd214634f2033c02900ae01ac033809500c6588c03f40678052000403380291f7a14fc2b0883900ea018c42187a110761fec855804100f234146898fc70f6a1b340a59487175a0b6410f407980523ef4000817d0a224ee403c92991322341c0a584ad08de4c0c366805f2546328203cc001277200a468a407580ae00a40008a8f2772032a033cd29277234aa020c0291f7a015c035853f0ac220ec40580410fd2019c03a871d1a0e2a44663847510ea018c5d7864304020b9c05b82a7015a18ec0a5867b28b501d603587e90052018c32180750cea11f46c88d3c80eb0004014806b0032220c69e406780d61fa429f856110761fec02b8029000205f403389c71a0e2a4423a8063268a01261be804904020b9c55d879106c1019e000806b13fa0282020c0291f7a14fc2b08839215620dc8b583fd00ea015c035806703d6018c321811b012a04ec23a81310aa201e41d384632aca11f486f874d015a01041bf9203134a0b5cacf40798052015c29f8561106e45ac0f5806b1072018c41d87fb215648c43f180788263331c8dc8d4080f304ec23a853f00f1046e014806700d60004288884700ff350401481cc80cf00a47de853f0ac220e4855883722d60ff403a806b00ce1c7403f83f308fa067c31f83a718d20e6c86f8919115e49a203fc02900ae04c429f806b0e3a158441d87fb107242ac41b916b24621f8c260819f0c7e018c03cc39f1a12348c1dd921701ae05e45d88b170a3e08041738bb7053e0a9c180827f015a0dac15c91ea80cf00040148fbd0a7e01fc2b0883722d648c41fe807500d6026c03383f308fa01e41b681c526b2112432a866f09ba13a47c38a7b1a7d01e603580290236018c321847d07e6000404d832907fa1a1c0c6813d08ea01e469f8373207a414c1ad8577104e1f6a03cc97b130205f4288870f06963a241168b1304020b9c03c413d9a0a0534683411b80ae01ac0148a8f029a032a033c05700d600a4033814d0196350468386111a41032e02b813c80ff00a47de805700d601fc065811b0fd204f46838475005201ac3f483fd00ea331c38e853f0abe20e441d90ab1016018c3218875175e080417385f1176e480c9f8858f155d04f60148a908237032c03f871d07fa01d4014806b0002046c1bf92c50a6a20d441b883922d642ac0cf846300c504ee68491b91971046e01480cb00fe14fc1fe80751f7a015c098855f106e45ac01480570e3a00040be837f033e449c96281cf127203a4366804d2a2a212a065c05700d60004065837d19a619d409e40cb8002260403f80291f7a01ac0be853f023605940ae813b07e6306c23e80ca827714fc014806b023600044c08057026204f40aa813b09820db40388cf100c62ec41a28d4082cb14fc014806b00fe046c00089810e3a3ef40be91430356137402f815507e611f42248867007200ec75583a72959055629f80290236015c098855f106e210c8b587a10002260438e805700d600a429f84c100c6067c09e836d068a33c45d882d51a4504f60be9127258a37bc0e7413b8a7e00a409bc39f1a1104c6ab9957a82370efc4cb8475093d01fe035800102fa01fc3f480a1020f4fac44140a1805234f203fc3fd00ea00a47de80570a7e01fc04a80a112f246fc4e540a18002144401480a081b3437c8fa831e812b14fc5478d051a7e354c662407f80ae01ac014800102fa260403f83f3183611f404a815d0136032e012886726e5026e9c089be812b01ac23e800102fa015c0149179151e341423a8f6280ff00640be806722f24afc38781a902ba0594886831b00fa0d2455682651dce3ddcb194067951e341469f8d1f206a11d406b898880af019c014894d00d600040e9806700fe006402b817d22e2221a033c00103a6096402bc11b00d6019c02b8029012a2d3c63b800103a601fc27e80290a7e31d4639944d106e20e47ca9231100602146388ecf05e62e6204ac0670002074c035807f00ae00a429f809519f6342c4918d16812b31c463a8c4b1901019e03580290002019c04d81f50b0a003c0f789a3132a0ed44e180cb012a266c0a589310d9a0c92065c7e9091606442948533084618fc4e1409b800205f40e9917100d600a408d80d91202032c0a5815d02ae00941b48107013634aa083c5292956018a065c06b0002036406581d3120205f48b891e1036e07240858e3c81bf0cec66340d980ce00040be81d322e201ac0148191036e0aa48f080cb02ba2ffa065c00103a606aa033c05700d6) (ReplayFast.packedGroup 6 0x83e00b82e30c99035600b817703524ed41b6800106f636a406a8cea80a31d0c02841a98352005a0bbc01705c608140bb420d8f620a2201ec20105c60c9c0d78ff11be6542c01e946928e1082600b82e3040b07741c641f7a8b617dca59945883d717b4ac841d19bee37b42558dd0839b593c41441b385ba32920d7c327028a0c7a0d4c2e312b9068e0d184eb079242ca0d1d09b089e14cc7904179a29e46ea028ce6b2319005e0288017000207745e9416f83aa00a456e4051802e0774028413986aa2cf205bc355069e29f2028c17902720ddc0c4870f0696299c014801703aa02dc0168ac10346054c03680511c363e8c886816e834700a40ea8b58827300a400b81d5034604e41758ac116b233ac16c834f202504e601481d51b5a2d6467581391b4a214c3e890c4834700a400b81d506f6174c6758b5902720d3c3c24179805236a40bc8029002e07545608dad16b20d54282828105b233ac1bb81a305d60dcc80541a39b5a36942f08661208e17e482441a196aa05ec58a41799aee00a400b81d515822d646d294730d3233aa00bd1e7002d05565178a3106e60ac2065c3550ff9005e03c80170342032c53f806d291d032e0d081790196005c06c81a302a9068600b8b1b02f2032ca338017034606845af41a3a17a14340d441a196c62d9c0bdc351043246941ba8c590fd6222a0bcc0cb002e20fc01681790122054c53f806d1de238b47d1922c82f32c6c7aa8351161a2d8c286931f2cb2068418b81a28197032c0bc404986ea198402440cb8196005c0008f55069e2d6206cc219051d03565ac88df123e36b2065c00119d502461a78f54802f01e400b87d90b7e243401b804d0115005e00b80d528ce000406580911baa45bc95f80370e1e3ba206ac017000232a4374802d000233ac56094671b4a0b7c65495dd1b5a1c1c2ac854309361ba4b1a8a0f141a144410c866106ea05f48a5877b00b2057406a874306261dbc444888d215620043e583e702f638ec1678d8b019a09fc3fa81c91f5213a4386852908922aa46af80d90c9213d4aba8295176d005e8f38079036633d40d781b302fa143c8a8871b002e0db4a338db5159636bc38387430cc21dbc44687cb2c6e033448641b3835e143ca33817d22a21c6c00b836d00b206cc0038cf914fe249c66741b386a24eea00bc7d90b7e00dc76b8017011506be0bc800119d600046d4800115820b6410c825f1abd06a629194f483473cac78f82371ea9067e296926b0b9e330a0cdcb5b16aa2d5c4938b32832315fc102820c83070b6412f413d84320b6c09e417980022f4a0bbc001195105ce37289e523661d6c022864b23c505966cb875a82ab2b3c53f8acb146642dc2f28aa0829f007400781ef03e6104c0638643053d04f609e8fb4829b0dd4711413d90663fd47f58fe1204e0b1c763413b8432097a09cc36f19d504de75481bb1e2d041e022820881bf041c06f8239047d04c60fc838882372cdc716410781be38dc11a8e4081bf393411c8f8481b7121c32185490271032e16c82db157902de38780da816708cc1a882192caa3f22057c0510361028600a8b3e81374ee43738db70e122fac386913903fa0c849818313205e008cb2340958dce20949f48327071a09b464f409181220e04ad0409183021c3c52a834b0122443421c409183020144981407f86a2201203cc1f9071901d61b6838680d7178481b4067a2a61f4a032c15d098d015e0c183c910b5012686991a4808305f40e9896e80670eb49328330800300a4019894d006601ac01480630002012463f854f295500060148041000220d4031883724620194019805700d608a463884751f2a31fc173864100ce1c54388875b0e3a1bec2d7820528b5019e96592ab18ea2ddc32a8ef280cb00cc0148049254e31fa024c029000200cc29f805714c631c423a839f19010006019802918fa00040be802900d600cc03380490a1601d4677870b27d617bc33886750cda1b640328ce480eb14fc63884fb042901260008067006600a404d8c7d00d6599c02440678066015c0358029000214fc7de80670452298c2b088370f9231f4631959d19de2e0432a867506de2ddcb1b4067806600a463b8041000200a404d803300d631f4638851100ce31cc4988c7f0d9a44ba033c029006631c423a870f00023ef429f856110761fec035804911d60cd421c8b810bae1b34038923722ba3c9c63a40498066083a020c0290066015c531403380ae00a4000853f006607d40f788a7132a13ec47f8839215650845db8161134500ce02b806b005200040be80410942142c8e18161061e34f4024806700f201d441a883b1086202c3d080631a2a341c4e380b508de037c2b2820105ce2c4ca438dd700be2864a0280330dc21bd474c93770a4e006c318903b0566031c5b785d50d463a1203ac04100ae12a403a40798002010402480670052142c8e18161061e34f427e806b1b2a15348c984bd0d9a1b8433688351076341c663880b0e0a1c9443a80630bae2ebc321820105ce23b435b4075805255bc00040678a1612840be8717045e2acc21f805a809300a400091c3061e34f41d988348083015c0358029000214fc7de804100ce01d4024807f0ac220ec4058063012201e467f8cbf1a5621d43a48b4b174d01e6014853f0ac220e4031883b101642ac02b806b0d0e))))) (q (q (q (ReplayFast.packedGroup 6 0x5cc0168641016e00f424880d30d6a17d40478035043a08f45698b8527262dfa065c6410eb6588c35c83971d7a1af42e185f50c3627fa01ec6410eb61b8cb11838506da45a42a888f7110a1cf4298874d24d610a42f492031f1a114435a8f530caa17447a380ad043a4f5c02f876b111a223c3ce918b0202422406b8c94803b009c1028017005e0e140ea81c500ea242c065801d01b21b9c9f488250daa191c5c88ab7043600f481881771cb9036600b802f00ea009c0ea817301961264016816902ee407c78882dd1795032e0138205002e00bc1c281c5121607540e1836d00ea1544325872f252a1d6c0b981690a5a1cf4298874d0e961b8cae6802d24060e940f7859b0f46437c26e8e29084602b410e961308a2089479e805d0caa017c05b876b111a223c3ce918b021242240d940b7800232aa00ec01d001e031c209409585ba3bfa03ac02703ba005c017807511ba02da03ac017005e025403a9623016f00a45344095804e075404a8113002e57f417183810052053409f8a4080eb005c0178173002e00bc089802703aa000455e8a690dce00f409e8a40805f009c0ee802703aa00bc05b807506ee3b4c00b943503122dec0148dab1416368c3308ca706e61f4c44490ab01961d6c82f94810c520d2a017c02900ea0ddc7698017286a062401381d516f604640178a071b4e0dcc3a1918d111242ac08a82e3157632943e680cb01b104565e78355208100be08c8075005204541bb8ed3002e062401381d516f604c43e6802f15760b74a1a82e30402055409c866106e640520aad1250cfa18d414f413984020b8c508908b28e2480c056857f194600b401e9555214a032a017c131023201d400b8377286a2dec09c802f06e61f4c492888913ae42ac87480cb20b61c8c8304139802e01d40148119022a009c0ea8b7b17aa01b409c413180ea00a408a801716f632ac1b989271909046e9359382823301d4014811506ee005ca1a802703aa2dec5ad83730335045600b8b7b15861c041bb9435157a009c45a81d5145a3b4c0c48a690f9a1f4c444888b2156202c065806b14820b8c55d80d984021fe401e40d58a1611140239447279501fe023935f054d01d601381dd00fe01d40148ce880eb01fc03a811301b2005cafe80d50e0200a4936888921560454320875b0d9a05c401686f318cd045672581a9000d044e0008a7881b3000458a40d5805233b2065c6cd0de640aa03fc02703ba01fc1028017019603540148dab01b219043ad86cd1f96329c44486f3215640aa06ccdab1b46469416e8661111622343ea879d10c2214c5e882e3194e08041748d9908e235fa06ac001157d032e013807f040a005c1a980d500520364013811301960d4c9998381147d044e1a98da705ba51cc80982e317a903661758641286a404c3ad81c50d9a3b4407992a481ab01fc102802915860dd448f88df14d101fe03a807f016f00a45ab407f80ea0254102801701aa02dc175864100fe00a456e8b07040251c417481cc81ab009c00b868700522d6ca2b81a10fa619840b7888d160e0b8c3ce886104020ba44498d98816f00a45aa4095805228b203ccd7121f501d60ea8027870e0ddc00b8027071a4534014807505c601e404a8a6918ce03645834095802e479c1c682e328ce1b9c9f48095104a0934323809197d616242fd4075802e009c1558511071a0b8ca33817d22961dec02c8119022901ae2829068805708cc32b806a804f00a400b9467004e00ac08d8da2805700ac01381128057009c00b95fd00520244a3393c302fa282c6d58a090cc20b7465387d300562234430807503f22f441008d5d03ee11dc2c380b70d3501d6afe8dab19d21f4c446886105ba198402480cd0392472c72986231afe11c434d4027a3ce01d4013809128ce001c03c9495011e03541a88e5500e22cd2065c37500a2329203ac027002e00a4a3393c3140e281403a8377005638d203ad5fd28ce4f0c6d3870124da222c405800700f221d46ad4027a3ce005c098807528ce00a4013813100f2032c0d04131804e005cafe809128ce01e4a4a808f0bfe17840358e6900da2c72013c0172bfa00a4a3393c302aa0ddc769838302620b8c2f0882d0056162c2c88a11293a009c82c4155802e024401493c302aa01e40bd83730353249c6654155a78657f4676807905ba086412f8d6082374f0c089c079292a023c08d402b83120ddc89381cf257245d46f7802b10cd02de31192028123082400b9467035239b49e1845100f20e1ca4a85ff02aa0ddc04880b7000e044c82341a98052082400b9467157e22d455e866106e646d4445888d10161f2c43081a906ee06248ba81e50262073c16b85e1019a1a5c1698623042e494455386cd263628b20d4c20900522afc1b991b511161f544058a690e02519c55e8a790ade07e45208201035228b485b898b0bae385a0d4c201157a2afc12c8a9b281607dc2ef85890e4a1b345f5407580ea06a2104c205002e519c564802915864f0c51a8079292a2a8c04785ff02265242102d5fd002d06a67368451056201e20bbc9d5080e356c2358d7c81ab063403c8233069e01b459e4035a9b635d407980f91ce5005e107801705c6081400081a901aa005c0bb820119d62b045ac81751c2a1f146d6874306e21c1c01a8da50cc21dbc44591a12376357a06ac20901aa) (q (ReplayFast.packedGroup 6 0x446de420f80224cd2104c01119cd0816008934083f3004495041f7802230120f2c0111dad077e00894d483b3004435f41d5802218ba0e6c0112c3d06ce0088d9283630044a1b41a9802250420c5c0110315068600891bc833700442f94199802244720bbc01112d505ce0088be482df0044947416180224d4a0afc01123f505560088882829b004493541478022459a09fc011230104f60089140827300445b7413180224662096c011240d047e00890b28233004431941158022422a089c0110b3500960088024800713640018d32820f55c4ad18a8a82031c2c70240d98eb60356320802881a71c5c0f881f506fa06241a640cf9ca600a2065c0511299032602889aa816f104c01440b3853e00a2057c05118f502a62be93968137149c980409780a231e200fc0110eb62b442a5850d2c3500460288011003e0e5400089af24b616640b089508023004400fc051138d0066144802a8023014400089af00324ffc45489a70022234c0a989970f862674aa888f8802300649ff88a9072a004400f850f03ae28ac063899d212a265a03bd2f50059018eb11802880c30f5472c4051800600a2016c2a3005100ae1528029882a00a40158001125600b426c83950b3a2ada016c41500022fbc495802b0052018c26c859d27d2209437383b7005a025c1c68e3d12e64e52016c825072a144404d8645098900ae20a800117de018c0158f8b0052018c01688dd09b100b6015802d00c6000420a8029125613649f488250dce59941c68c231eda2b445579394805700a44f284d880530004014841517dd00a620a802900023142014c4d9005210540008c0300562bd403195fd18aa0dd4028402b882a00a40158001180500ae031841500520004015806109b257f462a8fcb06e2222489e806300020754497892b184a57f462a802d0a8602a452b8077186256e4064909481530754a7c8dd90296055c0de8041128901de49589270ffe313c4428c3a805700ac0168061a3861362015c7af09ee13640308c4f0056554c3c38c5480c31ebc26c806101663152030c7af09b218e427b8fcb06e2222c40587d5251a1b341998aec8053105403195d300c600a462880af06ee018405491e680c324ac0ec807726c23cbc0308af4815f018c1bb8189050502a605480968083074c02081c7251d02a60008bef0002018c0ea8af514ae309426c800109aa315438080a9186254640a585a924a502a626a8c550a9e24a449683fd2b82313c23b88e11116217c067402d805a018a048c717030250343a48717255608bc285800d21a2153c3af8eb72649021600089aa80b7119422f8d02806b4374415400d806a0604250850b0e3213bc1e5805b001a022c04291c30b12520c0d840858e32060428584a10121003600687190b1206048e1822315760d240428381290647b2042d1c3010a029e0008c78810b060438c8223069216248e194830fb1016e00681810a16128402d82e5044602142db891d04f1016e0c0850b09421c642c491c300b6077c05391ec80b7142c00680a9016e00d42a7952f097a1c640c0805b183a02ba02dc75f24be016c7a640b78246047c0d540af8c960bda054d1c303021284285858929061c64606405b825a04bc91a400d8302142c250800d0b6e016c48e89ea80b71c64111805a801b1c642c481810a16470c250800d16d6029ea4180918baa0d22006c0910a1612840c08719123a13bc2e786b50122161c90184a10a16060438c84ef0796175448e86e50122000c6a8858d0b1616248e1854f01aa2aec1a4827b010a02a4148800d1eee029cb13948306da0604250850b0e3213bc1e580030b1a162c01a854f097a54bc20c9613028e14dc3a492db000234bc5458d35124e3402006c4930176584c20e800d0979029e250850b03021c6427785cf123a029c0578ec5203a0b1c7ef40af80062a340c084a10a1635446a792fd1a5d02a628581810942175438c8349012216242c391c305464b1c14440a7814e4064810868b2045029e05386910d1e4092053c1992035024628584a10302354401a91c30a9e1904325809101aa088c48e952f04f655f404284931549024632580350a9e024414980a7297e4f2a053c0910c961c642c6858b006a0604285854f09421d5404f84ef2a5e0f2c0ac941120f902462a780350c960a7405387550121029e325854f16d6041c9e540918a1612840c08d5101521c642c6858b09de14dca9783cb014e47ba01ac1810a9e00d203acd8f1cc900d6285815f29b1000e1ef8002805f0b6c44b4023a15644f4aaa9541127900360068023028a3bea013c637054d0076ae18578802f153ca534003804e077403a8017005e009c00195990e1e00b400e82d705d60b8c1c08909006a06241a5834713f6016c26e803d0e661b3486c8015003600346689091045a3edc48b80cd0b0e0a2404880af093205dc82b9077058a3fea057d1c51c5211448c340918f321e74855883d211205c4583403d91864bda01ac9090e1e14440c0843914aa0d2c36b9483015d00763268003802e00bc00e82eb05c6000c37393e9104a191c14b80908007009c00e838105c6081400b802f03aa05cc0b4808f016e0dcc8208f071cb606540018b06803b005c0138385038a00743208035003e3ca470f8be8806b005c0178027040a0e140e2801d029e032c03a81d52c46) (ReplayFast.packedGroup 6 0x33cc0378f8110310dbe0008c7918fe083c0758481003a5344912948d06f1083e1078051000231e424680cb18fe0acc06a836f0d79083e0288a62810345c41cc820e80f7020403d816e804b07c401240f58ea203d2141c57f05050ca614f832883230abc0c840d188ca0342142c28501650e0e2f68b5282e7032c0b942e1821a59a2020c1f300810a9675780ca83fb07f4065424da842032a123c1f50d8a044a115d4f90455090616e897e83bb160412040f980a2091a079c2a5049903be22c839d01de03e40798b51213903fe1ce80fe81df31240778df88223151c014947e803b0b8400e879481b733f40378b22803b044406d838905ae00741c181dd0c1634846a08d0721262cb21c4d0bb09ba23a21c3c0d71a410c967b98387192d0aa60b383248223044415780da8223121c00e838303ba182c1548111037e152496d856d09b60dec1c491f1290a27e21c4ce651a42117c68340db8706121c96d80da82233aac088437b81d60dea1c3cf91165507760ee879480a70fcc2a48052870b01446904383870627d4028801d1a790e0e170838313ea23a4287848725b6024c888801d00a20aa46838d211fa6035c1cd83ef01363f3a170c2e1003a0144548438391d2143c00e838180a22cb2170c48725b60b8486f82d2825304a404741cb8396032a012d5ed00490dee75f8edc86e30dc468a437982d2298c63b8c7318e23b3c7f9846b1e1103ee1bb848101f50dde0288c7e86e311ac68340fd8a4a54ca078cd071a2a26445488baf1eb22732076c0ed1cca03f4078436f81aa0b2c125c24b0d7103c60788e0c86d312041ad436784060a9a1b2c6731e3103ee97e84dd25e257242248531059503b607680fa86c32e842358ba286b7113422584dd26b9015624092db02d1009604c8055004903f607e8a991cc90d5e0008d30869f136c7b740fd953203f2020c5c5008103fe229906481ef0004660408980022a2a029c0531f9a0222029c04d00a503d685791a881e303dc0788dfc81db03d407640fb9ce203fc07d434d86e62a4a1a5c4691a010d1e7be8f9d068b0b047bc433b8676346c2328a8a867711e42308a868067178c7ea400587d20014311803286731a8479940ed953239c40768e8a820b07640828024866310d4028833104610cd62d2910486670aac3ad433180a20aac060875b05d63d1c7a6848921be1bcc053432f80023492141c58707ea05da118c0011a6504660ab8dd8815f0c6c81c83a480ff0144003cc7b000201fc69b8d3b04ce0a0c0578d39244a2ca4a8f86f30a0e052c2a3870119b2001c0c4926d1112222c89e91a124a6196c6888bab1ada08c46818f4b023101fe0008267015e0a4469c402980fe00a2194cbcd0051005e00b8028804f009c0144191832200a20a7c14f00510c86575802884bf097c01440db81b600a2189c79100510936126802885ff179c01442fb9b3a00a217ccc17005108d611a8028846708cc0144231846200a2117c22f005108ae115802885ef3194014417f82fe00a217ad271005108a6114802885e32d2c01442ef8f2600a2176c8ab00510bae94a802885d353bc01442e7a90e00a2172c98f00510b8e33d8028842b085401442e1886200a2034c069005107360e6802885bf579401442d3917600a2166c51700510b2e45c8028858b52ac01441a9835200a215fc89f0051045608a8028857b18d4014429b853600a214bc2970051080e10180288417082c0144295852a00a214cc2990051030e061802885170a2c014428d851a00a205dc0bb005108061008028857318c401442b385da00a2157c2e700510aa63218028854f0a9c01442a58c8e00a2151c63d00510a7614e8028853f0b9401440b9817200a205ec0bd005102be0288d3900a2349c13382a30a920a0c69d8559054a2ca414f8d370552340c057847b02331ffc68e40af9a7602bc3e681530ab226cc3a182af0312196c5d581190f72555401480ad0c960804634861f005504663a185430ab222444118521236a3a5c08c42af8a861ea43c790ab0a420aae3258028853f0a7c68142a99652001c0ba849b1a6e42e47d087a70f1e2b6c1e8887d21b60f3c68142a5a44a099a151c0511a4e099c69d8d391a2202bc91282a31a6e2ca438085590e86008ca2f42a393660a86373801e853f054c286829f1a3a4f143e18d10853f01bc0a984f90936117c1dd8293000e1c3c39a86cd02e22084300918324ad0a4e2ac870702ea46748dd4291a5b6106c8d9411b823600a2147c38f00510a0e1418051151a01441338e111a710a0e0288a8d04f6099c0288d371a760a0c9ff8701074203060608028850734dc69d93ff0e020a0c062849b0a8615641d0874324da122444480291002192c1c54283a7fe12741d0427b80a234e2133c0511a5d056e22c8e2b09a6056a131c54b0ec1010630d81128023004402040178022005a08dc0110235068e00881a2833f00440cf40578022015a12fc0112c25097600893a284ab0044556424d80221b2a125c0111e6d09260088d42848f0044641424180222f1a11fc0111df508f60088f20847300444ec42378022338211ac011130508ce0088ca28463004446c422f80223512116c0110db108ae00885568453004450142278022170a10fc0111ce901ee008807a843b00443f6421b8022259a10ac0112075084e00887588423))) (q (ReplayFast.packedGroup 6 0x2acc13a81cd280a0ce43a78ff100ae235a058c0b106fa062408f407b80f64bd44898201053e09cc085829c80f7034c1be92a9031205bc10e92b900f6073c07186c90622081c14f82610365091615986bc84870004593423980023b82116c0bd06cd086e7128a3a84330dcc59742058d9a0b9a0f5c2eb05563d1a08dc54b0a1a07ac00f86d7023507de944847b25b6246200cc5fb232a00620e8c45d1ebd070e0f781f30165016e02d8d1d08ee33f20cbc509120a543ca76802a83270ee43d241739c161db2044c08902e6075c287913b152105ce0c981730111064e0c98089152200a454792250385064e0cb81931525065e0fb87650112151c5398fcb14c6222c4058197040a2db40e842058a8e1b343768a8f0a2a488c0e841f78eca0224531819703a2075c941419983121c5cb3793f706b1064e0c98088832f06340b94193952256dc3798a6282e707445488173107e45344588a8f02a6298c0cc8ef11f464b9c71681931ea905ce54981d103ce065c547817314c5065e53188a705422a420b9c197116205cc444834d2369070e458808903a256dc36690c7254e29ca0ccc197033222c20cbc6f3032d066604481d103322a4c380817328bd06662a581d1114e50f43a495b723a21b3436f88b10a86054c93192df06aa0d4c02f8115147629cc8a38223040209e20cbc089032b1d6c88593df008a0aac8f14173a15644f43a18559004655540b8893d150a02b4366839b00d105563e68114803315fc00c4147863a083a006c6c302e6003437d413f80e6074209ccd231526116468b41318e1e086a093c1310c4204e43ba411186c228ea07ac001175102a681f908c813f091412d8e2e80db123435e402980a214340aa802900da051c17e80f52352027c98f86770cf204fc0cc89df18fd027e036802902aa051c28682fd013e152c0fb409f828e14340aa802900da0bf407a91a911b602a4898931f0e1604440e2890d013e070c29185490a8e049c27785cd0dfa0f3485a82010efe00aa088c50d048615d207ac70b0e9e1d440cd8738813f1434036809f263e05540a3870b226246a40e181c10152236c9d881950fae559cad8804113ce0c744ee802a813f1c2c56a873880db00a498f8155028e1c2c28680510222277c04f85270a92151c8d480f50db61bac0af831520720c6c54887391e6622b4016803f1c42031c1008dcf24fa3c2c0cb8569175e0e1c596806d1c0d03d604f85470a9200a408889df00a2051c54480f5160231c45318c73189a31da07aca9105ba31ea04fc111013e0c54088809f01660a9c04e91a90ea20a2204fc50d0e161ce498f85bd045a42f4286856d022200a40aa8147040a03d42f6823902620864016803f013e0a2c249841726310a2e9e280c684333ccc21e877281eb03d498f850d0222277c0a3870b0df216245bc40f5a63e05542de86db0a1a044485e822d01ea044c10285c5043103d610281c101e908b608889df263e05540a38eef045a16bc25195b104c2080479d422d8e16086e2868738822304440ccc50d0e16244498f8155028e4f141e286d704350446088850d024e42f4385891102aa1ce40cc822d0262070c48e422d8a1a1c2c39c81472352451c4f14127828e149c47391a88223143498f81551dde17344f44029845a14340a391ab05160f14093931f0a8e4b6c3769603060a120c3b88111005a46a4014861b0ecd08b6286814723560a2c1e28127263e1c2c0ed93ff217a149c8d488db01521bf418a8739040208b218ac26105090c1628690bd024a15b2145c50d263e055438587490a961bfc8db86d70b9a046a093c50d2356051c09383c5229a04bc9fc41278e16049c286856d0a4e46a40a38a5d0e720a7c8754127828e1c2c2868127025e120c85e85272352236c05487390b9a010460c802a84c3186c30780b2845b051c8d490eb10da3cec2bf82848433070c142891d0b6608e20cbcd39072e3ea40cb8d1508e23f7c1b19006832f29cc10c8a3a82ab032c43f822c828f083c0cb850d00c6051c0aa822d80a2270a0a3c2a5028d065e00e870b0a8e241c0cb8df1019608b20e8c051144d065614a84a121be0a5c0ca852b0a4610ac18284a121be371a0cac2970942129c0ca8261032a128486f828b062e0742145c4a10a460a2c29681950ebe40e2145c5230a5a0e32130c043062a05aa0cacdf50a56148c25090df052a10ac296819504c210b46f1828b1daa1d841958390851710b41c94195832a0a541458de3071e0d3c1c8438f80861284253831b02d50d3e296828b1bc614ac29184a121be10ac3b0832b872a10240ddc0511a29065629585230942437c14a842b032a0e7c2de8fc11bc60e540288391081213942738349071e06ec65d8dc90656372a0cac2950516378c1c882950a56148c25090df08560e7c366828b1bc613942738349069e0e846e68dbf032a37aa1d0c05108120e841008c72874312846d0815319764a745d1434f8a4601441a7852b0942437c215839508122c821cfc5230942437c296852b08561d84028828b1bc6128486f8d1513220e521cbca9105ba34e21cac3631bd10e4e6f189f707230d8c6e1438f86c6379a1c6c76106ed0e2e0d7820e87130c9c10743798b2619f21b7c47b2802435c6cf4161a57209740b0420f80a2083c1b78c7501ae000463c801d18e631fc9128c711602) (q (ReplayFast.packedGroup 6 0x404088811b031a023c51d8eb517560bf416e8e48825f0144080811b031a023c51d8eb509022eac17e900c822301445d08a3b08ee044400e8baa8237014456b9225175d040602881010a96046cb018ad68237014408d8ba302020244708922b27fe2eb45d58ba5174204cc380850508ae132a08dc051020200742448bab27f22eb49ff81db174a2e842ff813303a102460288141028a02445d88bab00522eb409985ff023606b40a485070a8e4b6c41f81cf025e0a3a0a4c05102822ec40a28bab00522eb409985ff0122046c3a491d11701046e0288ba1174611a45d3839d175e56dca4686cd20c606142418ba4812301445d0814117462ec410d8a3b01222e9c5d795b713be1b343118322812301440a0821b176200a40a285ff175a04cc2a38507029204043a491d10122361408d8e948293014428385471476050410d8bb1005205142ff8bad02660dec0478e031b0a1d245d7414580a22ec447a814503aa04020a2c051170105060288bb100a20bfc5d7410fa7f2018c24940cf9812033a080c051175d03a60288230807b014401e40e181aa0592069c05100de036c2a08b20819f01445c740bb80a2000468740b780a2401204fc0512a75026e0f781f3000d0086028874903ea003c01081ef019626ec9a386e723a20aa203dc3570bbe00f60008d00804b000468d401580b60222003c55105561d7c3a5875b019e0bfc00380150056030c05d83fd004a0d7c01280b31efa3be480085a710561f0442c85770c560d743028fef200607d403d8fff0d2202dc106823c806b014450b40259e0e3e4c7fb809f20b9001e15582ff004a0074015875b03ee0054070891900a2001c1fe80b30d0200ac01a809b020203a4069803d05823bd2080cf9b0d123e6401e834481d3027c1638edf021e0b047eb409b9f3a41ec04f8f16806b04048014025802a0aac01580c100a20ff401281e71e6a3bc478f809f1ed1009602882ff055602cc04d837f0056005401280350aa21d7c3a680c3018203a401e9427032d03a600a805105fe0aac04d837f049a00ac01280cf0aa21d7c074807d04be052405340e9849a1d2c13c81ab262a230c0d081c5261d026e155802b01660054012803500a2030417e4035849a2212012c55105561d7c3a6875b05fe00ac06180bb0166009478e86850d0215f42c686ab033e026c25a8918804b0aac01580e9083a005406180c107fa050401a82c705820092018c33f028d0096015815700620d1c0128eba806300c40a241579fae009476f41458b4e24ec42a87bf03fd00d620e82ab07fa41ac7ce907b1e2e00d419a4141a0060aac015841d002a0ff4080cf7d1df23fe4800882b0b4a18144c640e98aa20aac3af874b0e9a0bfc00a802b018202cc02883fd0136167405b833b00fe0abc3598fbb068e03a477c90030fbe4002074c0e920f63c5c304862681d318341608ef50c4e3f5a05bcffb1f2e41d404f8f10814332e46628cbd02da332204fc98710550056028809f055600ac00a80a70186441c66f816a813f0054155802b013e028412f80bb01860764912825102ce0c7c05b8d6d046635e418640a18556027c4ef80150056030c060805103ea164c0fe82510de6075c11f81410315027e19983190de60aac015809f00c6052c056805100020d5c692854309ee429c5db409f802a0aac059802b06660bfc02880850aa20aac028875f0e9a14b406780c304a205f418c80bb0182097c0ef82fd00fa089413c891d034e06c4a014015855600ac04f801503ee1d6a00ac0a102860084253809f0506014415589df028a005401580bb018203a408081418556277c028801d0056030405982fd018602ec0c082f482030074003868118ea022450b81e28143014404f82ab13be00ac060837f19a1027e17f8143028a05042538021002a0aac059802b0176030402882830202027c15780a102ee03a4668839906fe079c0d38c0d0716055c0ac83410e261bec2d78027170105de02882ab0056030405d8143020202cc01084a70506221404fc141028a008417e875b02ee4ae41bf819b04ca09c404f871903be029a0cdc75b05fa08dc0cbc75b04f208ec0534101855600ac0608051020205de0f38157014d04060a2893f02860084253828302820054155802b018602ec06080b300a215441cc92b9265204041bf83f3110a0bf40cd809f0446509c0bb813d036a065c6f942518b06059a11fc01d06dd062e152962d2b5d0606379823f03020a940c5423f8dce0bf4003823b06921c640ef89bb06860db44e48995124e022211dc1f10446077a11bd08f2b2a171c1a4421d80a20222106c6ab2911028e05181c70419081e5da8e0913ae43520e7c56d024a15c2013c027050e073c11d8e32839f094c44a41cd853e09f20d9c00104cd05be3498f4280831af435c82ef0081046e6318b8106a231f2069cf151e2e1a2478940b78b1216040a690f8816304c4461811a813f08fc01b827880f716bc0d0406180c2399482583d920a101860308e5707b64132030c3d700c1015e36e86ef0225009e1438251013d004e236834a8017080414f8261002657240054013853e0a74005810d00f5002e1008c3d053e098418a800b004e004c64d86e713da0ca417d40278bea19c4ad3823680272b445c4400b84020a7c18a8261187a030405b829d004e004c005801b0162) (ReplayFast.packedGroup 6 0x1440008d3480bb0144369405b80a22cb4695840b1a41016629285310ebd014e01e847700a50106028805b151e017402c807306ae123424480051a6e010424a8d3e80f300bc048407380a201cc02d8a8f00f2152c0ed857280f301441ab407380a234f202ec05100b62a3c9ff835680b701441ab805100b6017469b807300b200f47ec81d7165501ce028807300b6075c595807900a711ec075803d00a6564a03cc05100ba34dc0028d3f00b6075c59580eb2c4e010405a803d1fce203c3cb407380a2017469b847700790176028805b03ae2cac028801d008202d401e81511a524b6c240805901ae355c15d405b80ba016c02c405d80a203ac02e8041003a152423d8d3729ce00f40298b2b08ee389a02ec0b500a200f41fe883f1cfe34a45ba8c2e80b70144075805b008200742a48d372c4e479401e86632cbe2caa02dc051107e34a42a1803d000a03bc90c8d3e80b3014468f404180a2344a00cc20118fd001602880190052002c69e803d000a34e42ef8041165a143c0be81d7099a331c02d84d1012217fc02c8c5c80b70144005801900822cb42668cc703ae05f428780291a7a001469c8c7f138600f4044847700b603141818d211456306c1cb81351a2a02d44c892d70d9a04ec048820905ce41f474e405b80a200640eb800b04b231fa020c051003200a40058d3d000a34e401e80411a2a11a402d8cc7006602240a8806f1a56151c470879b072e3a6202dc051007a00140058d390082345400c80291a7a5314438887b2462447c749808927fe3564690404180a20064014800b1a7a001469c803d008213840c48cc7298a21ec88f8e9323560222020c019086a01440c680190052002c69e803d000a34e42ef808900de11dc99f8cc706fa1c5c2b58e65011e0e5c134400580a20064888801d001600f468a8d2100820eec2298d2b1322016c596815302a204ac002808900e6040202dc0510016006400e8d15007a01044c881d7026a3d72020c051222234840148d3d0a8e0f840cc92230112331c3c68b2c80672c1400c402780f20c8200dc0510035008613e81a50711006e07b835304850066074800b80a2009c3a4800b23a2029a005c041004e0064005801b05fe02ea00dc051020e0ff4a4684990036419200cc0410e3a00640138749007a06cc2ef82eb00a25234833801b800235ba00cc7491186533a005c0510e9201040138357004206cc8d4865505fe016c33b8679044e006414b801b0016029a00dc0510e9249f4048965504720b6c7da401980a21d2401383572352010432a82ff00b619dc0108679044e06cc071870b027a03cc49c80bb002649f400c8683105e27bc00d875d0616002c0488f2501bd006607180ab003202b405e81d903922ae409293911db60ab47fd401980a2009c02081b30e9249f401e829d053e0244b2a8239003200ca02dc051004a06cc01e948d0176123c33480ff1a49009e0288041007a00a495395b7244a1b340708093004e3314595817502e2054c411878f237602249ff84351cf5009e02880e12b6e277c2da80410052152c6159225254e1d2401e805b03b64ffc21a951d2276199415e84db09ba138422188db0cfe45c437d85d10c3214dc0db81c7004e020419294ff1e9d009e8b8810500ba082c11780270121016e0288029244a03840498041007a022404d812f05fe014402d89df0c46152c9128749007a124c97e857309b6137c8ea92ab0382195429b80d30c32012c732409b80a2233c04d8151133504be91292a700a200a404995b713be16d42a587490452057c25286df0d8a18540b48f9f1fe63bdc1b18f0081c356dc4ef85b500821d248e8883f25b63adc06581db025d01063a482cb00a201041ab802101c1049e3a491d1019607e2020c0010081036615986b88083014401e8501254e1fa43a489ab1982343c0fc87051a4a35bc2a28c790c72035416280d90a4a1b3436f89d30cda42ac95588730e2a21a40938ba9055e010435a84510bae4574395805f1eb649640e982f0804b0144012413388ee51e208dc051012208e40c140b980e20242055c0e301720fe4055411180a20dfa00fc6e703fa007a07ac201059a0e0c0d781a9022a0a9a01ec0511a0e014401e8111150603d458f81e1219d03d60288d0700a231c4028803d01ea58bc67f40f580a200f44ca80f50542341207ac0510a860444541803d24564ffc21a8d0301ea33ec0c38d09160a046cadb411180a2341c028803d022226541508c70822301446828d0700a2050467f84f70266342438085430ab200f49128b1f02a61d0c9368889227a42ac01181bd022249a20a0c0511a0e00f40ca86f300a231c2099c05101d600f44ca80291a0a04cc683854b254e56dca1e922519721b342da8b1f06a605d49318cff25b6005c11482ab0cf2124a099c051007a341c2a582c4825f08a4155815f0925046e36690c71971044667d80ad073607aa080c2f3012103d60288cfc819f01440f3409180a203d40288baf00a2040451d811b031a02445d08eb5011e140c0888ba5077604bc5d5818f175a0a446e08ba702a6386c14980cf02d104be0288111174a046c5d08503020206340478a3b1d6a23d400e8ba3043615146fc915b174e0e6c2838c33219a2eb437983a92a7237fa088c05102022e8451d811b025e044400e94d1174605445d3411180a2)))) (q (q (ReplayFast.packedGroup 6 0x972026c50302f249a201cc0b3054e02740608f61024200e40108f6302de3da201cc1c301660a9c04e80bd01823d8401c82a702421ae201cc1d9126500c6086806f01bd0086002807e803300649ff821c803300c400c8021090200743b180eb2c9e023c15782a6806300c433980392222120402684dd1e3101d63808058809b00c400c8481003a01341e4808b0d524bf415982af043a02447db818700e9022e0188021003219bc142404d8062120401c911106c900c601e80390062022ca6884811dd601340948093043a0074038408b80421d7c30e836880e306ec0a8838080c302bc0a8813a806312042a5804d29a2008400e86b30d72455c0184059a29223241ce815301bd0136010848101b100e624092db00320084015801d16ea00e201fc21d017200f201cc019004202cc0158481007201642a592fd121e137409184470d5201c201cc019004202cc240801d056600c615780f08033007400c803d090200fc10e803900620abc04895c70a9606ea018c03f043a00e40188481004203b474f802c807f120401c803100420acc753802c807300642928481007e11241e48038807f013401cc0390042120401f808d0f16022a01fc26f04d61af2018d3ff0032007401f85250902031c14a80990896112433784dd09d6120400c852512f6152c29181ef00421af42d9811306ee07741008ad88033007401880a100c200640f7802109021d6c16585bd043d006600c8021090202ac359412983ae539a055c0a1090200840cf802d055e15cc3b181290155067e97a803080e312047758041055e02442b9876300e204a40f6803c8143006424080210489014602880a0802b014400a40a980a202a203dc05100f5004e028801283370144316419980a2090a0cbc051080504e60288138831f014410c418b80a20e5a07bc05101ed061e028837081b7014406d40f180a203c20c2c051065d029e02880a6820f0144083418380a233020c0c0511fe505de028899082db01447cf416b80a2266a0b2c0511eb5057e0288ed882b301446b7415780a256ba0a7c051282d05260288ba8828f01444d6414580a226a20a1c05105f9050602888ce827f0144664413d80a2331a09dc0511a2d04be0288d0a82570144639412580a232ea08ec0511a21045e0288d0e821b0144542410b80a23462082c05118e904060288d1c81ff014469140fd80a22c8a07dc051197903ce0288d1a81df014469640e580a232fa070c0511a49037e0288b2081a7014459340bf80a22c42057c051165d02960288b0080ef0144640405580a234d2018c01d00aa1204775802105660abc10e81ad007a15b426e850f0892016401840558032120401086bc80331204775801d00aa01dc1fc8019043a0294137826d017e03b2052c5b30bfa3c6c2e4844c8033014402a85b309023bac0f7824f0bfa08d400c40778902379422440558902008402a86a90ae602940868076814b015400e86a90042039497a80bf0059015602a84811dd603ec30f85b312f608042fe4055814a01542d984811dd60084016826d0ae615b42fe850f12f604a402c80ab80a2087401e8481003a0244ae38d14814b015400e8061807e4e8202ac48100421ae408b8572804301440558021014a17d402a80610a96120496d82e2814b015403080210d421204292844709d225ec05285670b5a17f439a82b9049102ae030854b18fd015624080610a4a25ec01085ad015617f4057876300a902be01086ad003a1204350835b014a0b84292844709d2159c057902d053902be01086a1090243241ad40ab89021d8c01086ad003a1204350835b014a0b8496d81692192080414e4061a7fe12042b6850f1dd64b6c10e803d003a0354018c051012634540a88b2c804301448888481003a008401e92db075e00c416b86a506b6029408b81c5043a0184055856d1dd6143c049821902a2035468a40ab80a24b6c2a587631a2a34ac6268b2c814b15d42b984dd080900c601084810d7600c429280a500963a2413e8fb6814b0144018854b0a4e008405580a509021aec339860f003a4b6c88885b90ca6044c1bf8c7f27fe4be410580af043a09740764031806212042b980a500424ffc0e2821d053603b2018c48100424b6c35d856d09ba143c05286732222012c78c80512222007414e837f27fe2fb401840ab83e207bc02540a589021aec339801d00424b6c1d7803d00c20294055856d1dd6143c0288481007a007496d911127fe024c10c834d02a2266c1088d148157014405284810d7619cc2a589c30429029605280510a96120496d803d003a1d8c9ff80ab0439029624092db007a1aec2b9856d09ba138428780a526da1122052c05127fe087425285970b0219cc00e80a5037e14dc0a680ab9a2a2cb40a88d2a809707ec13b80908043012c151829b0041012e24093ff05720a8c05580d30096023c15786bb0d060a72069c4810a1e583c2b681a50a4a0e240a3897b048d02ae24080d527fe00e4055850f0ada034c026808b0402083a069c0510a4a00e422483c90032022a055c0510032023a04dc0511a8100862408021021604742ba80fd0ae50086240801d01aa0ae414c86bb0ce6026cb078a01029e250c78280210226051c09883092709026e00e964e8113050ca854071807a01c409f406380c6083a042c1e91d050206028808480e7) (q (ReplayFast.packedGroup 6 0x230c74d875b002e16ec0ac904e8013013404082af00120abc1078201004d00267a281a30a6600240418203293e012a026c0d50882472c7a240498566084a00fc00b0eca01fc001801f0f16087200fc00b0eca01fc00e8019025e02d4075800303ae055c710883f021604d47a8400380160084002800300320074005801f00920874057813b027203fc05a80d707d2013440c87a1199a00f2026cf0f00790126010922b00b5000e00f800b036601cc000819901ee05d40018063024e0354020875b01c205945a0401f8002002c2ac876500fe013402c80f70332020401281750e0e0dd400f821d01c6016c03180d500820594282804911161db43b486550a3a0afc5b885d703250126005876500fe035424280e305661f544298091045a012200fc05901d6033c0cc80f706ea1c1c0ba8001028e0514005876500fe016c03180d50082059400f85050f4e1e3c14091db22d621f4048898b066e1db439490db055e1b0415a88fb1e7d0166026800b0eca01fc00e801901f604bc1ba805b2456087408880db016a396cb278e9a809b002c3b2807f0cd6013405f81990e0e0dd43b6888d102a00d402d404d80161d9403f8001009a060c02d801d024a48ac165821d0e7a0dcc0ad404d8cd6002c3b2807f0e0e0dd43b6888b1016016c06a8063008247cc28a4035a456022c10e401f9d2600f200dc6cd00b1002e005801b006a016c00f829100820874026806519be0874057837500e3249c01e4065ab6e489437980a4809b010499f803c803f006c02d8035043a002c01e8005003e01341ba8927008245340eb814105420292026c03d000a007c91280ae803f11dc16e8175267e3f64020801f0f4e45ac8d280ef0a86013200fc18d2376007c0cb404d80de03bc07f8153189a3ec4026813b0f5a0e6c2a4847b07e61e7495b8424809304444d240358036076c01a8041229a016a01ac005007a006c21a93ff00161c142ef8501009221c4a65801b27fe10d401e8005006a002c024885d00a6188c2ef85010e0a21c439688750122436c3fb871d03fa01941dd845d24ae338c1ee805f05ae0e6c2df822d013901969ff810501fa143c09640538bbe1a541968469025d012601a923122d6469409d891501fd006e002801a807306640e9808c8037002c01c80410e0a000403991a50cc2222c446880b10c2006c01e807100f61404abb87250c4647cc001401b801601cc8d2888b101600e4020817b01220dd43828001010200f403d85012382249c392801b043a1b340be80970662074c03281af0022017201cc00100161a1c0028073234a1984445888d0faa218401c814910a601240cc80cd02fa01740e98107005e00f201cc00b000a01cc8d2888b0faa468444490ab06ea198403e805300e202ec01e80730002029c01c81850fe22b144e94039807a1c1c18786ed01a60c7c19381750602052c19e91bb042e087414f827504e6175c01c862302e501f6029800b000a01cc8d2888b23420dd444687cb10c200f404f821d0d0e041c33082dd0d36188c8d785d701020284055802b04fe0b4416780cd042e09e402f80b302fa020c03e8111023d02ce10e800101a6033c0ba91bb1f62017407c814b01c2138412b40ab80020a340038002814302cc13f8e17059d027e198805b05560a7c06082a680a70804053405185fe016a005c05b001603dc09f8661013e087416e8051244a087401e80bf014201040298dfb024a219405a879f1fcd02869fc829108f603940a8812480a30b7409f803d01f601448a681d7212602fa04fc05b001604fc07b803d1c224ffc020805101f614042ef814f09920b6c1dd845d10161fec0488fa70e4a47041ee805f0d9a0e6c2df8329013b4f7c17d816c813704ac03b84950209026601a807e807700ec39d921d0eb50236b14819880f3018c0204071807a027c234811680b703a402d838527fe01c4002809b011a203c13d4071811a09ec10e82dd000a026c330803d08ee016c1c2879710ba1a6c31180710212017c03785bf070101c605680b515f606ea02dc03d011a09ec03880050136117402d87f300f2087406b86112bd220543cb888d234a04f4068806f133e0e0203cc08d04f6001404d809d092a06ea02dc08d04f6001422e809b0cbe10bc2548099043a0ddc04e81bb1e06016c91882ed10ba01e204ec19d00e10266046827b000a026c3088815111a1f4a046c071000a026c00c8385003a06ecb39821d08b202d406b92051022206440187a1260a00f40bb8547244633341c04071800a026c02087010002000c046807f00320e140388099070200740dd83e10fe6054cadf803c8133123400e81bb07d200640f094e70a522874b1480b706da033421d83bb007901c610e800100060014046807f003a06ec00c838508b202d40af809b00e20e6c04e94c680e3001404d80010006023403f8019070a00740dd821d00e2116492d814b24a602643d94071843a1fcc038803c813b202404cd231240901c60008003000a023403f801d037600641c280b51bf201c46cd87c2811f02440a58204811b001404d8687011a062c10e8001000601040478385013206ec05a803d08e219841e98dfb06da2194435879f1fce0e0204cc21d0c16014c1c0408f860600f2046c0050d0e0004001809b0cc2076c9ff95168117184401e403782fa58d40da9179006e) (ReplayFast.packedGroup 6 0x14bc01e8005001a143c0eb914325063054515814b02ba017c007870f289e00dc0278254801f01fc02080c522be398409d400d80020064002807f007a06dc0dc853527fe08740038003002e0084044816700860114012800f00560a9c1448143004e01040498f830bbe003400f400f8036005c01081b702ce003c003800302aa016a00dc0170042000404481b702ce01140128da100860064002807f007a06e429a852f27fe087400181890b0e3544144850d00560104049806128d6177c380801b2311009629985292c7500860008005037214d429493ff0032001c00181890a0e3d2c0b1802108f628ac0e081bf134a0de4b0e40218a0e01fc01e821d20fa037402084bb0bbe3f8c00fcea5016a06ea00bc0010032001403f805b000a00f400093ff043a14d400380031812547c0208093001a0aac009ce6100c100362a1803d0bbe098c36686f125ae27e403a813a800f00040018007001a00649ff821d169e01fc16e83770026010400b801f2216496c366839b00ee00f433084770fde217c6fd401f80060624000800d002e3d2c28384a1000e00649ff821d169e01fc16e8377002601042a580cb007a12ec98485df003e4f7c02b83f70e9a0af429b92892b664b0402382e500ee19844938e6700de063a00fd1f50329005e0008007001a00649ff821d00062d3c03f82dd06ee004c020854b012605a40c0803d08ee177c00b847b07e60aac21183b11e19005e01e809303021f0c095401380060a44012819702d2050c77f400d80120412003c009020a00040eb8003099a032c00c93ff00fe08741bb914d008200f40f2836d124e01da000c00501d20204004800101e6000c0c480730ab2003410e801700c6010438080a70e8649b4444888b21561fec00380132386038401e8885022e1fc44e98863011d004e06a80cf0026072405d85290a6a49441d3956523ee2462003c07301d2005c03180410e020004001800901e60034053926d111242ac3f2913d11161d0c0cd821d0ab2020400380d3019e007c08b92530046052c07086f305ce00f44e88090803f039c06a821d08fa0fcc2a883a718d200f491480c304be01bc0b084a7060e028c70e4007800202044c091c304ba038401e820b05f205fc18086cd06d6274c13f80070175005e053800d043a06cc16e80730cc203a4000819b0fa62234430803d020e249c34d88fd0081004e00080d3019e008c0e480e10de64942006c07301d20204004800101e6000c1748117014e1f3400b803d003e06cc33087d3002622244468861001a00bc02080910dce0a7c07a401f81c60acc1278b9506260fdc0894017800603a4000800901e6038c05387cd0102005c03f82b3049e19bc1898112802f0004001800901e6066c039865514f62234430888901d20ba408b8687014e0034020803d002600bc048829f040209841c1867c801b038c05390ab00020ba408b800d0c4600f40099576801b00048e5875b1aaa00e4366817101c100260048005001a01cc3358001043a035c0cd8a7b111a205458b803c80234a9c02d400d800200340108663001210bc02d80050d02015424a811705560bac060875b1e8e47d409b400d800600cc00680170a7e00f40048903106e45ac918845b07760acc217866b2b5610cc88a851f017602142458010802f002400f8017022d007e0048055189600f200bc33105a5004615b82c3059240747ef8f711f5d0036039800980b6000c953800d0122007c0208009085e004403f809908ae0b6c2f0869d10ba48c448a803c8023003404880092456087406b80b50021003600f800907fa10bc0018029254e01fc06a82cb055e064417b875b03861d2c0a680170402080c2f5800d0df60ea4a3f86b5005a2ad4341402980064a9c00484570cc61a1c00f804107fa10bc01e83bb122a177c28088130ff6276c1ee80c50736141c86686f30135007e0048003003e198c22b803d122a48c442e802f0122009e02d802581623024065401f803e00a4b39807e803f00a40048003043a035c05a802500fe1f84048801185b2087422c803f007a040c92a8cf280130044004843504390026004801f00fe0096001803d0606021c02085d70261007e02880118006016c953813b001210bc08e805b0a9605ac001801100821c04095837313e2222c446880b0f3a1f2c430801f01be143c0eb89811f4a04a4228822b0562024200fc0030312152c331842f0a0a01ac0488201048208740ed9171053e00f42ef80530e4a188c36682de8023000c7088291229a043c058821d03ae065c0b481430129002600e816b00120874008805a802f123415986b91d7a185c002868480230acc24680d50596092c0364009803a000c07580050276016c01a9225007a206401887ff08be1e8416a80410fc20242001c0030012002e28781d72276016a004c00101ee002c004800500aa0dd400f888b10160044048801710ea00f2008c005000605f4064800b004a08740e9805d041e0464a7c8010804b002407b800500aa0dd400f888d102a022a00fc66b2cf1002e00580208013002401e401780f2016a004c00b0012005c002807f003203fa00bc009000a01ca004c01f004a1d94088805b0006002c3b2807f0102012410e80f700c6010408d888500161d9403f80d500060204024821d01ee0dd400080bb015202d482b80090bd6))) (q (ReplayFast.packedGroup 3 0x42ac430801701fa143c743821d002a249c8d78fb30081005e49e839b2aaa016c056806880271b34004800d001e042c000801d020200f400284f501fe019c2a1800d000200240b884b101fa052c3ec400f80120034000801d0202001c001805b093a087460492a7008203fc1b98070801b001c0008003001a016c37987cd03123d2c6aa81fd02290036000800d0006001c604805a801b0014000800d0082006403f847b27fe087400c803d040e04ca006c0030002001c006800f012601049ff821d0032001403f80130079003e0c4850f03ae26048a192830392057412e944f244a072a006c00127fe087400c80070006) (q (ReplayFast.packedGroup 2 0x3f4002812f000e0004001855906e61d0c3308a7b1112222c89e880b00b63024020870100d6024410080230216547c379814b02c64f7c17a803b001e076c929821c801f06249698279039a0cfc1108d868017002c0004005801a00040048003003a0404007810b002600f400280ff06e61f4c444888d227a) (ReplayFast.packedGroup 1 0x120034002812f000e000400580fd0006040402d922b01aa087401e8d5502a2042a001c009001a000c007801101fd003e004800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6241 := (m.poolC false [15, 20] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 57] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h23 h29 h30 h64 h78 h79 h87 h92 h93 h100 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u30 (R u29 (R u14 Z1522 14) 29) 30)
  have u26 := (R u30 (R u29 (R u14 Z1525 14) 29) 30)
  have u22 := (R u30 (R u29 (R u14 Z1527 14) 29) 30)
  have u62 := (R u30 (R u29 (R u14 Z1529 14) 29) 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R (R Z7629 u64 64) u128 128),(R u1 Z6 1)⟩,⟨Z920,Z4690,Z920,Z920⟩,⟨Z1950,(R Z5448 u22 22),Z1950,Z1950⟩,⟨(R Z2680 u100 100),Z6725,(R Z2680 u100 100),(R Z2680 u100 100)⟩⟩,⟨⟨Z179,Z3868,Z179,Z179⟩,⟨(R u29 (R u23 Z1057 23) 29),Z4848,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z2083,(R (R Z5616 u26 26) u32 32),Z2083,Z2083⟩,⟨(R Z2837 u87 87),Z6940,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z375 u16 16),Z4300,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R (R Z4981 u26 26) u32 32),Z1254,Z1254⟩,⟨(R u43 Z2250 43),(R (R Z5756 u32 32) u100 100),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u43 Z3005 43),(R Z7238 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u107 Z548 107),Z4492,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1659,(R (R Z5342 u26 26) u32 32),Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z5834,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3319,Z7428,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7678,(R u65 Z31 65)⟩,⟨Z970,Z4735,Z970,Z970⟩,⟨Z1988,(R (R Z5474 u22 22) u100 100),Z1988,Z1988⟩,⟨Z2731,(R Z6768 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z231 65),(R Z4000 u26 26),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1144,(R (R Z4874 u62 62) u100 100),Z1144,Z1144⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5641 u26 26) u62 62),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2867,Z7022,Z2867,Z2867⟩⟩,⟨⟨Z392,(R Z4338 u22 22),Z392,Z392⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5013 u32 32),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z5772 u32 32) u62 62),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3056,(R Z7307 u16 16),Z3056,Z3056⟩⟩,⟨⟨(R Z591 u16 16),(R Z4565 u32 32),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1744,(R (R Z5373 u32 32) u100 100),Z1744,Z1744⟩,⟨(R u49 Z2524 49),(R Z5862 u62 62),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,Z7490,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R (R Z7747 u64 64) u92 92) u128 128),(R u65 Z68 65)⟩,⟨Z996,Z4794,Z996,Z996⟩,⟨Z2032,(R (R Z5492 u22 22) u62 62),Z2032,Z2032⟩,⟨Z2775,(R (R Z6805 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z289,Z4060,Z289,Z289⟩,⟨(R u23 Z1161 23),(R Z4896 u62 62),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2205,(R Z5667 u32 32),Z2205,Z2205⟩,⟨(R u49 Z2902 49),Z7101,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4366 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1404,Z5032,Z1404,Z1404⟩,⟨(R u45 Z2334 45),(R (R Z5788 u32 32) u62 62),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u45 Z3119 45),(R Z7340 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4581 u32 32) u62 62),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u43 Z1802 43),Z5396,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2576 49),(R (R Z6025 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3496,(R (R Z7521 u64 64) u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3829,(R (R Z7817 u64 64) u128 128),Z146⟩,⟨Z1016,(R Z4826 u26 26),Z1016,Z1016⟩,⟨Z2057,(R (R Z5508 u22 22) u62 62),Z2057,Z2057⟩,⟨(R u23 Z2796 23),Z6869,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,⟨(R (R Z1227 u22 22) u32 32),Z4949,(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,⟨(R u107 Z2230 107),Z5695,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2982,(R (R Z7171 u64 64) u128 128),Z2982,Z2982⟩⟩,⟨⟨Z501,(R Z4450 u26 26),Z501,Z501⟩,⟨(R u30 (R u29 Z1470 29) 30),Z5053,(R u30 (R u29 Z1470 29) 30),(R u30 (R u29 Z1470 29) 30)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5810 u100 100),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3209 u94 94),(R Z7385 u16 16),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z821,Z4628,Z821,Z821⟩,⟨Z1861,(R Z5417 u62 62),Z1861,Z1861⟩,⟨Z2646,(R (R Z6398 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3587,(R (R Z7577 u64 64) u128 128),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,Z7640,(R u65 Z19 65)⟩,⟨Z924,Z4698,Z924,Z924⟩,⟨Z1962,(R (R Z5452 u22 22) u62 62),Z1962,Z1962⟩,⟨(R u49 Z2688 49),Z6734,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4862 u32 32),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z2090,(R (R Z5622 u26 26) u100 100),Z2090,Z2090⟩,⟨Z2841,Z6960,Z2841,Z2841⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4318 u22 22) u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1284,(R Z4987 u26 26),Z1284,Z1284⟩,⟨(R u107 Z2271 107),(R (R Z5760 u32 32) u100 100),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3028 107),Z7272,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4499,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨(R (R Z1675 u94 94) u128 128),(R Z5349 u26 26),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z5843,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R (R Z7443 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7691 u92 92),(R u1 Z37 1)⟩,⟨(R Z983 u87 87),Z4743,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1993,(R (R Z5478 u22 22) u100 100),Z1993,Z1993⟩,⟨(R (R Z2758 u22 22) u62 62),(R Z6776 u16 16),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4012 u32 32),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1149 23),Z4879,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2155,(R (R Z5645 u26 26) u62 62),Z2155,Z2155⟩,⟨Z2873,(R (R Z7035 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z396,(R Z4349 u22 22),Z396,Z396⟩,⟨Z1360,(R Z5017 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2317 109),(R Z5776 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),(R Z7317 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z609,(R Z4569 u32 32),Z609,Z609⟩,⟨Z1756,(R Z5377 u32 32),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z5866 u62 62),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3433,Z7501,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R (R (R Z7767 u64 64) u92 92) u128 128),(R u1 Z91 1)⟩,⟨Z1000,Z4798,Z1000,Z1000⟩,⟨(R Z2044 u111 111),(R Z5496 u22 22),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2779,Z6823,Z2779,Z2779⟩⟩,⟨⟨(R Z297 u78 78),(R Z4072 u26 26),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1165 23),Z4900,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2213 43),(R Z5671 u32 32),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2937 113),Z7125,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z455,(R Z4424 u26 26),Z455,Z455⟩,⟨(R Z1410 u92 92),Z5041,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2357 109),(R Z5792 u100 100),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3134 109),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R u79 Z772 79) u111 111),(R Z4586 u32 32),(R (R u79 Z772 79) u111 111),(R (R u79 Z772 79) u111 111)⟩,⟨(R u107 Z1828 107),Z5404,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2604 113),Z6178,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3536,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z154,Z3843,(R (R Z7829 u64 64) u128 128),Z154⟩,⟨Z1025,(R Z4833 u26 26),Z1025,Z1025⟩,⟨Z2061,(R Z5594 u26 26),Z2061,Z2061⟩,⟨Z2804,(R (R Z6877 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R Z349 u87 87),(R Z4254 u22 22),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1241,(R Z4954 u22 22),Z1241,Z1241⟩,⟨(R u107 Z2238 107),Z5699,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2986,(R Z7181 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R Z508 u78 78),(R Z4458 u26 26),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5314 u22 22) u26 26),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2476,(R Z5815 u100 100),Z2476,Z2476⟩,⟨(R Z3234 u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4644 u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z5435 u22 22) u26 26),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2659,Z6506,Z2659,Z2659⟩,⟨Z3620,Z7583,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R Z7649 u92 92),(R u65 Z23 65)⟩,⟨Z932,Z4708,Z932,Z932⟩,⟨Z1967,(R (R Z5466 u22 22) u32 32),Z1967,Z1967⟩,⟨(R u113 Z2712 113),(R Z6738 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z193 u100 100),Z3886,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1127,(R (R Z4866 u32 32) u62 62),Z1127,Z1127⟩,⟨(R Z2097 u100 100),(R (R Z5630 u26 26) u62 62),(R Z2097 u100 100),(R Z2097 u100 100)⟩,⟨Z2852,Z6984,Z2852,Z2852⟩⟩,⟨⟨Z384,(R Z4324 u22 22),Z384,Z384⟩,⟨(R Z1305 u93 93),(R Z4992 u32 32),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2278 107),(R Z5764 u32 32),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u107 Z3037 107),(R (R Z7282 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z568,Z4512,Z568,Z568⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5354 u100 100),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),Z5854,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3352,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z7708,(R u1 Z43 1)⟩,⟨(R Z988 u87 87),Z4748,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2000,(R Z5483 u22 22),Z2000,Z2000⟩,⟨Z2764,Z6781,Z2764,Z2764⟩⟩,⟨⟨(R u14 Z256 14),Z4026,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1153 23),Z4888,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2178,(R Z5649 u26 26),Z2178,Z2178⟩,⟨Z2885,(R Z7055 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z400,(R Z4356 u22 22),Z400,Z400⟩,⟨Z1369,(R Z5023 u100 100),Z1369,Z1369⟩,⟨(R u109 Z2325 109),(R Z5780 u32 32),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3099 u128 128),(R Z7324 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4573 u32 32),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1779 u100 100),(R Z5381 u32 32),(R Z1779 u100 100),(R Z1779 u100 100)⟩,⟨(R u113 Z2551 113),Z5870,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3439,Z7507,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3810,Z7803,(R u65 Z117 65)⟩,⟨Z1004,(R (R Z4804 u22 22) u100 100),Z1004,Z1004⟩,⟨Z2049,(R Z5500 u22 22),Z2049,Z2049⟩,⟨Z2783,(R Z6842 u92 92),Z2783,Z2783⟩⟩,⟨⟨Z304,(R Z4083 u32 32),Z304,Z304⟩,⟨(R u23 Z1172 23),(R Z4937 u22 22),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨(R u43 Z2218 43),Z5681,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2960,(R (R (R Z7136 u64 64) u92 92) u128 128),Z2960,Z2960⟩⟩,⟨⟨(R u14 Z470 14),(R (R Z4432 u26 26) u32 32),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1422,(R Z5045 u62 62),Z1422,Z1422⟩,⟨(R u109 Z2363 109),(R Z5802 u100 100),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 Z3145 109),(R (R Z7358 u16 16) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R u79 Z776 79) u111 111),(R Z4600 u100 100),(R (R u79 Z776 79) u111 111),(R (R u79 Z776 79) u111 111)⟩,⟨Z1841,Z5409,Z1841,Z1841⟩,⟨(R u113 Z2614 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3557,Z7552,Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z160,Z3858,Z7835,Z160⟩,⟨Z1034,(R Z4837 u26 26),Z1034,Z1034⟩,⟨Z2065,(R (R (R Z5608 u26 26) u32 32) u100 100),Z2065,Z2065⟩,⟨Z2818,Z6895,Z2818,Z2818⟩⟩,⟨⟨Z357,Z4268,Z357,Z357⟩,⟨Z1245,(R Z4959 u22 22),Z1245,Z1245⟩,⟨Z2242,(R Z5703 u62 62),Z2242,Z2242⟩,⟨Z2990,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u43 Z516 43),(R Z4466 u26 26),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u29 Z1585 29),(R Z5319 u22 22),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R Z2484 u111 111) u128 128),Z5819,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩,⟨Z3248,Z7400,Z3248,Z3248⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4664,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1913,(R (R Z5439 u22 22) u26 26),Z1913,Z1913⟩,⟨Z2667,(R (R Z6669 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3639,(R Z7589 u92 92),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7673,(R u65 Z27 65)⟩,⟨(R u23 Z941 23),Z4720,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1976,(R (R Z5470 u22 22) u32 32),Z1976,Z1976⟩,⟨(R u113 Z2719 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3989 u22 22),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R Z4870 u100 100),Z1137,Z1137⟩,⟨(R Z2101 u100 100),(R Z5637 u26 26),(R Z2101 u100 100),(R Z2101 u100 100)⟩,⟨Z2863,Z7011,Z2863,Z2863⟩⟩,⟨⟨Z388,(R (R Z4332 u22 22) u32 32),Z388,Z388⟩,⟨Z1343,Z4999,Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z5768 u32 32),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3045 107),(R Z7293 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4557 u32 32),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5359,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z5858 u62 62),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3393,(R (R Z7482 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R (R Z7726 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z992,Z4787,Z992,Z992⟩,⟨Z2021,(R Z5487 u22 22),Z2021,Z2021⟩,⟨Z2771,Z6794,Z2771,Z2771⟩⟩,⟨⟨Z276,Z4040,Z276,Z276⟩,⟨(R u23 Z1157 23),(R Z4892 u62 62),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2201,(R (R Z5663 u32 32) u100 100),Z2201,Z2201⟩,⟨(R Z2890 u128 128),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z404,(R (R Z4362 u22 22) u62 62),Z404,Z404⟩,⟨Z1384,(R (R Z5027 u62 62) u100 100),Z1384,Z1384⟩,⟨Z2329,(R (R Z5784 u32 32) u62 62),Z2329,Z2329⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7333 u16 16) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z4577 u32 32),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1784,(R (R Z5388 u62 62) u100 100),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z5982,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3458,Z7514,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,Z7809,(R u65 Z128 65)⟩,⟨Z1008,(R Z4809 u22 22),Z1008,Z1008⟩,⟨Z2053,(R (R Z5504 u22 22) u62 62),Z2053,Z2053⟩,⟨(R u23 Z2791 23),Z6858,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u23 Z319 23),Z4096,(R u23 Z319 23),(R u23 Z319 23)⟩,⟨(R u23 Z1207 23),(R Z4943 u100 100),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u43 Z2225 43),Z5689,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2975,Z7160,Z2975,Z2975⟩⟩,⟨⟨Z489,(R Z4440 u26 26),Z489,Z489⟩,⟨(R (R Z1435 u26 26) u32 32),(R Z5049 u62 62),(R (R Z1435 u26 26) u32 32),(R (R Z1435 u26 26) u32 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5806 u100 100),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3205 u128 128),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u79 Z811 79),(R (R Z4616 u62 62) u100 100),(R u79 Z811 79),(R u79 Z811 79)⟩,⟨Z1853,(R Z5413 u62 62),Z1853,Z1853⟩,⟨Z2633,(R (R Z6255 u16 16) u92 92),Z2633,Z2633⟩,⟨Z3581,(R (R Z7565 u64 64) u128 128),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z172,Z3862,(R (R Z7847 u64 64) u128 128),Z172⟩,⟨(R Z1039 u92 92),Z4844,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2069,(R (R Z5612 u26 26) u32 32),Z2069,Z2069⟩,⟨Z2830,Z6911,Z2830,Z2830⟩⟩,⟨⟨Z365,(R Z4280 u100 100),Z365,Z365⟩,⟨(R Z1250 u87 87),(R Z4963 u22 22),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2246 43),(R Z5707 u62 62),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2994,(R (R Z7226 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z533 u15 15),(R Z4476 u32 32),(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1605,(R Z5324 u22 22),Z1605,Z1605⟩,⟨(R u49 Z2501 49),(R Z5826 u62 62),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4680,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u109 Z1931 109),(R (R Z5444 u22 22) u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2676,Z6713,Z2676,Z2676⟩,⟨Z3653,(R (R Z7617 u64 64) u128 128),Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R (R Z7631 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z921,Z4692,Z921,Z921⟩,⟨Z1955,(R Z5449 u22 22),Z1955,Z1955⟩,⟨Z2681,Z6726,Z2681,Z2681⟩⟩,⟨⟨Z181,Z3875,Z181,Z181⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4859 u32 32) u100 100),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z2084,(R (R Z5619 u26 26) u100 100),Z2084,Z2084⟩,⟨(R Z2838 u87 87),(R Z6949 u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z376,Z4304,Z376,Z376⟩,⟨(R u29 Z1267 29),(R (R Z4982 u26 26) u100 100),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u43 Z2251 43),(R (R Z5757 u32 32) u100 100),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u43 Z3007 43),(R Z7251 u92 92),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u107 (R u79 Z551 79) 107),Z4496,(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨(R (R Z1672 u92 92) u94 94),(R (R Z5343 u26 26) u100 100),(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,⟨(R u113 Z2509 113),Z5836,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,Z7429,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7679,(R u65 Z32 65)⟩,⟨Z971,(R Z4736 u22 22),Z971,Z971⟩,⟨Z1990,(R (R Z5475 u22 22) u100 100),Z1990,Z1990⟩,⟨Z2734,(R (R Z6769 u16 16) u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z232 65),Z4002,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u94 94),(R Z4875 u100 100),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5642 u26 26),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,(R (R Z7026 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨Z393,(R Z4340 u22 22),Z393,Z393⟩,⟨(R Z1357 u92 92),(R Z5014 u32 32),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2314 109),(R Z5773 u32 32),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3067,(R Z7308 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z596,(R Z4566 u32 32),Z596,Z596⟩,⟨Z1745,(R Z5374 u32 32),Z1745,Z1745⟩,⟨(R u49 Z2525 49),Z5863,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3401,Z7493,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R Z7754 u92 92),(R u65 Z69 65)⟩,⟨Z997,Z4795,Z997,Z997⟩,⟨Z2038,(R Z5493 u22 22),Z2038,Z2038⟩,⟨Z2776,Z6812,Z2776,Z2776⟩⟩,⟨⟨Z292,(R Z4062 u22 22),Z292,Z292⟩,⟨(R u23 Z1162 23),Z4897,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2206,(R Z5668 u32 32),Z2206,Z2206⟩,⟨(R u113 Z2924 113),Z7110,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4367 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1407 u92 92),(R Z5034 u62 62),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5789 u100 100),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z4582 u32 32) u62 62),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u43 Z1804 43),Z5399,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2579 49),Z6058,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3498,(R Z7523 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z148,Z3830,Z7818,Z148⟩,⟨Z1019,(R (R Z4828 u26 26) u32 32),Z1019,Z1019⟩,⟨Z2058,(R (R Z5588 u26 26) u32 32),Z2058,Z2058⟩,⟨(R u23 Z2797 23),Z6872,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4114 u62 62),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1238,(R Z4950 u62 62),Z1238,Z1238⟩,⟨(R u107 Z2232 107),(R Z5696 u62 62),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2983,(R Z7174 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z505,(R Z4452 u26 26),Z505,Z505⟩,⟨(R u30 (R u29 Z1471 29) 30),(R Z5054 u62 62),(R u30 (R u29 Z1471 29) 30),(R u30 (R u29 Z1471 29) 30)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5811 u100 100),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R (R Z3210 u94 94) u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z822,Z4632,Z822,Z822⟩,⟨Z1862,(R (R Z5431 u22 22) u26 26),Z1862,Z1862⟩,⟨Z2647,(R (R Z6446 u64 64) u128 128),Z2647,Z2647⟩,⟨Z3589,(R Z7578 u92 92),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,(R Z7644 u92 92),(R u65 Z20 65)⟩,⟨Z926,Z4700,Z926,Z926⟩,⟨Z1964,(R Z5453 u22 22),Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z6735,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3883,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1122,(R Z4863 u32 32),Z1122,Z1122⟩,⟨Z2091,(R (R (R Z5623 u26 26) u62 62) u100 100),Z2091,Z2091⟩,⟨Z2843,Z6976,Z2843,Z2843⟩⟩,⟨⟨Z380,(R (R Z4320 u22 22) u26 26),Z380,Z380⟩,⟨(R Z1301 u93 93),(R Z4988 u26 26),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u107 Z2272 107),(R Z5761 u32 32),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3031 107),(R (R Z7277 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u107 Z558 107),Z4500,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5350 u26 26) u62 62),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2513 113),(R Z5845 u62 62),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R Z7445 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R (R (R Z7696 u64 64) u92 92) u128 128),(R u1 Z39 1)⟩,⟨(R Z984 u87 87),Z4745,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1994,(R (R (R Z5479 u22 22) u62 62) u100 100),Z1994,Z1994⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z6777 u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z244,(R Z4016 u100 100),Z244,Z244⟩,⟨(R u23 Z1150 23),Z4882,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2175,(R Z5646 u26 26),Z2175,Z2175⟩,⟨Z2876,Z7047,Z2876,Z2876⟩⟩,⟨⟨Z397,(R Z4350 u22 22),Z397,Z397⟩,⟨Z1362,(R Z5018 u32 32),Z1362,Z1362⟩,⟨(R u109 Z2322 109),(R (R Z5777 u32 32) u62 62),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3076,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R Z612 u92 92),(R Z4570 u32 32),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1774,(R Z5378 u32 32),Z1774,Z1774⟩,⟨(R u49 Z2532 49),Z5867,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3434,(R Z7502 u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7797,(R u1 Z92 1)⟩,⟨Z1001,(R (R Z4800 u22 22) u26 26),Z1001,Z1001⟩,⟨(R Z2046 u111 111),(R (R Z5497 u22 22) u62 62),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2780,Z6824,Z2780,Z2780⟩⟩,⟨⟨(R Z299 u78 78),Z4076,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1167 23),(R Z4901 u62 62),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2214 43),(R Z5675 u100 100),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2942,(R (R Z7127 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R Z4429 u26 26) u32 32),Z459,Z459⟩,⟨(R Z1411 u92 92),Z5042,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2358 109),(R Z5796 u100 100),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3137 109),(R (R Z7354 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R u79 Z773 79) u111 111),(R Z4588 u32 32),(R (R u79 Z773 79) u111 111),(R (R u79 Z773 79) u111 111)⟩,⟨(R u107 Z1830 107),(R Z5406 u62 62),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2605 113),Z6190,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3540,Z7540,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z156,Z3848,(R (R Z7831 u64 64) u128 128),Z156⟩,⟨Z1027,(R Z4834 u26 26),Z1027,Z1027⟩,⟨Z2062,(R Z5595 u26 26),Z2062,Z2062⟩,⟨(R u23 Z2807 23),(R (R Z6882 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z353,(R Z4256 u22 22),Z353,Z353⟩,⟨Z1242,(R (R Z4956 u22 22) u32 32),Z1242,Z1242⟩,⟨(R u107 Z2239 107),(R Z5700 u62 62),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,(R Z7183 u16 16),Z2987,Z2987⟩⟩,⟨⟨(R Z510 u78 78),(R Z4460 u26 26),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 (R Z1492 u13 13) 29),(R Z5315 u22 22),(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨Z2479,(R (R Z5816 u62 62) u100 100),Z2479,Z2479⟩,⟨(R Z3235 u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4648,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u45 Z1898 45),(R (R Z5436 u22 22) u26 26),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2661,(R Z6542 u92 92),Z2661,Z2661⟩,⟨Z3632,Z7584,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u65 Z24 65)⟩,⟨Z933,Z4712,Z933,Z933⟩,⟨Z1969,(R (R Z5467 u22 22) u32 32),Z1969,Z1969⟩,⟨(R u113 Z2713 113),Z6740,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,(R Z3934 u32 32),Z194,Z194⟩,⟨Z1131,(R Z4867 u32 32),Z1131,Z1131⟩,⟨(R Z2098 u100 100),(R Z5631 u26 26),(R Z2098 u100 100),(R Z2098 u100 100)⟩,⟨Z2856,(R Z6995 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z385,(R (R Z4329 u22 22) u32 32),Z385,Z385⟩,⟨(R Z1306 u93 93),Z4996,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2294 u100 100),(R Z5765 u32 32),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u107 Z3041 107),(R (R Z7286 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z573,(R (R Z4553 u32 32) u100 100),Z573,Z573⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5355,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5855 u62 62),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3357,(R (R Z7467 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,Z7709,(R u1 Z45 1)⟩,⟨Z989,(R Z4749 u62 62),Z989,Z989⟩,⟨Z2017,(R Z5484 u22 22),Z2017,Z2017⟩,⟨Z2768,(R Z6783 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u14 Z258 14),Z4028,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u23 Z1154 23),Z4889,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2179,(R (R Z5650 u26 26) u62 62),Z2179,Z2179⟩,⟨(R Z2887 u128 128),(R Z7056 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z401,(R Z4357 u22 22),Z401,Z401⟩,⟨Z1381,(R Z5024 u100 100),Z1381,Z1381⟩,⟨(R u109 Z2326 109),(R (R Z5781 u32 32) u62 62),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7329 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z616 u92 92),(R Z4574 u32 32),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R Z1780 u100 100),(R Z5384 u100 100),(R Z1780 u100 100),(R Z1780 u100 100)⟩,⟨(R u113 Z2552 113),(R Z5871 u62 62),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3451,Z7509,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3811,Z7804,(R u65 Z118 65)⟩,⟨Z1005,(R Z4806 u22 22),Z1005,Z1005⟩,⟨Z2050,(R (R Z5501 u22 22) u62 62),Z2050,Z2050⟩,⟨Z2785,(R Z6843 u92 92),Z2785,Z2785⟩⟩,⟨⟨(R u23 Z306 23),(R Z4084 u32 32),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R u23 Z1173 23),(R Z4939 u26 26),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R u43 Z2222 43),Z5683,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z2968 u26 26) u62 62),Z7152,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4434 u26 26) u100 100),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1423,Z5046,Z1423,Z1423⟩,⟨(R Z2381 u78 78),(R Z5803 u100 100),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3153 u93 93),(R (R Z7359 u16 16) u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u79 Z808 79),(R Z4604 u100 100),(R u79 Z808 79),(R u79 Z808 79)⟩,⟨Z1847,(R Z5410 u62 62),Z1847,Z1847⟩,⟨(R u113 Z2616 113),(R Z6241 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3572,(R (R Z7556 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z161,Z3859,(R (R Z7836 u64 64) u128 128),Z161⟩,⟨(R Z1036 u92 92),(R Z4839 u32 32),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2066,(R (R Z5609 u26 26) u32 32),Z2066,Z2066⟩,⟨Z2819,(R (R Z6900 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z359,(R Z4273 u32 32),Z359,Z359⟩,⟨Z1246,(R Z4960 u22 22),Z1246,Z1246⟩,⟨(R u43 Z2243 43),Z5704,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2991,Z7196,Z2991,Z2991⟩⟩,⟨⟨(R u43 Z521 43),(R Z4468 u26 26),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5321 u22 22),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R (R Z2485 u111 111) u128 128),Z5823,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩,⟨Z3252,(R Z7401 u92 92),Z3252,Z3252⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4668 u62 62),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z5440 u22 22) u26 26),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2669,Z6677,Z2669,Z2669⟩,⟨Z3641,(R Z7594 u92 92),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,Z7674,(R u65 Z28 65)⟩,⟨(R u23 Z953 23),(R Z4724 u62 62),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1981,(R (R (R Z5471 u22 22) u32 32) u62 62),Z1981,Z1981⟩,⟨(R u113 Z2720 113),(R (R Z6763 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3990 u22 22),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1140,(R Z4871 u100 100),Z1140,Z1140⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5638 u26 26),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z389,(R (R Z4333 u22 22) u100 100),Z389,Z389⟩,⟨Z1353,(R Z5000 u62 62),Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R Z5769 u32 32),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3047,(R (R Z7297 u16 16) u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z588 u16 16),(R Z4558 u32 32),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1731,Z5360,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z5859,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3394,(R (R Z7485 u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R (R Z7732 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z993,(R Z4789 u32 32),Z993,Z993⟩,⟨Z2022,(R Z5489 u22 22),Z2022,Z2022⟩,⟨Z2772,(R Z6796 u92 92),Z2772,Z2772⟩⟩,⟨⟨Z283,(R Z4044 u62 62),Z283,Z283⟩,⟨(R u23 Z1158 23),Z4893,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2202,(R Z5664 u32 32),Z2202,Z2202⟩,⟨(R Z2891 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z405,(R (R Z4363 u22 22) u62 62),Z405,Z405⟩,⟨Z1385,(R Z5028 u100 100),Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R Z5785 u32 32),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7337 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),(R Z4578 u32 32),(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u43 Z1789 43),(R Z5389 u100 100),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z5989 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3488,Z7516,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R (R Z7811 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1009,(R Z4810 u22 22),Z1009,Z1009⟩,⟨Z2054,(R Z5505 u22 22),Z2054,Z2054⟩,⟨Z2792,(R (R Z6862 u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u79 Z328 79),Z4100,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u23 Z1208 23),Z4946,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u107 Z2226 107),(R Z5691 u62 62),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2976,(R (R Z7162 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z495,(R Z4442 u26 26),Z495,Z495⟩,⟨(R (R Z1436 u26 26) u32 32),Z5050,(R (R Z1436 u26 26) u32 32),(R (R Z1436 u26 26) u32 32)⟩,⟨Z2435,(R Z5807 u100 100),Z2435,Z2435⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7380 u16 16),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z812 79),(R Z4620 u100 100),(R u79 Z812 79),(R u79 Z812 79)⟩,⟨Z1856,Z5414,Z1856,Z1856⟩,⟨Z2636,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2636,Z2636⟩,⟨Z3582,Z7567,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z173,Z3863,(R (R Z7850 u64 64) u128 128),Z173⟩,⟨(R Z1040 u92 92),Z4845,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2077,(R (R Z5613 u26 26) u32 32),Z2077,Z2077⟩,⟨Z2834,(R Z6925 u16 16),Z2834,Z2834⟩⟩,⟨⟨Z366,Z4284,Z366,Z366⟩,⟨(R Z1251 u87 87),(R (R Z4964 u22 22) u62 62),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2247 43),(R (R Z5753 u32 32) u100 100),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2996,Z7232,Z2996,Z2996⟩⟩,⟨⟨(R u107 Z542 107),Z4484,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u79 Z1608 79),(R (R Z5325 u22 22) u62 62),(R u79 Z1608 79),(R u79 Z1608 79)⟩,⟨(R u49 Z2505 49),Z5827,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3262 u111 111) u128 128),Z7412,(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4684,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨Z1939,(R (R Z5445 u22 22) u100 100),Z1939,Z1939⟩,⟨(R Z2677 u100 100),(R Z6715 u16 16),(R Z2677 u100 100),(R Z2677 u100 100)⟩,⟨Z3654,(R (R Z7622 u64 64) u128 128),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3668,Z7635,(R u1 Z13 1)⟩,⟨Z922,Z4694,Z922,Z922⟩,⟨Z1956,(R Z5450 u22 22),Z1956,Z1956⟩,⟨(R u49 Z2682 49),(R (R Z6730 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z184,Z3880,Z184,Z184⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z4860 u32 32),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z2085,(R (R Z5620 u26 26) u100 100),Z2085,Z2085⟩,⟨(R Z2839 u87 87),Z6953,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4308 u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1278 u26 26),(R Z4985 u26 26),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2252 43),(R (R Z5758 u32 32) u100 100),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3009 43),Z7269,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u107 Z554 107),Z4497,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R Z5347 u26 26),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2510 113),Z5839,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R (R Z7433 u64 64) u128 128),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7682,(R u65 Z34 65)⟩,⟨Z972,Z4739,Z972,Z972⟩,⟨Z1991,(R (R Z5476 u22 22) u100 100),Z1991,Z1991⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z6771 u16 16),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1146 u94 94),Z4876,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5643 u26 26),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2870,(R (R Z7030 u64 64) u128 128),Z2870,Z2870⟩⟩,⟨⟨Z394,(R Z4346 u22 22),Z394,Z394⟩,⟨(R Z1358 u94 94),(R Z5015 u32 32),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2315 109),(R Z5774 u32 32),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),(R (R Z7310 u16 16) u92 92),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z602,(R Z4567 u32 32),Z602,Z602⟩,⟨Z1746,(R Z5375 u32 32),Z1746,Z1746⟩,⟨(R u49 Z2528 49),(R Z5864 u62 62),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3428,Z7498,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R (R (R Z7758 u64 64) u92 92) u128 128),(R u65 Z70 65)⟩,⟨Z998,Z4796,Z998,Z998⟩,⟨Z2041,(R Z5494 u22 22),Z2041,Z2041⟩,⟨Z2777,(R Z6819 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R Z294 u78 78),(R Z4064 u22 22),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1163 23),Z4898,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u43 Z2211 43),(R Z5669 u32 32),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2928 113),Z7112,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4368 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1408 u92 92),Z5035,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5790 u100 100),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7345 u16 16),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u79 Z758 79),(R (R Z4583 u32 32) u62 62),(R u79 Z758 79),(R u79 Z758 79)⟩,⟨Z1807,(R Z5401 u62 62),Z1807,Z1807⟩,⟨(R u113 Z2602 113),Z6073,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3510,(R Z7525 u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z150,Z3831,(R (R Z7822 u64 64) u128 128),Z150⟩,⟨Z1021,(R (R Z4829 u26 26) u100 100),Z1021,Z1021⟩,⟨Z2059,(R Z5592 u26 26),Z2059,Z2059⟩,⟨Z2801,(R (R Z6873 u64 64) u128 128),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z341 79),(R Z4116 u62 62),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1239,Z4951,Z1239,Z1239⟩,⟨(R u107 Z2233 107),Z5697,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2984,(R Z7177 u16 16),Z2984,Z2984⟩⟩,⟨⟨(R Z506 u78 78),(R Z4454 u26 26),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u30 (R u29 Z1473 29) 30),Z5055,(R u30 (R u29 Z1473 29) 30),(R u30 (R u29 Z1473 29) 30)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z5812 u62 62) u100 100),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R Z7389 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z823,Z4636,Z823,Z823⟩,⟨Z1863,(R (R (R Z5433 u22 22) u26 26) u32 32),Z1863,Z1863⟩,⟨Z2648,Z6469,Z2648,Z2648⟩,⟨Z3591,Z7580,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7646 u92 92),(R u65 Z21 65)⟩,⟨Z927,(R Z4702 u62 62),Z927,Z927⟩,⟨Z1965,(R (R (R Z5464 u22 22) u32 32) u100 100),Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6736,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3884,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1124,(R Z4864 u32 32),Z1124,Z1124⟩,⟨Z2095,(R (R Z5624 u26 26) u100 100),Z2095,Z2095⟩,⟨Z2844,Z6977,Z2844,Z2844⟩⟩,⟨⟨Z381,(R Z4321 u22 22),Z381,Z381⟩,⟨(R Z1302 u93 93),(R (R Z4989 u26 26) u62 62),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u107 Z2274 107),(R Z5762 u32 32),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3033 107),Z7278,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z565,Z4504,Z565,Z565⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R Z5351 u26 26),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2514 113),Z5851,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3337,(R Z7447 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z7706,(R u1 Z41 1)⟩,⟨(R Z985 u87 87),Z4746,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1995,(R (R Z5480 u22 22) u100 100),Z1995,Z1995⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z247,Z4020,Z247,Z247⟩,⟨(R u23 Z1151 23),Z4883,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2176,(R Z5647 u26 26),Z2176,Z2176⟩,⟨Z2879,(R (R Z7052 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z398,(R Z4351 u22 22),Z398,Z398⟩,⟨Z1364,(R (R Z5019 u32 32) u62 62),Z1364,Z1364⟩,⟨(R u109 Z2323 109),(R Z5778 u32 32),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3077 u64 64),(R Z7320 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z613,(R Z4571 u32 32),Z613,Z613⟩,⟨Z1775,(R Z5379 u32 32),Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z5868 u62 62),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3436,Z7504,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7798,(R u65 Z115 65)⟩,⟨Z1002,(R Z4801 u22 22),Z1002,Z1002⟩,⟨(R Z2047 u111 111),(R Z5498 u22 22),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2781,(R (R Z6828 u64 64) u128 128),Z2781,Z2781⟩⟩,⟨⟨Z300,(R Z4081 u32 32),Z300,Z300⟩,⟨(R u23 Z1168 23),Z4902,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2216 43),(R Z5676 u100 100),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2946,(R Z7131 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4430 u26 26) u32 32),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1412,Z5043,Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z5797 u100 100),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3139 109),(R (R Z7355 u16 16) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R u79 Z774 79) u111 111),(R Z4592 u100 100),(R (R u79 Z774 79) u111 111),(R (R u79 Z774 79) u111 111)⟩,⟨(R Z1833 u100 100),Z5407,(R Z1833 u100 100),(R Z1833 u100 100)⟩,⟨(R u113 Z2612 113),Z6206,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3547,Z7543,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z158,Z3849,Z7833,Z158⟩,⟨Z1028,(R Z4835 u26 26),Z1028,Z1028⟩,⟨Z2063,(R (R Z5596 u26 26) u62 62),Z2063,Z2063⟩,⟨Z2815,(R (R Z6883 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z354,(R Z4262 u26 26),Z354,Z354⟩,⟨Z1243,(R (R Z4957 u22 22) u100 100),Z1243,Z1243⟩,⟨(R u107 Z2240 107),Z5701,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2988,(R Z7185 u16 16),Z2988,Z2988⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4462 u26 26) u62 62),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R (R Z5317 u22 22) u32 32),Z1572,Z1572⟩,⟨(R (R Z2482 u111 111) u128 128),Z5817,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨(R Z3236 u64 64),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1899 45),(R (R Z5437 u22 22) u26 26),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2663,(R (R Z6650 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3633,Z7585,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7664,(R u65 Z25 65)⟩,⟨Z934,(R Z4716 u62 62),Z934,Z934⟩,⟨Z1972,(R (R Z5468 u22 22) u32 32),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6742,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3976,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1133,(R Z4868 u100 100),Z1133,Z1133⟩,⟨Z2099,(R Z5633 u26 26),Z2099,Z2099⟩,⟨(R Z2861 u64 64),(R Z6996 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z386,(R (R Z4330 u22 22) u32 32),Z386,Z386⟩,⟨Z1341,Z4997,Z1341,Z1341⟩,⟨(R u45 Z2297 45),(R (R Z5766 u32 32) u62 62),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u107 Z3042 107),(R (R Z7289 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z579,(R (R Z4554 u32 32) u100 100),Z579,Z579⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5357,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),Z5856,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3373,Z7474,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R (R Z7711 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z990,Z4750,Z990,Z990⟩,⟨Z2018,(R Z5485 u22 22),Z2018,Z2018⟩,⟨Z2769,Z6788,Z2769,Z2769⟩⟩,⟨⟨(R u14 Z262 14),Z4032,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u23 Z1155 23),Z4890,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2195,(R Z5651 u26 26),Z2195,Z2195⟩,⟨(R Z2888 u128 128),(R Z7062 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z402,(R Z4360 u22 22),Z402,Z402⟩,⟨Z1382,(R Z5025 u100 100),Z1382,Z1382⟩,⟨(R u109 Z2327 109),(R Z5782 u32 32),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R Z4575 u32 32),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R Z1781 u100 100),(R Z5386 u100 100),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨(R u113 Z2553 113),(R Z5872 u62 62),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3452,(R (R Z7511 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7805,(R u65 Z126 65)⟩,⟨Z1006,(R Z4807 u22 22),Z1006,Z1006⟩,⟨Z2051,(R Z5502 u22 22),Z2051,Z2051⟩,⟨Z2787,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z307,(R Z4088 u100 100),Z307,Z307⟩,⟨(R u23 Z1174 23),Z4940,(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨(R u43 Z2223 43),(R Z5685 u62 62),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2971 u26 26) u62 62),Z7155,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u14 Z477 14),(R (R Z4436 u26 26) u100 100),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1433,Z5047,Z1433,Z1433⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5804 u100 100),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3189,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z809 79),(R Z4608 u100 100),(R u79 Z809 79),(R u79 Z809 79)⟩,⟨Z1849,Z5411,Z1849,Z1849⟩,⟨(R u113 Z2617 113),(R Z6246 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3575,(R (R Z7560 u64 64) u128 128),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z164,Z3860,(R (R Z7839 u64 64) u128 128),Z164⟩,⟨(R Z1037 u92 92),(R Z4840 u100 100),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2067,(R (R Z5610 u26 26) u32 32),Z2067,Z2067⟩,⟨Z2821,(R Z6901 u16 16),Z2821,Z2821⟩⟩,⟨⟨Z360,(R Z4274 u32 32),Z360,Z360⟩,⟨Z1247,(R Z4961 u22 22),Z1247,Z1247⟩,⟨(R u43 Z2244 43),(R Z5705 u62 62),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2992,(R (R Z7214 u64 64) u128 128),Z2992,Z2992⟩⟩,⟨⟨(R u43 Z522 43),(R Z4473 u32 32),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u23 Z1590 23),(R Z5322 u22 22),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2486 u111 111) u128 128),Z5824,(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩,⟨(R (R Z3258 u111 111) u128 128),Z7405,(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4672,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),(R (R (R Z5441 u22 22) u26 26) u62 62),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2672,(R (R Z6698 u64 64) u128 128),Z2672,Z2672⟩,⟨Z3649,Z7607,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7675,(R u65 Z29 65)⟩,⟨(R u23 Z954 23),Z4728,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1982,(R (R Z5472 u22 22) u32 32),Z1982,Z1982⟩,⟨(R u113 Z2725 113),(R Z6766 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3992 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1142 u94 94),(R Z4872 u100 100),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5639 u26 26),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),Z7016,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z390,(R (R Z4334 u22 22) u100 100),Z390,Z390⟩,⟨(R (R Z1354 u92 92) u94 94),Z5001,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2307 45),(R Z5770 u32 32),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3052,(R Z7302 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z589,(R Z4560 u32 32),Z589,Z589⟩,⟨Z1742,(R Z5361 u62 62),Z1742,Z1742⟩,⟨Z2522,(R Z5860 u62 62),Z2522,Z2522⟩,⟨Z3395,(R (R Z7487 u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z7742 u92 92),(R u65 Z66 65)⟩,⟨Z994,(R Z4790 u100 100),Z994,Z994⟩,⟨Z2025,(R Z5490 u22 22),Z2025,Z2025⟩,⟨Z2773,Z6800,Z2773,Z2773⟩⟩,⟨⟨Z285,Z4046,Z285,Z285⟩,⟨(R u23 Z1159 23),Z4894,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2203,(R Z5665 u32 32),Z2203,Z2203⟩,⟨(R Z2892 u128 128),Z7089,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4364 u22 22) u62 62),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1386,Z5030,Z1386,Z1386⟩,⟨(R u45 Z2331 45),(R (R Z5786 u32 32) u62 62),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,(R Z7338 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4579 u32 32),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u43 Z1792 43),Z5393,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z5991 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3489,Z7517,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z139,Z3826,(R (R Z7814 u64 64) u128 128),Z139⟩,⟨Z1011,(R (R Z4811 u22 22) u62 62),Z1011,Z1011⟩,⟨Z2055,(R (R Z5506 u22 22) u62 62),Z2055,Z2055⟩,⟨(R u23 Z2794 23),Z6863,(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨Z330,Z4104,Z330,Z330⟩,⟨(R u23 Z1211 23),Z4947,(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨(R u107 Z2228 107),Z5693,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,Z7164,Z2978,Z2978⟩⟩,⟨⟨Z499,(R Z4444 u26 26),Z499,Z499⟩,⟨(R u30 (R u29 Z1467 29) 30),Z5051,(R u30 (R u29 Z1467 29) 30),(R u30 (R u29 Z1467 29) 30)⟩,⟨(R Z2456 u64 64),(R Z5808 u100 100),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R u79 Z813 79),Z4624,(R u79 Z813 79),(R u79 Z813 79)⟩,⟨Z1858,(R Z5415 u62 62),Z1858,Z1858⟩,⟨Z2639,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2639,Z2639⟩,⟨Z3585,Z7570,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,⟨(R Z1041 u92 92),Z4846,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2078,(R (R Z5614 u26 26) u32 32),Z2078,Z2078⟩,⟨(R Z2835 u87 87),(R Z6926 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z369,Z4290,Z369,Z369⟩,⟨(R Z1252 u87 87),(R Z4965 u22 22),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2248 43),(R (R Z5754 u32 32) u100 100),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2997,Z7233,Z2997,Z2997⟩⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4488,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨(R u79 Z1617 79),(R Z5326 u22 22),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2506 113),Z5828,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3263 u111 111),(R (R Z7422 u64 64) u128 128),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z906 u22 22),(R Z4686 u62 62),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1943,(R Z5446 u22 22),Z1943,Z1943⟩,⟨(R Z2678 u100 100),Z6719,(R Z2678 u100 100),(R Z2678 u100 100)⟩,⟨Z3656,Z7624,Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3670,Z7637,(R u1 Z18 1)⟩,⟨Z923,Z4696,Z923,Z923⟩,⟨Z1959,(R Z5451 u22 22),Z1959,Z1959⟩,⟨(R u49 Z2687 49),(R Z6732 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z188,Z3881,Z188,Z188⟩,⟨(R Z1091 u87 87),(R Z4861 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2089,(R (R Z5621 u26 26) u100 100),Z2089,Z2089⟩,⟨Z2840,(R (R Z6958 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z378 u16 16),Z4312,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1283,(R Z4986 u26 26),Z1283,Z1283⟩,⟨(R u107 Z2269 107),(R (R (R Z5759 u32 32) u62 62) u100 100),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3018 43),(R (R Z7271 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4498,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R Z5348 u26 26),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u113 Z2511 113),Z5842,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3325,Z7436,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7686 u64 64) u128 128),Z35⟩,⟨Z982,(R Z4741 u32 32),Z982,Z982⟩,⟨Z1992,(R (R Z5477 u22 22) u100 100),Z1992,Z1992⟩,⟨(R Z2757 u22 22),(R Z6773 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4010 u32 32),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1147 u94 94),Z4877,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5644 u26 26),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R (R Z7033 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z395,(R Z4348 u22 22),Z395,Z395⟩,⟨(R (R Z1359 u92 92) u94 94),(R Z5016 u32 32),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2316 109),(R Z5775 u32 32),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3074 u64 64),(R Z7315 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z604,(R Z4568 u32 32),Z604,Z604⟩,⟨Z1754,(R Z5376 u32 32),Z1754,Z1754⟩,⟨(R u49 Z2529 49),Z5865,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3432,(R (R Z7500 u64 64) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,(R (R (R Z7762 u64 64) u92 92) u128 128),(R u65 Z71 65)⟩,⟨Z999,(R Z4797 u62 62),Z999,Z999⟩,⟨(R Z2043 u111 111),(R Z5495 u22 22),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2778,Z6821,Z2778,Z2778⟩⟩,⟨⟨(R Z295 u78 78),(R Z4070 u26 26),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1164 23),(R Z4899 u62 62),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2212 43),(R (R Z5670 u32 32) u62 62),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2934 113),(R (R Z7117 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4422 u26 26),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1409 u92 92),(R Z5040 u62 62),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2356 109),(R Z5791 u100 100),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7350 u16 16),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u79 Z764 79),(R (R Z4584 u32 32) u62 62),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨(R u107 Z1827 107),Z5403,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2603 113),(R (R Z6098 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3512,(R Z7526 u92 92),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z152,Z3842,(R (R Z7826 u64 64) u128 128),Z152⟩,⟨Z1022,(R Z4832 u26 26),Z1022,Z1022⟩,⟨Z2060,(R Z5593 u26 26),Z2060,Z2060⟩,⟨(R u23 Z2803 23),Z6875,(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R u79 Z344 79),Z4120,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1240,(R (R Z4953 u22 22) u26 26),Z1240,Z1240⟩,⟨(R u107 Z2234 107),Z5698,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2985,(R (R Z7178 u16 16) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R Z507 u78 78),(R Z4456 u26 26),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 (R u29 Z1475 29) 30),(R Z5056 u62 62),(R u30 (R u29 Z1475 29) 30),(R u30 (R u29 Z1475 29) 30)⟩,⟨Z2474,(R Z5813 u100 100),Z2474,Z2474⟩,⟨(R Z3232 u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z829 u78 78),Z4640,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1890,(R (R (R Z5434 u22 22) u26 26) u100 100),Z1890,Z1890⟩,⟨Z2651,(R Z6494 u92 92),Z2651,Z2651⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7647 u92 92),(R u65 Z22 65)⟩,⟨Z930,(R Z4704 u62 62),Z930,Z930⟩,⟨Z1966,(R (R Z5465 u22 22) u32 32),Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6737,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u100 100),Z3885,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1125,(R Z4865 u32 32),Z1125,Z1125⟩,⟨(R Z2096 u100 100),(R Z5626 u26 26),(R Z2096 u100 100),(R Z2096 u100 100)⟩,⟨Z2846,(R (R Z6981 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z382,(R Z4322 u22 22),Z382,Z382⟩,⟨Z1304,(R Z4990 u26 26),Z1304,Z1304⟩,⟨(R u107 Z2275 107),(R Z5763 u32 32),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u107 Z3035 107),Z7281,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z567,(R Z4508 u62 62),Z567,Z567⟩,⟨Z1678,(R Z5353 u32 32),Z1678,Z1678⟩,⟨(R u113 Z2515 113),Z5853,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3339,(R Z7448 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z7707,(R u1 Z42 1)⟩,⟨Z986,Z4747,Z986,Z986⟩,⟨Z1996,(R Z5482 u22 22),Z1996,Z1996⟩,⟨Z2762,Z6779,Z2762,Z2762⟩⟩,⟨⟨(R u14 Z249 14),Z4024,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u23 Z1152 23),Z4885,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2177,(R (R Z5648 u26 26) u62 62),Z2177,Z2177⟩,⟨Z2882,(R Z7054 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z399,(R Z4352 u22 22),Z399,Z399⟩,⟨Z1365,(R Z5020 u32 32),Z1365,Z1365⟩,⟨(R u109 Z2324 109),(R Z5779 u32 32),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3078 u64 64),(R (R Z7322 u16 16) u92 92),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4572 u32 32),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1778 u100 100),(R (R Z5380 u32 32) u62 62),(R Z1778 u100 100),(R Z1778 u100 100)⟩,⟨(R u113 Z2550 113),(R Z5869 u62 62),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3437,Z7506,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,(R (R Z7802 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1003,(R (R Z4803 u22 22) u32 32),Z1003,Z1003⟩,⟨(R Z2048 u111 111),(R Z5499 u22 22),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2782,(R Z6840 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u23 Z303 23),(R Z4082 u32 32),(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u23 Z1170 23),(R Z4903 u62 62),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨(R u43 Z2217 43),(R (R Z5678 u62 62) u100 100),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2949,(R Z7134 u92 92),Z2949,Z2949⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4431 u26 26) u32 32),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1421,Z5044,Z1421,Z1421⟩,⟨(R u109 Z2361 109),(R Z5798 u100 100),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 Z3143 109),(R (R Z7357 u16 16) u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R u79 Z775 79) u111 111),(R Z4596 u100 100),(R (R u79 Z775 79) u111 111),(R (R u79 Z775 79) u111 111)⟩,⟨Z1840,Z5408,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6209,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3551,(R (R Z7545 u64 64) u128 128),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z159,Z3854,Z7834,Z159⟩,⟨Z1031,(R (R Z4836 u26 26) u62 62),Z1031,Z1031⟩,⟨Z2064,(R Z5597 u26 26),Z2064,Z2064⟩,⟨Z2816,Z6889,Z2816,Z2816⟩⟩,⟨⟨Z356,Z4266,Z356,Z356⟩,⟨Z1244,(R Z4958 u22 22),Z1244,Z1244⟩,⟨(R (R u107 Z2241 107) u111 111),Z5702,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z2989,(R Z7186 u16 16),Z2989,Z2989⟩⟩,⟨⟨Z512,(R (R Z4464 u26 26) u62 62),Z512,Z512⟩,⟨(R u29 (R u23 Z1583 23) 29),(R (R Z5318 u22 22) u100 100),(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R Z2483 u111 111),Z5818,(R Z2483 u111 111),(R Z2483 u111 111)⟩,⟨Z3237,Z7399,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4656,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1910 45),(R (R Z5438 u22 22) u26 26),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2665,Z6665,Z2665,Z2665⟩,⟨Z3635,(R (R Z7587 u64 64) u128 128),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R (R Z7666 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z936,Z4718,Z936,Z936⟩,⟨Z1973,(R (R Z5469 u22 22) u32 32),Z1973,Z1973⟩,⟨(R u113 Z2718 113),Z6745,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3988,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1134,(R Z4869 u100 100),Z1134,Z1134⟩,⟨(R Z2100 u100 100),(R (R Z5636 u26 26) u62 62),(R Z2100 u100 100),(R Z2100 u100 100)⟩,⟨(R Z2862 u64 64),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4331 u22 22) u32 32),Z387,Z387⟩,⟨Z1342,Z4998,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R Z5767 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),(R (R Z7291 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4556 u32 32) u100 100),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5358,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),Z5857,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3392,(R (R Z7478 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R Z7722 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z991,(R Z4784 u22 22),Z991,Z991⟩,⟨Z2020,(R (R Z5486 u22 22) u62 62),Z2020,Z2020⟩,⟨Z2770,(R (R Z6792 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z270 u22 22),Z4036,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u23 Z1156 23),Z4891,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2196,(R (R Z5652 u26 26) u62 62),Z2196,Z2196⟩,⟨Z2889,(R Z7065 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z403,(R (R Z4361 u22 22) u62 62),Z403,Z403⟩,⟨Z1383,(R Z5026 u100 100),Z1383,Z1383⟩,⟨(R (R u109 Z2328 109) u111 111),(R Z5783 u32 32),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3102 u92 92),(R Z7332 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 (R u79 Z657 79) 109),(R Z4576 u32 32),(R u109 (R u79 Z657 79) 109),(R u109 (R u79 Z657 79) 109)⟩,⟨Z1782,(R Z5387 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z5953,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3454,(R Z7512 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R (R Z7807 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1007,(R Z4808 u22 22),Z1007,Z1007⟩,⟨Z2052,(R Z5503 u22 22),Z2052,Z2052⟩,⟨Z2789,Z6856,Z2789,Z2789⟩⟩,⟨⟨(R u23 Z310 23),Z4092,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨Z1201,(R Z4942 u32 32),Z1201,Z1201⟩,⟨(R u43 Z2224 43),Z5686,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,Z7158,Z2973,Z2973⟩⟩,⟨⟨Z488,(R Z4438 u26 26),Z488,Z488⟩,⟨(R (R Z1434 u26 26) u32 32),Z5048,(R (R Z1434 u26 26) u32 32),(R (R Z1434 u26 26) u32 32)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5805 u62 62) u100 100),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3201,(R Z7374 u16 16),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z810 79),(R Z4612 u100 100),(R u79 Z810 79),(R u79 Z810 79)⟩,⟨Z1850,Z5412,Z1850,Z1850⟩,⟨Z2628,(R (R Z6253 u16 16) u92 92),Z2628,Z2628⟩,⟨Z3579,(R (R Z7563 u64 64) u128 128),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3861,(R (R Z7841 u64 64) u128 128),Z165⟩,⟨Z1038,Z4843,Z1038,Z1038⟩,⟨Z2068,(R (R Z5611 u26 26) u32 32),Z2068,Z2068⟩,⟨Z2827,Z6906,Z2827,Z2827⟩⟩,⟨⟨Z363,(R Z4276 u32 32),Z363,Z363⟩,⟨(R Z1249 u87 87),(R Z4962 u22 22),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2245 43),Z5706,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2993,(R Z7217 u92 92),Z2993,Z2993⟩⟩,⟨⟨(R u43 Z532 43),(R Z4474 u32 32),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u79 Z1604 79),(R Z5323 u22 22),(R u79 Z1604 79),(R u79 Z1604 79)⟩,⟨(R u49 Z2491 49),Z5825,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7406,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z883,Z4676,Z883,Z883⟩,⟨(R u109 Z1930 109),(R (R Z5442 u22 22) u26 26),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2675 u100 100),(R (R Z6710 u64 64) u128 128),(R Z2675 u100 100),(R Z2675 u100 100)⟩,⟨Z3652,(R (R Z7611 u64 64) u128 128),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R (R Z7677 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z960,(R Z4732 u62 62),Z960,Z960⟩,⟨Z1985,(R (R Z5473 u22 22) u100 100),Z1985,Z1985⟩,⟨(R u113 Z2726 113),(R Z6767 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3998 u26 26),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1143 u94 94),(R Z4873 u100 100),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5640 u26 26),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2866 u64 64),(R (R Z7021 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z391,(R (R Z4336 u22 22) u100 100),Z391,Z391⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z5012 u32 32) u100 100),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2309 45),(R Z5771 u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3054,(R (R (R Z7306 u16 16) u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨(R Z590 u16 16),(R Z4564 u32 32),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1743,Z5362,Z1743,Z1743⟩,⟨(R u49 Z2523 49),Z5861,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3397,Z7489,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R Z7745 u92 92),(R u65 Z67 65)⟩,⟨Z995,Z4793,Z995,Z995⟩,⟨Z2028,(R Z5491 u22 22),Z2028,Z2028⟩,⟨Z2774,Z6801,Z2774,Z2774⟩⟩,⟨⟨Z286,Z4048,Z286,Z286⟩,⟨(R u23 Z1160 23),Z4895,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2204,(R Z5666 u32 32),Z2204,Z2204⟩,⟨(R u49 Z2895 49),Z7092,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z429 u13 13),(R Z4365 u22 22),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1397,Z5031,Z1397,Z1397⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5787 u32 32),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u45 Z3117 45),(R Z7339 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4580 u32 32),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u43 Z1793 43),(R Z5395 u62 62),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2558 113),Z6002,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3491,Z7519,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3828,(R (R Z7816 u64 64) u128 128),Z141⟩,⟨Z1014,(R Z4812 u22 22),Z1014,Z1014⟩,⟨Z2056,(R Z5507 u22 22),Z2056,Z2056⟩,⟨Z2795,Z6864,Z2795,Z2795⟩⟩,⟨⟨(R u79 Z331 79),Z4108,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1220,Z4948,Z1220,Z1220⟩,⟨(R u107 Z2229 107),Z5694,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,(R (R Z7169 u64 64) u128 128),Z2979,Z2979⟩⟩,⟨⟨Z500,(R Z4448 u26 26),Z500,Z500⟩,⟨(R u30 (R u29 Z1468 29) 30),(R Z5052 u62 62),(R u30 (R u29 Z1468 29) 30),(R u30 (R u29 Z1468 29) 30)⟩,⟨(R Z2457 u16 16),(R (R Z5809 u62 62) u100 100),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7383 u16 16),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z820,Z4626,Z820,Z820⟩,⟨Z1859,Z5416,Z1859,Z1859⟩,⟨Z2645,(R Z6309 u92 92),Z2645,Z2645⟩,⟨Z3586,Z7572,Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z178,Z3866,Z178,Z178⟩,⟨Z1042,(R Z4847 u62 62),Z1042,Z1042⟩,⟨Z2079,(R (R (R Z5615 u26 26) u32 32) u62 62),Z2079,Z2079⟩,⟨(R Z2836 u87 87),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z372,Z4296,Z372,Z372⟩,⟨Z1253,(R Z4979 u26 26),Z1253,Z1253⟩,⟨(R u43 Z2249 43),(R (R Z5755 u32 32) u100 100),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2999,(R (R Z7237 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u107 Z547 107),Z4490,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1620 u87 87) u93 93),(R Z5340 u26 26),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),Z5829,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,(R Z7424 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4688 u62 62),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1947,(R Z5447 u22 22),Z1947,Z1947⟩,⟨(R Z2679 u100 100),(R Z6721 u92 92),(R Z2679 u100 100),(R Z2679 u100 100)⟩,⟨Z3660,(R (R Z7626 u64 64) u128 128),Z3660,Z3660⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
