import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s31612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 57349) (lf 57349)) (node (lf 26940786663461) (lf 113254932381712) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 9371900858127027437632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108608430249) (lf 1044949473497514064) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79791760605869319544422404) (lf 3514795) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819243175) (lf 9150341748868272947224) (lf 12819243175) (lf 12819243175)) (node (lf 16175079633) (lf 1098966279136378888) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 1044938479052324906) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 44533509398537) (lf 109964249595920) (lf 44533509398537) (lf 44533509398537)) (node (lf 846777896962130068) (lf 1080977167783411740) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 14564270233) (lf 93467883945996) (lf 14564270233) (lf 14564270233)) (lf 8523800691)) (node (node (lf 7969822190145161560200) (lf 14227767331) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106115691389105) (lf 9150485872852442087464) (lf 106115691389105) (lf 106115691389105)) (node (lf 1990887) (lf 1062952876085444628) (lf 1990887) (lf 1990887)) (lf 1148553160883421374))) (node (node (node (lf 1597587) (lf 3211577) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 1134999473395925008) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027366541) (lf 9372062992111659581512) (lf 14027366541) (lf 14027366541)) (node (lf 9150666052578913616040) (lf 8707628904894762926116) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1006739467) (lf 3244399) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176731369638) (lf 9371810764144247308312) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 134704470204565) (lf 7231916385199915925512) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 12617908272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 46731190509573) (lf 954870333587488792) (lf 46731190509573) (lf 46731190509573)) (node (lf 12416524441) (lf 7084306415907579953182) (lf 12416524441) (lf 12416524441)) (node (lf 1728667) (lf 8707908114877520871436) (lf 1728667) (lf 1728667)) (lf 13872496542763149099064)) (node (node (lf 1279072873654419468) (lf 16912449603) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1614019) (lf 131954281152576) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1071946882005975076) (lf 7852564549) (lf 7852564549)) (lf 3293449))) (node (node (node (lf 13221568645) (lf 3260741) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 1135012667535654928) (lf 128104447385737) (lf 128104447385737)) (node (lf 61028197556295) (lf 103365099544612) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175177963) (lf 1071960076413943844) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 12953460905) (lf 1144001175226662940) (lf 12953460905) (lf 12953460905)) (node (lf 1827033) (lf 130851011411976) (lf 1827033) (lf 1827033)) (node (lf 16846315699) (lf 12752224318) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080563207) (lf 136352529055772) (lf 2080563207) (lf 2080563207)) (node (lf 16845791403) (lf 8855301933377975222302) (lf 16845791403) (lf 16845791403)) (node (lf 16980353237) (lf 846773496498749454) (lf 16980353237) (lf 16980353237)) (lf 16980599027)) (node (node (lf 106113677910169) (lf 1144021520621748288) (lf 106113677910169) (lf 106113677910169)) (node (lf 6912860231) (lf 139651802185806) (lf 6912860231) (lf 6912860231)) (node (lf 7449927719) (lf 936842191719497770) (lf 7449927719) (lf 7449927719)) (lf 3391763))) (node (node (node (lf 11208351879) (lf 3375445) (lf 11208351879) (lf 11208351879)) (node (lf 2885984269) (lf 954846689523630104) (lf 2885984269) (lf 2885984269)) (node (lf 44535523123217) (lf 846753704886501384) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192058063) (lf 882808892198256678) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113810124955787) (lf 3408255) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685041829) (lf 16912449564) (lf 12685041829) (lf 12685041829)) (node (lf 8120901717) (lf 1062937482385784844) (lf 8120901717) (lf 8120901717)) (node (lf 16980549875) (lf 1099008064067895404) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954929301) (lf 11274616867) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581247) (lf 123156577386536) (lf 1581247) (lf 1581247)) (node (lf 123709622460577) (lf 936836693356052500) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703836)) (node (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 7600959383852160712768) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129454227497) (lf 1044932980823097394) (lf 62129454227497) (lf 62129454227497)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 138546786828304) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 9298239982621621616704) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835899593) (lf 15570567272) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 110511187370119) (lf 3228003) (lf 110511187370119) (lf 110511187370119)) (node (lf 16040583345) (lf 113259898847256) (lf 16040583345) (lf 16040583345)) (node (lf 942163) (lf 6789140484234552836104) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 107763548586026) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10035389090457605750792) (lf 138551552344080) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1098981675118133396) (lf 1008922871206674460) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1007709) (lf 96766418878476) (lf 1007709) (lf 1007709)) (lf 17114800375)) (node (node (lf 1946378251) (lf 15033172003) (lf 1946378251) (lf 1946378251)) (node (lf 106115557105825) (lf 8855364989270316662824) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925283) (lf 107762072190996) (lf 1925283) (lf 1925283)) (lf 3195139))) (node (node (node (lf 1409359877) (lf 3309887) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 13825064976) (lf 92919941079177) (lf 92919941079177)) (node (lf 15906611397) (lf 9150666047623862812768) (lf 15906611397) (lf 15906611397)) (node (lf 7449960491) (lf 8560081973902582349860) (lf 7449960491) (lf 7449960491))) (node (node (lf 9597722763) (lf 3408241) (lf 9597722763) (lf 9597722763)) (node (lf 1450033) (lf 9150485864056349065240) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 846777894142672904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587504) (lf 8560226095687728234544) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 117108257235091) (lf 1144021517937393688) (lf 117108257235091) (lf 117108257235091)) (node (lf 136902151184537) (lf 105563719991326) (lf 136902151184537) (lf 136902151184537)) (node (lf 9224371956932425629850) (lf 720657313769357326) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1121531563521933528)) (node (node (lf 10551960982613777399830) (lf 17046683715) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940559313576148996) (lf 113263120072776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 792724804620124198) (lf 16443580645) (lf 16443580645)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3424585) (lf 11074183301) (lf 11074183301)) (node (lf 6789194545579406164104) (lf 1135017065582231568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 100949364644900102929432590) (lf 122608164323366) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 114360215797796) (lf 16980484325) (lf 16980484325))) (node (node (lf 9463480452) (lf 3539321) (lf 9463480452) (lf 9463480452)) (node (lf 131954281685160) (lf 927833887449874460) (lf 131954281685160) (lf 131954281685160)) (node (lf 1728711) (lf 720657313635139596) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 1071964476071067716) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893319) (lf 10603487262) (lf 10268893319) (lf 10268893319)) (node (lf 1126004373065121946) (lf 7822320294045380313118) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 1040479) (lf 1044938477173276686) (lf 1040479) (lf 1040479)) (lf 17114816747)) (node (node (lf 105563922088088) (lf 1144024269602144328) (lf 105563922088088) (lf 105563922088088)) (node (lf 13490512007) (lf 138552693194836) (lf 13490512007) (lf 13490512007)) (node (lf 15638257831) (lf 11409817642) (lf 15638257831) (lf 15638257831)) (lf 3293461))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (node (lf 7315267621) (lf 86871619387416) (lf 7315267621) (lf 7315267621)) (node (lf 62128917192777) (lf 846754804398145544) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194319) (lf 1098981674312433702) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706439) (lf 3539327) (lf 13892706439) (lf 13892706439)) (node (lf 16443138213) (lf 954868679756480540) (lf 16443138213) (lf 16443138213)) (node (lf 6510288921) (lf 6493992581253686394892) (lf 6510288921) (lf 6510288921)) (node (lf 16980582645) (lf 127557308317776) (lf 16980582645) (lf 16980582645))) (node (node (lf 88520954912905) (lf 878307491728326696) (lf 88520954912905) (lf 88520954912905)) (node (lf 17114341567) (lf 139649252048936) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 10738630676) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9335178535360133824700)) (node (node (lf 15369314469) (lf 900803493189845008) (lf 15369314469) (lf 15369314469)) (node (lf 99135754527527676485861384) (lf 9150485886046581620800) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 1044936279357980728) (lf 62129453998121) (lf 62129453998121)) (lf 3408159)))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 1597573) (lf 1597573)) (node (lf 57727112241161) (lf 1008893184392282128) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197963) (lf 9371873840927309676616) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803241) (lf 6494001601647080685604) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 110512261111941) (lf 3178857) (lf 110512261111941) (lf 110512261111941)) (node (lf 16040419495) (lf 136349643374616) (lf 16040419495) (lf 16040419495)) (node (lf 1990867) (lf 90169080578056) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510795824) (lf 846777896827027504) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 82814444134824463330082835) (lf 878294296514854936) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524816023593) (lf 1144030862041055260) (lf 66524816023593) (lf 66524816023593)) (node (lf 614427) (lf 882808890453426188) (lf 614427) (lf 614427)) (lf 1144050661371822310)) (node (node (lf 1302683) (lf 16107044899) (lf 1302683) (lf 1302683)) (node (lf 869299194305118368) (lf 9371954888128416448552) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1876069) (lf 765702107344224292) (lf 1876069) (lf 1876069)) (lf 3318163))) (node (node (node (lf 2483134469) (lf 3440961) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289447) (lf 16643981328) (lf 128104984289447) (lf 128104984289447)) (node (lf 1062970472298791108) (lf 116009215262728) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726059) (lf 846777896021721124) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 4362477585) (lf 8855392002071987912728) (lf 4362477585) (lf 4362477585)) (node (lf 729111) (lf 936852085713534984) (lf 729111) (lf 729111)) (node (lf 1085497268139327664) (lf 134152230699056) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14295441557) (lf 1597468) (lf 14295441557) (lf 14295441557)) (node (lf 12819341483) (lf 123155906297886) (lf 12819341483) (lf 12819341483)) (node (lf 6510321693) (lf 792721504877281294) (lf 6510321693) (lf 6510321693)) (lf 1121531562716496056)) (node (node (lf 88521357582479) (lf 1008913531800387648) (lf 88521357582479) (lf 88521357582479)) (node (lf 13490495621) (lf 136352864600136) (lf 13490495621) (lf 13490495621)) (node (lf 15906676933) (lf 1044926383753330726) (lf 15906676933) (lf 15906676933)) (lf 3293455))) (node (node (node (lf 1006706695) (lf 3293515) (lf 1006706695) (lf 1006706695)) (node (lf 8560118009301034107016) (lf 1144050653250650128) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8781650092566125297862) (lf 116012436914256) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856897103) (lf 130852890460196) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 17043571204103) (lf 3391869) (lf 17043571204103) (lf 17043571204103)) (node (lf 1378164161560985618) (lf 1144006672784883740) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 2023647) (lf 765699906978791436) (lf 2023647) (lf 2023647)) (node (lf 66528306045013) (lf 1071971073140834384) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1253401) (lf 864777994168983582) (lf 1253401) (lf 1253401)) (node (lf 16980123837) (lf 9371900839435329765406) (lf 16980123837) (lf 16980123837)) (node (lf 2089183) (lf 8781587005880947834894) (lf 2089183) (lf 2089183)) (lf 2072701)) (node (node (lf 123158188531864) (lf 1117009268907638868) (lf 123158188531864) (lf 123158188531864)) (node (lf 8486430125394151096454) (lf 138553498501216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 936845490254381104) (lf 15503777959) (lf 15503777959)) (lf 3408153))) (node (node (node (lf 22541129293829) (lf 3359067) (lf 22541129293829) (lf 22541129293829)) (node (lf 1351139265060618276) (lf 7822131139562495524888) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 12396716465226540187664) (lf 738678308946083848) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911055) (lf 846773498377797674) (lf 16040911055) (lf 16040911055))) (node (node (lf 26939175854093) (lf 13086457872) (lf 26939175854093) (lf 26939175854093)) (node (lf 16443220153) (lf 1144019866924613660) (lf 16443220153) (lf 16443220153)) (node (lf 15101272277) (lf 8707601870102859120652) (lf 15101272277) (lf 15101272277)) (node (lf 139104664461525) (lf 134155988795496) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349897) (lf 1116985074618007587) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 8265006128515753967656) (lf 17114325151) (lf 17114325151)) (node (lf 942183) (lf 846770198366470164) (lf 942183) (lf 942183)) (lf 14093884496544902529118)) (node (node (lf 1324114368224616482) (lf 1116976278524854288) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107668971721) (lf 8265069192104676802624) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807456308923179341512744) (lf 114361827065936) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522847)))) (node (node (node (node (lf 1204363) (lf 3162419) (lf 1204363) (lf 1204363)) (node (lf 57728185999397) (lf 864783491727163408) (lf 57728185999397) (lf 57728185999397)) (node (lf 15906463941) (lf 8855446071655795523656) (lf 15906463941) (lf 15906463941)) (node (lf 9150666052579048063144) (lf 91270471270436) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 900812293645844612) (lf 3342697) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12819161231) (lf 7600923333064909127704) (lf 12819161231) (lf 12819161231)) (node (lf 102762974726248130400632900) (lf 8560036922513145774088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192107217) (lf 936852088397889584) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 15944596496403) (lf 864780748853870616) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405189058262794264) (lf 1135043453861691420) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 1810635) (lf 1098981672567603212) (lf 1810635) (lf 1810635)) (lf 13872496543863466164312)) (node (node (lf 10478164980977407000588) (lf 16644333688) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1597507) (lf 109964048269376) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 103365100175396) (lf 7047258149) (lf 7047258149)) (lf 3547567))) (node (node (node (lf 4630814725) (lf 3547567) (lf 4630814725) (lf 4630814725)) (node (lf 97318121808009) (lf 927847081589604368) (lf 97318121808009) (lf 97318121808009)) (node (lf 1062970471896088716) (lf 14161510560) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8389501035) (lf 882808892064038948) (lf 8389501035) (lf 8389501035))) (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 900806791724777500) (lf 62126769446953) (lf 62126769446953)) (node (lf 581655) (lf 1098981672299167752) (lf 581655) (lf 581655)) (node (lf 111830139851395719213236274) (lf 1044938479991849016) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1677910035) (lf 116559171977244) (lf 1677910035) (lf 1677910035)) (node (lf 12819259547) (lf 139648580960286) (lf 12819259547) (lf 12819259547)) (node (lf 15101305045) (lf 10738581518) (lf 15101305045) (lf 15101305045)) (lf 8389615731)) (node (node (lf 8191210140627843104918) (lf 1116999922857476160) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15369543813) (lf 123159127523406) (lf 15369543813) (lf 15369543813)) (node (lf 15369543845) (lf 801734202898137130) (lf 15369543845) (lf 15369543845)) (lf 3440913))) (node (node (node (lf 9597689991) (lf 3490127) (lf 9597689991) (lf 9597689991)) (node (lf 1925291) (lf 10200776728) (lf 1925291) (lf 1925291)) (node (lf 8781650092016033906830) (lf 1728700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13503584177088541573222) (lf 96768163708966) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 9961593089371192508422) (lf 3506557) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12685090995) (lf 14227767324) (lf 12685090995) (lf 12685090995)) (node (lf 2023575) (lf 103364831576076) (lf 2023575) (lf 2023575)) (node (lf 13724936101522781798484) (lf 1071984267280367720) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330573011789929414664) (lf 954870333990141982) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 69823350956063) (lf 105564391079976) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 792721505279934484) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716)) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 139654083887216) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243881) (lf 11812470832) (lf 62129454243881) (lf 62129454243881)) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3408225) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879669927) (lf 7084306412609045069848) (lf 11879669927) (lf 11879669927)) (node (lf 123709085573321) (lf 801728703729385480) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946281) (lf 8707691958588081111082) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44533509398543) (lf 1597456) (lf 44533509398543) (lf 44533509398543)) (node (lf 12684927125) (lf 1135017065582231580) (lf 12684927125) (lf 12684927125)) (node (lf 15101272265) (lf 6494019602851450667020) (lf 15101272265) (lf 15101272265)) (lf 9298276040563618513108)) (node (node (lf 7969714099905612644488) (lf 13423108168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 175926223028280) (lf 7600959370658021179432) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990885) (lf 101165002326036) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)) (node (node (lf 11342766215) (lf 92361661317136) (lf 11342766215) (lf 11342766215)) (node (lf 7969930299079227113608) (lf 9371873836529263165504) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803303) (lf 1540256) (lf 136905372803303) (lf 136905372803303)) (lf 3326245))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 90117) (lf 90117)) (node (lf 31338833174565) (lf 123151744991248) (lf 31338833174565) (lf 31338833174565)) (node (lf 1663051) (lf 8855446067257749012544) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1098992669026058320) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79791760605869320014209030) (lf 3539297) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11879637135) (lf 9297915701458217795608) (lf 11879637135) (lf 11879637135)) (node (lf 132506252353737) (lf 10738532360) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1062952877561839658) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10035244958226898321416) (lf 116561319460880) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1098981675520901284) (lf 1117005965339246620) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 16711884953) (lf 6789194529629104635916) (lf 16711884953) (lf 16711884953)) (lf 8523800679)) (node (node (lf 1269787) (lf 14228414548) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 9298059825442386935848) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892547) (lf 12617678868) (lf 1892547) (lf 1892547)) (lf 9408965512754617893054))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57728185999369) (lf 1144006672784883728) (lf 57728185999369) (lf 57728185999369)) (node (lf 15906611409) (lf 8855392031758801862734) (lf 15906611409) (lf 15906611409)) (node (lf 7449976939) (lf 93469494558756) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3285391) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369614) (lf 7600959361861928157208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 9003002018649834406084) (lf 7674638242969750470664) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 7674728336952530599984) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182728842672787832836) (lf 1080971123154092056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622825) (lf 7379454321087469649950) (lf 16711622825) (lf 16711622825)) (node (lf 2056395) (lf 127552744914956) (lf 2056395) (lf 2056395)) (lf 136905775456441)) (node (node (lf 1302559) (lf 16913031292) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 136352327729216) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1098968479770247204) (lf 7852564517) (lf 7852564517)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3293509) (lf 10000375941) (lf 10000375941)) (node (lf 101716705222793) (lf 1144019866924613648) (lf 101716705222793) (lf 101716705222793)) (node (lf 100949364644900102929465414) (lf 116011094540324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484331) (lf 1098981674178215972) (lf 16980484331) (lf 16980484331))) (node (node (lf 1946296333) (lf 3449251) (lf 1946296333) (lf 1946296333)) (node (lf 16174686377) (lf 11274616860) (lf 16174686377) (lf 16174686377)) (node (lf 1777863) (lf 720654015100207116) (lf 1777863) (lf 1777863)) (node (lf 9224480056519836713138) (lf 936856487249707076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10256524826167014998022) (lf 138551552344092) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 855787295240175770) (lf 9150449838557864919070) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 2072797) (lf 846777894545326094) (lf 2072797) (lf 2072797)) (lf 16980599019)) (node (node (lf 123705863954585) (lf 954873085252239432) (lf 123705863954585) (lf 123705863954585)) (node (lf 98531217785703672605851654) (lf 123159530176596) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 1044928582776586282) (lf 16040927463) (lf 16040927463)) (lf 3178773))) (node (node (node (lf 11208417415) (lf 3391829) (lf 11208417415) (lf 11208417415)) (node (lf 7315218469) (lf 1116976278524887064) (lf 7315218469) (lf 7315218469)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194343) (lf 936852087726800934) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3441023) (lf 13892706443) (lf 13892706443)) (node (lf 12685041813) (lf 17046683676) (lf 12685041813) (lf 12685041813)) (node (lf 5973385241) (lf 1098966279404814348) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 15839232108) (lf 16443662549) (lf 16443662549))) (node (node (lf 88520954929289) (lf 11274838056) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953575583) (lf 131952670539816) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764496) (lf 1044923084413141012) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703804)) (node (node (lf 1351717) (lf 756688302966505488) (lf 1351717) (lf 1351717)) (node (lf 99135164195684672269221896) (lf 7822320312737077985344) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500738601) (lf 1098976176351641650) (lf 66527500738601) (lf 66527500738601)) (lf 3490077)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 57727649128487) (lf 139646432673808) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695947) (lf 9372026958916594040896) (lf 1695947) (lf 1695947)) (node (lf 136904835899561) (lf 1099009161700474990) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 110512261111943) (lf 3260771) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040468623) (lf 116558433779736) (lf 16040468623) (lf 16040468623)) (node (lf 679955) (lf 846766899026231304) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 127554758180906) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035389090457605734408) (lf 139651063988240) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1098981675520786580) (lf 1080980466318344220) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 761883) (lf 846774595876175884) (lf 761883) (lf 761883)) (lf 16712130791)) (node (node (lf 2080595987) (lf 15033720928) (lf 2080595987) (lf 2080595987)) (node (lf 106115288670369) (lf 9150512894450206359592) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990851) (lf 9003056024455457079316) (lf 1990851) (lf 1990851)) (lf 3227907))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 14227767312) (lf 128104447402149) (lf 128104447402149)) (node (lf 14832672909) (lf 9298276029010826690656) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235))) (node (node (lf 10403029131) (lf 3441009) (lf 10403029131) (lf 10403029131)) (node (lf 4362477609) (lf 9371846792941266337816) (lf 4362477609) (lf 4362477609)) (node (lf 9003002017000365523092) (lf 8560117987306438590472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8892402629997261095088) (lf 114361021104176) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14295408787) (lf 107212987154460) (lf 14295408787) (lf 14295408787)) (node (lf 136901614182553) (lf 109961766567966) (lf 136901614182553) (lf 136901614182553)) (node (lf 1810525) (lf 8781316789903305113614) (lf 1810525) (lf 1810525)) (lf 1121531563521933496)) (node (node (lf 10551960982613777399822) (lf 17047249022) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926681115941660810297348) (lf 116561655005256) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241477) (lf 801732003874881574) (lf 15638241477) (lf 15638241477)) (lf 3162383))) (node (node (node (lf 13221666949) (lf 3457353) (lf 13221666949) (lf 13221666949)) (node (lf 8560118009301034123428) (lf 1135020364117164048) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100949364644899552838074382) (lf 14161362986) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135039063399416036) (lf 127554355527716) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3187075) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 1008898681950502940) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 846758103201513484) (lf 2023635) (lf 2023635)) (node (lf 68727329415253) (lf 13154877508) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546515) (lf 10940039198) (lf 10671546515) (lf 10671546515)) (node (lf 1126003272882405530) (lf 8855337962174994251806) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 778271) (lf 1062952875682791438) (lf 778271) (lf 778271)) (lf 2089211)) (node (node (lf 123156108132504) (lf 954876383787122766) (lf 123156108132504) (lf 123156108132504)) (node (lf 15503843527) (lf 139652204838996) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 801737501433020464) (lf 16040911047) (lf 16040911047)) (lf 3326229))) (node (node (node (lf 13745036271623) (lf 3539285) (lf 13745036271623) (lf 13745036271623)) (node (lf 7315267597) (lf 7084261376612771282968) (lf 7315267597) (lf 7315267597)) (node (lf 53331750363153) (lf 8781289765007005958152) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114718443) (lf 12617826342) (lf 17114718443) (lf 17114718443))) (node (node (lf 13892837519) (lf 1597475) (lf 13892837519) (lf 13892837519)) (node (lf 16443138197) (lf 1080969471201902620) (lf 16443138197) (lf 16443138197)) (node (lf 8120901705) (lf 6789140486433576091660) (lf 8120901705) (lf 8120901705)) (node (lf 136905641205973) (lf 130855843250256) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 101715631349909) (lf 900827139132686376) (lf 101715631349909) (lf 101715631349909)) (node (lf 140200686117023) (lf 7379562412976084877352) (lf 140200686117023) (lf 140200686117023)) (node (lf 1013431976446263456) (lf 846766899831537684) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139544861982818492)) (node (node (lf 15369281669) (lf 927825091356721168) (lf 15369281669) (lf 15369281669)) (node (lf 128106595147913) (lf 9298059838636526469184) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 1098979474886524984) (lf 66527500509225) (lf 66527500509225)) (lf 3440927)))) (node (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 1116979577059786768) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027415749) (lf 8265096218100487585864) (lf 14027415749) (lf 14027415749)) (node (lf 132506789159081) (lf 6789149506826970382372) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261243017) (lf 3211625) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819193999) (lf 138548666662936) (lf 12819193999) (lf 12819193999)) (node (lf 1728659) (lf 6494001586253917896712) (lf 1728659) (lf 1728659)) (node (lf 13577312605488242360368) (lf 8707691961886615994416) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12013707411) (lf 10939990040) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023577) (lf 1117024657037197340) (lf 66524816023577) (lf 66524816023577)) (node (lf 1007643) (lf 936852085981970444) (lf 1007643) (lf 1007643)) (lf 2039929)) (node (node (lf 1269907) (lf 16107462768) (lf 1269907) (lf 1269907)) (node (lf 869299194305052832) (lf 9298239969427482083368) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7315726437) (lf 792723705108496420) (lf 7315726437) (lf 7315726437)) (lf 3326211))) (node (node (node (lf 4630618117) (lf 3473729) (lf 4630618117) (lf 4630618117)) (node (lf 128105521160359) (lf 16912449552) (lf 128105521160359) (lf 128105521160359)) (node (lf 990906280788394124) (lf 116011094360078) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3424627) (lf 11476885643) (lf 11476885643)) (node (lf 7583834161) (lf 9371954879332323426328) (lf 7583834161) (lf 7583834161)) (node (lf 680007) (lf 1044938476770623496) (lf 680007) (lf 680007)) (node (lf 1990771) (lf 12617924658) (lf 1990771) (lf 1990771))) (node (node (lf 14295408773) (lf 105564055535644) (lf 14295408773) (lf 14295408773)) (node (lf 12685041835) (lf 131951999451166) (lf 12685041835) (lf 12685041835)) (node (lf 8389369941) (lf 828750301896310798) (lf 8389369941) (lf 8389369941)) (lf 1121530463204868280)) (node (node (lf 105014166282391) (lf 1080969474624847936) (lf 105014166282391) (lf 105014166282391)) (node (lf 117111478853765) (lf 138551887888456) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 1098969579281874982) (lf 15906676901) (lf 15906676901)) (lf 3326223))) (node (node (node (lf 2617319431) (lf 3359055) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 1144052852273938448) (lf 1400875) (lf 1400875)) (node (lf 8191291231262545068174) (lf 122609506680912) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574799) (lf 846770199574429734) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 1378164161560985618) (lf 12885426204) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1826967) (lf 792721504743063564) (lf 1826967) (lf 1826967)) (node (lf 68727329300565) (lf 1098992670905106512) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 31337759301641) (lf 864780749256523806) (lf 31337759301641) (lf 31337759301641)) (node (lf 2072765) (lf 9150593953745941037086) (lf 2072765) (lf 2072765)) (node (lf 1826975) (lf 738678309751390228) (lf 1826975) (lf 1826975)) (lf 14020088513050675347548)) (node (node (lf 303139) (lf 1135023667417153620) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 139653010145376) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 1044931881311469616) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3391835) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376584917004) (lf 8855148807692109463576) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 14027448521) (lf 747685508200841224) (lf 14027448521) (lf 14027448521)) (node (lf 17114718415) (lf 8707655929791062081578) (lf 17114718415) (lf 17114718415))) (node (node (lf 44531361898509) (lf 286736) (lf 44531361898509) (lf 44531361898509)) (node (lf 12416491669) (lf 954873077803057180) (lf 12416491669) (lf 12416491669)) (node (lf 14564368585) (lf 90169349013516) (lf 14564368585) (lf 14564368585)) (lf 16980549861)) (node (node (lf 119307817394313) (lf 1116985074618228776) (lf 119307817394313) (lf 119307817394313)) (node (lf 17114325151) (lf 8855301938875533361192) (lf 17114325151) (lf 17114325151)) (node (lf 106994141370981130044981282) (lf 93468420816916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 10847144904496058220550) (lf 1134990677302771728) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107132035209) (lf 8855365002464456196160) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 127555966599272) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178789)))) (node (node (node (node (lf 1335435) (lf 3309875) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 954855485616750608) (lf 57727112224777) (lf 57727112224777)) (node (lf 13624713357) (lf 9150593976835685220424) (lf 13624713357) (lf 13624713357)) (node (lf 8855486620552901755048) (lf 6494019616045590200356) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 900812294652502150) (lf 3178861) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16040583335) (lf 8855301930079440338968) (lf 16040583335) (lf 16040583335)) (node (lf 102762089264516544363790356) (lf 91268592222216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107185) (lf 1044938479454978096) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46731190509587) (lf 878307490654584856) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526441) (lf 1144050653250650140) (lf 12953526441) (lf 12953526441)) (node (lf 2056413) (lf 12617613324) (lf 2056413) (lf 2056413)) (lf 13872496543863466164280)) (node (node (lf 1279072873654468628) (lf 16644595832) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 565315) (lf 113262583201856) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 855774099891798052) (lf 7852630117) (lf 7852630117)) (lf 3178761))) (node (node (node (lf 9463472261) (lf 3178821) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289445) (lf 1008911876090232848) (lf 128104984289445) (lf 128104984289445)) (node (lf 1062970472298741900) (lf 116011228725310) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 8389533805) (lf 936852087592583204) (lf 8389533805) (lf 8389533805))) (node (node (lf 15944059559947) (lf 3277175) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695639569) (lf 927828389891653660) (lf 62125695639569) (lf 62125695639569)) (node (lf 974871) (lf 12617580552) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 1071960077756121144) (lf 16577896691) (lf 16577896691))) (node (node (lf 2080579607) (lf 116561319460892) (lf 2080579607) (lf 2080579607)) (node (lf 12819194011) (lf 7379562407478526738462) (lf 12819194011) (lf 12819194011)) (node (lf 1843421) (lf 846766899428884494) (lf 1843421) (lf 1843421)) (lf 8389615723)) (node (node (lf 8191210140627843104910) (lf 1135012670153392192) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377182341) (lf 131955220676686) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449944167) (lf 828755800662409258) (lf 7449944167) (lf 7449944167)) (lf 3457297))) (node (node (node (lf 10134560903) (lf 3539279) (lf 10134560903) (lf 10134560903)) (node (lf 3288686629) (lf 864774695634042904) (lf 3288686629) (lf 3288686629)) (node (lf 1712209) (lf 1827004) (lf 1712209) (lf 1712209)) (node (lf 13503521126143666995278) (lf 846777896155938854) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9961593097067841052678) (lf 3539325) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 12416606373) (lf 15033171996) (lf 12416606373) (lf 12416606373)) (node (lf 9076798002143725928598) (lf 855771899526365196) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 13724936103172250566740) (lf 1099005865044639848) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330573028832560988180) (lf 1008893184392585246) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 174826644299806) (lf 109962437656616) (lf 174826644299806) (lf 174826644299806)) (node (lf 1585320401457348696) (lf 801728704534691860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436585663037532)) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 48933166948361) (lf 138555109113976) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500755017) (lf 828760198708920370) (lf 66527500755017) (lf 66527500755017)) (lf 3375389))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819243179) (lf 7379454317788934766616) (lf 12819243179) (lf 12819243179)) (node (lf 132506252353743) (lf 828750301493657608) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946257) (lf 101166478721066) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175837705) (lf 105564055535632) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443220133) (lf 1144024264971190300) (lf 16443220133) (lf 16443220133)) (node (lf 16711950553) (lf 6789167508031340363788) (lf 16711950553) (lf 16711950553)) (lf 2023543)) (node (node (lf 7969822190145161576596) (lf 13423370312) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 175926223028272) (lf 7822320299542938452008) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876163) (lf 882808890990297108) (lf 1876163) (lf 1876163)) (lf 1148555360443678942)) (node (node (lf 15503532199) (lf 229392) (lf 15503532199) (lf 15503532199)) (node (lf 8560226109437932765320) (lf 8855392024062220468288) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789404873) (lf 882809991307231294) (lf 132506789404873) (lf 132506789404873)) (lf 3162407))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 131948911755280) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 9150593972437638709312) (lf 7181295691) (lf 7181295691)) (node (lf 132506789388489) (lf 13959954512) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79791760605869320014209028) (lf 3162467) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 16040468647) (lf 105563317338136) (lf 16040468647) (lf 16040468647)) (node (lf 1080987069898670280) (lf 6125057697579801018376) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 1071960076816597034) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389073414974177288) (lf 131954482479120) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675520901268) (lf 1135020364117164060) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 9150593986187708924056) (lf 846773496364531724) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 13798732086666477846630)) (node (node (lf 2080612379) (lf 14227767363) (lf 2080612379) (lf 2080612379)) (node (lf 106115691323553) (lf 9371846801737359360040) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990891) (lf 104463537258516) (lf 1990891) (lf 1990891)) (lf 3162371))) (node (node (node (lf 1089541) (lf 3211583) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 12885426192) (lf 97318121824421) (lf 97318121824421)) (node (lf 14832771213) (lf 9150539936938691559502) (lf 14832771213) (lf 14832771213)) (node (lf 7315742795) (lf 6789194542823244169252) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3342703) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731336846) (lf 7822320290746845429784) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8117540287063797563540) (lf 8560081958509419560968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132506789224625) (lf 8560172052492199690288) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10182981044251920580612) (lf 1116999920173121560) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622809) (lf 8855193846986918133790) (lf 16711622809) (lf 16711622809)) (node (lf 1663131) (lf 129751768203276) (lf 1663131) (lf 1663131)) (lf 136905641238713)) (node (node (lf 34636696838159) (lf 17046683683) (lf 34636696838159) (lf 34636696838159)) (node (lf 1663171) (lf 138551351017536) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 11007164452) (lf 6778560549) (lf 6778560549)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3342661) (lf 11074117765) (lf 11074117765)) (node (lf 128105521225897) (lf 954873077803057168) (lf 128105521225897) (lf 128105521225897)) (node (lf 100948774286038799349235726) (lf 103365099642916) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16175177957) (lf 12617809956) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946263557) (lf 3473785) (lf 1946263557) (lf 1946263557)) (node (lf 16174817457) (lf 864783491727163420) (lf 16174817457) (lf 16174817457)) (node (lf 2023641) (lf 846754804666581004) (lf 2023641) (lf 2023641)) (node (lf 2007157) (lf 1044942878306795588) (lf 2007157) (lf 2007157))) (node (node (lf 10268893331) (lf 139651063988252) (lf 10268893331) (lf 10268893331)) (node (lf 1126004373065187498) (lf 9298023791147809767454) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794719) (lf 882808890587643918) (lf 794719) (lf 794719)) (lf 2072827)) (node (node (lf 123708011454623) (lf 1080973874818842696) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893181639) (lf 131955623329876) (lf 13893181639) (lf 13893181639)) (node (lf 16577798375) (lf 1062942981286101034) (lf 16577798375) (lf 16577798375)) (lf 3195157))) (node (node (node (lf 13356032135) (lf 3424597) (lf 13356032135) (lf 13356032135)) (node (lf 7315218445) (lf 1134990677302804504) (lf 7315218445) (lf 7315218445)) (node (lf 53331750412305) (lf 76974940848136) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735759) (lf 1044938478783889446) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671480967) (lf 3473791) (lf 10671480967) (lf 10671480967)) (node (lf 16443220147) (lf 900825483422728220) (lf 16443220147) (lf 16443220147)) (node (lf 6510288969) (lf 10738565132) (lf 6510288969) (lf 6510288969)) (node (lf 139104933028069) (lf 15973449838) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 101715631349911) (lf 13087604776) (lf 101715631349911) (lf 101715631349911)) (node (lf 17114341567) (lf 136350717116456) (lf 17114341567) (lf 17114341567)) (node (lf 8302034753247350751392) (lf 1071944682177413140) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054572732)) (node (node (lf 10773348921001831055364) (lf 10200743952) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99135754527523827993837576) (lf 8265042170506912530496) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642313) (lf 11946688562) (lf 66528037642313) (lf 66528037642313)) (lf 3522845)))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 1204357) (lf 1204357)) (node (lf 31338833174537) (lf 10603446288) (lf 31338833174537) (lf 31338833174537)) (node (lf 1925323) (lf 9298276011418640646208) (lf 1925323) (lf 1925323)) (node (lf 128108474212521) (lf 15973220462) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 92919001325701) (lf 3309923) (lf 92919001325701) (lf 92919001325701)) (node (lf 12819194023) (lf 123155503644696) (lf 12819194023) (lf 12819194023)) (node (lf 1745107) (lf 7231862342004387381256) (lf 1745107) (lf 1745107)) (node (lf 13577312605488510992464) (lf 129753781469226) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 107212584484888) (lf 1543675923) (lf 1543675923)) (node (lf 1515577) (lf 1117009263874179100) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 846777894411108364) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 10671579283) (lf 15033172035) (lf 10671579283) (lf 10671579283)) (node (lf 7121298999747529801888) (lf 9150539916047970631720) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1597603) (lf 130851816718356) (lf 1597603) (lf 1597603)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3375425) (lf 4630585349) (lf 4630585349)) (node (lf 101716705222823) (lf 15033171984) (lf 101716705222823) (lf 101716705222823)) (node (lf 15906414733) (lf 9372081019704308629600) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 96768029491236) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476770955) (lf 3457393) (lf 11476770955) (lf 11476770955)) (node (lf 3288670225) (lf 8855364980474223640600) (lf 3288670225) (lf 3288670225)) (node (lf 729159) (lf 101164197019656) (lf 729159) (lf 729159)) (node (lf 1085498367919390896) (lf 127555160834096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10268876933) (lf 107213658325020) (lf 10268876933) (lf 10268876933)) (node (lf 1116998273120665752) (lf 113260301500446) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 6510321749) (lf 738678309348737038) (lf 6510321749) (lf 6510321749)) (lf 1121531563521802424)) (node (node (lf 10551960982613777367054) (lf 954868685058244672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940565910645915652) (lf 123158724870216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 828753601639153702) (lf 15638241445) (lf 15638241445)) (lf 3211535))) (node (node (node (lf 13221798021) (lf 3490121) (lf 13221798021) (lf 13221798021)) (node (lf 8560081976655523119240) (lf 1135039055815114768) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 131405666967751) (lf 116011094638640) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 8781713118765142343716) (lf 1957999) (lf 1957999))) (node (node (lf 17043571204107) (lf 3219847) (lf 17043571204107) (lf 17043571204107)) (node (lf 168228701880338) (lf 1080956277062172700) (lf 168228701880338) (lf 168228701880338)) (node (lf 1728663) (lf 81373255860236) (lf 1728663) (lf 1728663)) (node (lf 68727597867109) (lf 1044949475376562256) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10671546503) (lf 10603749406) (lf 10671546503) (lf 10671546503)) (node (lf 1126004372394033306) (lf 9150485867354883948574) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1843423) (lf 1071960074937548814) (lf 1843423) (lf 1843423)) (lf 2056435)) (node (node (lf 1008911880453079192) (lf 1008922877850550356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13893165191) (lf 131956428636256) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 828759099197292592) (lf 16040911015) (lf 16040911015)) (lf 3211543))) (node (node (node (lf 22541666164743) (lf 3359063) (lf 22541666164743) (lf 22541666164743)) (node (lf 7315169293) (lf 7379409281792660979736) (lf 7315169293) (lf 7315169293)) (node (lf 62127843385361) (lf 720657313366704136) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943823) (lf 127554489745446) (lf 16040943823) (lf 16040943823))) (node (node (lf 927828394254614662) (lf 139651063988259) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12685090981) (lf 1116998268757737500) (lf 12685090981) (lf 12685090981)) (node (lf 5973286937) (lf 846766899294666764) (lf 5973286937) (lf 5973286937)) (node (lf 16712114405) (lf 134154378182736) (lf 16712114405) (lf 16712114405))) (node (node (lf 119307817394325) (lf 954870334661230632) (lf 119307817394325) (lf 119307817394325)) (node (lf 1564831) (lf 7600923341861002149928) (lf 1564831) (lf 1564831)) (node (lf 843877) (lf 90169885884436) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 1026913085091496068) (lf 954846689523597328) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107132035269) (lf 9371846814931498893376) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 12349341752) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473695)))) (node (node (node (node (lf 1335431) (lf 3244337) (lf 1335431) (lf 1335431)) (node (lf 57727649128485) (lf 1144001175226662928) (lf 57727649128485) (lf 57727649128485)) (node (lf 15906513099) (lf 9150539933640156676168) (lf 15906513099) (lf 15906513099)) (node (lf 136904835670185) (lf 846768000416923684) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 756688309476966532) (lf 3228009) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 16040583339) (lf 139648178307096) (lf 16040583339) (lf 16040583339)) (node (lf 1744981) (lf 6789149491433807593480) (lf 1744981) (lf 1744981)) (node (lf 13577312604388730732592) (lf 101166881374256) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7748434236364146507923) (lf 10201096216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279021593) (lf 1135039055815114780) (lf 66524279021593) (lf 66524279021593)) (node (lf 104576584825608356753915930) (lf 1062952875548573708) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440393785)) (node (node (lf 1269899) (lf 16107044931) (lf 1269899) (lf 1269899)) (node (lf 869299194036617376) (lf 9298275998224501112872) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 7852597349) (lf 801730904363253796) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402121) (lf 17046683664) (lf 128104447402121) (lf 128104447402121)) (node (lf 1062963874826322060) (lf 116009215361044) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624500363) (lf 3277173) (lf 13624500363) (lf 13624500363)) (node (lf 7583703057) (lf 756691601501437980) (lf 7583703057) (lf 7583703057)) (node (lf 778263) (lf 1062952875280138248) (lf 778263) (lf 778263)) (node (lf 8255348851) (lf 882808893406216248) (lf 8255348851) (lf 8255348851))) (node (node (lf 954846693886673028) (lf 109964249595932) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845873323) (lf 136350046027806) (lf 16845873323) (lf 16845873323)) (node (lf 6241820701) (lf 936836692953399310) (lf 6241820701) (lf 6241820701)) (lf 2056315)) (node (node (lf 105014166282383) (lf 1080971125838446656) (lf 105014166282383) (lf 105014166282383)) (node (lf 15369674949) (lf 139651399532616) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 11141382182) (lf 16443547845) (lf 16443547845)) (lf 3375377))) (node (node (node (lf 1543626759) (lf 3440975) (lf 1543626759) (lf 1543626759)) (node (lf 1342130965958639626) (lf 711652306021744664) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 8781650092566125297806) (lf 129756533588076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 846773498109362214) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43432789794827) (lf 3441021) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466515) (lf 13422362652) (lf 1466515) (lf 1466515)) (node (lf 2023623) (lf 801728703997820940) (lf 2023623) (lf 2023623)) (node (lf 13724936103172250681444) (lf 13960183888) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 31337759285257) (lf 864777994370547742) (lf 31337759285257) (lf 31337759285257)) (node (lf 16980123837) (lf 9371954882630858309662) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 747685509006147604) (lf 1843297) (lf 1843297)) (lf 1711436586065756268)) (node (node (lf 319523) (lf 1144030866671910996) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 136355548954736) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 1062946279820984368) (lf 1908841) (lf 1908841)) (lf 3473689))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351139265060618252) (lf 9150296712871999160344) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 15101206735) (lf 765699906710355976) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017742) (lf 96768432144426) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 26939175854089) (lf 1335312) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443187365) (lf 1080973869248479260) (lf 16443187365) (lf 16443187365)) (node (lf 16711885013) (lf 846767998806310924) (lf 16711885013) (lf 16711885013)) (lf 16980549845)) (node (node (lf 119309428072601) (lf 12886237248) (lf 119309428072601) (lf 119309428072601)) (node (lf 1581121) (lf 9150449844055423057960) (lf 1581121) (lf 1581121)) (node (lf 1892581) (lf 846773496901402644) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 10847144904496058220550) (lf 1143997876691730448) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668906121) (lf 9150512907644345892928) (lf 128107668906121) (lf 128107668906121)) (node (lf 108807751488355205487591464) (lf 129754989854828) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3195173)))) (node (node (node (node (lf 1597579) (lf 3326259) (lf 1597579) (lf 1597579)) (node (lf 31339370061833) (lf 1080956277062172688) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906463885) (lf 9298239987019668127816) (lf 15906463885) (lf 15906463885)) (node (lf 9150634525732254580904) (lf 6789167521225479897124) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 900812294652502148) (lf 3195245) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 16040386703) (lf 9150449835259330035736) (lf 16040386703) (lf 16040386703)) (node (lf 102762974726248130400632852) (lf 846770197561163784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 1062952877964492848) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 15944596496389) (lf 900827138058944536) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953526425) (lf 1144052852273938460) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 107761535320076) (lf 1810587) (lf 1810587)) (lf 13872496543863466033208)) (node (node (lf 1279072873654468620) (lf 16912449571) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 581699) (lf 116561118134336) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1044925284241702948) (lf 7315693637) (lf 7315693637)) (lf 3211529))) (node (node (node (lf 10000343173) (lf 3195205) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 1080969471201902608) (lf 101716168319113) (lf 101716168319113)) (node (lf 1695823) (lf 1310803) (lf 1695823) (lf 1695823)) (node (lf 13429788193594314408036) (lf 1044938478649671716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1140957195) (lf 3375481) (lf 1140957195) (lf 1140957195)) (node (lf 62126769446929) (lf 954849988058529820) (lf 62126769446929) (lf 62126769446929)) (node (lf 103367511432038938879508502) (lf 114358336749576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 12617973816) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677910023) (lf 123158389325852) (lf 1677910023) (lf 1677910023)) (node (lf 16845889707) (lf 7600923336363444011038) (lf 16845889707) (lf 16845889707)) (node (lf 16980386013) (lf 846767998940528654) (lf 16980386013) (lf 16980386013)) (lf 8523833451)) (node (node (lf 8191210140627843072142) (lf 1135014321366990912) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8412670170696942895236) (lf 136353267253326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 103365502828586) (lf 7047274535) (lf 7047274535)) (lf 3490065))) (node (node (node (lf 11208302727) (lf 3293521) (lf 11208302727) (lf 11208302727)) (node (lf 3288686605) (lf 900803493189877784) (lf 3288686605) (lf 3288686605)) (node (lf 53331750412361) (lf 14161674320) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735787) (lf 8560118003799113007142) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593097067773902854) (lf 3359103) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12416606357) (lf 16107044892) (lf 12416606357) (lf 12416606357)) (node (lf 6510288981) (lf 936836692819181580) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028083) (lf 15570796648) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330573028832560988168) (lf 1080971123556745246) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 174830805057599) (lf 113260972589096) (lf 174830805057599) (lf 174830805057599)) (node (lf 1585320401457348688) (lf 828750302298963988) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 139105067245805)) (node (node (lf 1368227) (lf 1135039060579942512) (lf 1368227) (lf 1368227)) (node (lf 57729259970569) (lf 139654620758136) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 855781796473192498) (lf 66528037642341) (lf 66528037642341)) (lf 3391773))) (node (node (node (lf 79791760533807327459983364) (lf 3473761) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879669903) (lf 7822176175558769311768) (lf 11879669903) (lf 11879669903)) (node (lf 15101206729) (lf 103364831543304) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 882808892466692138) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 44531361882121) (lf 105557613084688) (lf 44531361882121) (lf 44531361882121)) (node (lf 16443220117) (lf 954876376337989660) (lf 16443220117) (lf 16443220117)) (node (lf 15101272217) (lf 846770197829599244) (lf 15101272217) (lf 15101272217)) (lf 8121147507)) (node (node (lf 7969822186296669536392) (lf 13825761358) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1441187619047669808) (lf 8265042157312772997160) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876131) (lf 936852086518841364) (lf 1876131) (lf 1876131)) (lf 1148555360443547838)) (node (node (lf 1035920284480454790) (lf 105557411463184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8560262138234951729288) (lf 9150539929242110165056) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789404841) (lf 12751994942) (lf 132506789404841) (lf 132506789404841)) (lf 3211559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241189) (lf 136347495137296) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 9150666030031676768320) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388457) (lf 1099005863165591656) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 92919001325703) (lf 3195235) (lf 92919001325703) (lf 92919001325703)) (node (lf 12819243151) (lf 109961363914776) (lf 12819243151) (lf 12819243151)) (node (lf 696403) (lf 6493992579054663139336) (lf 696403) (lf 696403)) (node (lf 62129722695729) (lf 12617859114) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10035389090457605750796) (lf 136352529055760) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1098979476094877844) (lf 1144027563506122780) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 761931) (lf 8707655913298387664908) (lf 761931) (lf 761931)) (lf 16712130803)) (node (node (lf 1946378259) (lf 14228676692) (lf 1946378259) (lf 1946378259)) (node (lf 106115557171377) (lf 8265069178910537269288) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925315) (lf 9002893894868871446548) (lf 1925315) (lf 1925315)) (lf 3187075))) (node (node (node (lf 872488965) (lf 3244351) (lf 872488965) (lf 872488965)) (node (lf 101716168335525) (lf 13422362640) (lf 101716168335525) (lf 101716168335525)) (node (lf 15906513037) (lf 9372062998708729348180) (lf 15906513037) (lf 15906513037)) (node (lf 7315742763) (lf 846773497975144484) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3375473) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176328683662) (lf 8855337958876459368472) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 9003002018649834406036) (lf 96766150443016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367919587536) (lf 107763951239216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10268876947) (lf 1135014318682636312) (lf 10268876947) (lf 10268876947)) (node (lf 136902151184553) (lf 9150341752166807830558) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056347) (lf 134149814779916) (lf 2056347) (lf 2056347)) (lf 136904835801273)) (node (node (lf 10551960965571011592206) (lf 17046986878) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 139650862661696) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 765703206855852070) (lf 15906709733) (lf 15906709733)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 128104984289417) (lf 1117002666804314128) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 116011094556710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980517101) (lf 107763145932836) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 132504104607913) (lf 900812289282998300) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777815) (lf 9002650696090946486284) (lf 1777815) (lf 1777815)) (node (lf 68727597867123) (lf 1062957276816310340) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10671562903) (lf 756694358199435294) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065187482) (lf 9371810767442782191646) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 778319) (lf 936852086116188174) (lf 778319) (lf 778319)) (lf 17114816755)) (node (node (lf 123708011454617) (lf 1135017070347386952) (lf 123708011454617) (lf 123708011454617)) (node (lf 15503794375) (lf 136353669906516) (lf 15503794375) (lf 15503794375)) (node (lf 15638257863) (lf 1098971778305130538) (lf 15638257863) (lf 15638257863)) (lf 3277077))) (node (node (node (lf 7305658333200028598407) (lf 3473749) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288637453) (lf 1143997876691763224) (lf 3288637453) (lf 3288637453)) (node (lf 62127843434513) (lf 720654014831771656) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114734831) (lf 1071960076548161574) (lf 17114734831) (lf 17114734831))) (node (node (lf 113810124955783) (lf 3506559) (lf 113810124955783) (lf 113810124955783)) (node (lf 12013838485) (lf 927847081589604380) (lf 12013838485) (lf 12013838485)) (node (lf 8120967257) (lf 6272631652368769122316) (lf 8120967257) (lf 8120967257)) (node (lf 139104933028053) (lf 16376103028) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101715094462601) (lf 864783498371137576) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953575583) (lf 138549740404776) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714764448) (lf 1098966279941685268) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548160517701820)) (node (node (lf 11342749829) (lf 864774695634010128) (lf 11342749829) (lf 11342749829)) (node (lf 99135754527527676485877768) (lf 8855337980866691924032) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 936849888300892216) (lf 66528037642281) (lf 66528037642281)) (lf 3359007)))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 1335429) (lf 1335429)) (node (lf 57728185999399) (lf 864777994168942608) (lf 57728185999399) (lf 57728185999399)) (node (lf 1663115) (lf 9372062987713613070400) (lf 1663115) (lf 1663115)) (node (lf 136905372803273) (lf 16375873652) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 110511187370117) (lf 3342691) (lf 110511187370117) (lf 110511187370117)) (node (lf 11476983951) (lf 131951596797976) (lf 11476983951) (lf 11476983951)) (node (lf 1728707) (lf 8560027915313891016712) (lf 1728707) (lf 1728707)) (node (lf 13577312605488510992432) (lf 134151828045866) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 3422724115) (lf 3422724115)) (node (lf 35737953443865) (lf 1135023662652096540) (lf 35737953443865) (lf 35737953443865)) (node (lf 1007691) (lf 101164465455116) (lf 1007691) (lf 1007691)) (lf 17114783975)) (node (node (lf 10671579275) (lf 15033983072) (lf 10671579275) (lf 10671579275)) (node (lf 869299194305118384) (lf 9150593959243499175976) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 747687708834709540) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 97318121824393) (lf 16107044880) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611341) (lf 9298276037806919712880) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 846774597486788644) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624254603) (lf 3482023) (lf 13624254603) (lf 13624254603)) (node (lf 7583703081) (lf 8265096191712208519192) (lf 7583703081) (lf 7583703081)) (node (lf 974937) (lf 882808890184990728) (lf 974937) (lf 974937)) (node (lf 1085498367650955440) (lf 130853695766576) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 117108257235077) (lf 1335324) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819341491) (lf 116558836432926) (lf 12819341491) (lf 12819341491)) (node (lf 8389402717) (lf 765699907113009166) (lf 8389402717) (lf 8389402717)) (lf 9187586568371679461560)) (node (node (lf 88521357615247) (lf 954870336271843392) (lf 88521357615247) (lf 88521357615247)) (node (lf 14295834821) (lf 131954818023496) (lf 14295834821) (lf 14295834821)) (node (lf 16443613413) (lf 103365234393126) (lf 16443613413) (lf 16443613413)) (lf 3244303))) (node (node (node (lf 7231862348606289805445) (lf 3539273) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8560118009301034123400) (lf 1144046255204073488) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 131405666967695) (lf 116011631607876) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826572574827) (lf 129753378816036) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 43431850270731) (lf 3375485) (lf 43431850270731) (lf 43431850270731)) (node (lf 168232929878050) (lf 1116985074618007580) (lf 168232929878050) (lf 168232929878050)) (node (lf 1827015) (lf 738678309214519308) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 1062963873886077008) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 711652314142883974) (lf 13087522846) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1581245) (lf 9150512888952648220702) (lf 1581245) (lf 1581245)) (node (lf 1827023) (lf 12617629710) (lf 1827023) (lf 1827023)) (lf 2056427)) (node (node (lf 123158188531870) (lf 1080980471888609364) (lf 123158188531870) (lf 123158188531870)) (node (lf 15503777927) (lf 136354475212896) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 103365905481776) (lf 16577781927) (lf 16577781927)) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3424599) (lf 13745036271621) (lf 13745036271621)) (node (lf 1351106279309082636) (lf 7600770210677578252312) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 62128917192721) (lf 81372987424776) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718439) (lf 6789194546121779052586) (lf 17114718439) (lf 17114718439))) (node (node (lf 9346855575561) (lf 107212584452112) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685090965) (lf 1135012667535654940) (lf 12685090965) (lf 12685090965)) (node (lf 8120901657) (lf 7231862344203410636812) (lf 8120901657) (lf 8120901657)) (node (lf 16712114389) (lf 130857453863016) (lf 16712114389) (lf 16712114389))) (node (node (lf 119307280490633) (lf 1080971124227833896) (lf 119307280490633) (lf 119307280490633)) (node (lf 2089151) (lf 7822284270745919422504) (lf 2089151) (lf 2089151)) (node (lf 876645) (lf 846767999343181844) (lf 876645) (lf 876645)) (lf 69827243663423)) (node (node (lf 1324080283297005574) (lf 1080947480969019408) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 128106595131529) (lf 7822347334334842257472) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751488355205487820840) (lf 107764757299268) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3490079)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 31338833158153) (lf 11274616848) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027415693) (lf 9371900862525073948744) (lf 14027415693) (lf 14027415693)) (node (lf 9150666052579048063176) (lf 8560036937906308562980) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900803497552822404) (lf 3309929) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040419471) (lf 7379562404179991855128) (lf 16040419471) (lf 16040419471)) (node (lf 64327135043605) (lf 846767998537875464) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 882808892869345328) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 13087473688) (lf 1220629) (lf 1220629)) (node (lf 1405158271937216536) (lf 1144046255204073500) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1810643) (lf 1071960074803331084) (lf 1810643) (lf 1810643)) (lf 66528306077753)) (node (node (lf 1279038238836817932) (lf 16107724912) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 869298094524989600) (lf 9372062974519473537064) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 7047258181) (lf 828752502127525924) (lf 7047258181) (lf 7047258181)) (lf 3514795))) (node (node (node (lf 4630683653) (lf 3522881) (lf 4630683653) (lf 4630683653)) (node (lf 101716705222821) (lf 900825483422728208) (lf 101716705222821) (lf 101716705222821)) (node (lf 1062970472298791052) (lf 122606285127700) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 1941613) (lf 101166076067876) (lf 1941613) (lf 1941613))) (node (node (lf 7453250302387237781643) (lf 3342709) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416572945) (lf 10603446300) (lf 35737416572945) (lf 35737416572945)) (node (lf 974919) (lf 1071960074534895624) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 936852088934760504) (lf 7852679219) (lf 7852679219))) (node (node (lf 1237015) (lf 113262784528412) (lf 1237015) (lf 1237015)) (node (lf 12819259563) (lf 138549069316126) (lf 12819259563) (lf 12819259563)) (node (lf 8389369885) (lf 1098966279539032078) (lf 8389369885) (lf 8389369885)) (lf 8523849851)) (node (node (lf 8191075032088930599054) (lf 1116998271643877440) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14295801989) (lf 116562057658446) (lf 14295801989) (lf 14295801989)) (node (lf 16443547813) (lf 792727003643379754) (lf 16443547813) (lf 16443547813)) (lf 3408145))) (node (node (node (lf 2617368583) (lf 3457359) (lf 2617368583) (lf 2617368583)) (node (lf 1400971) (lf 756688302966538264) (lf 1400971) (lf 1400971)) (node (lf 8781650092566125265038) (lf 130856045215854) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 8560081975002093977638) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789794823) (lf 3473789) (lf 43432789794823) (lf 43432789794823)) (node (lf 1990835) (lf 13825064988) (lf 1990835) (lf 1990835)) (node (lf 1630359) (lf 828750301762093068) (lf 1630359) (lf 1630359)) (node (lf 13724918087124272316500) (lf 1062977068025610344) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10330428896601853558792) (lf 900827138461597726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1564735) (lf 9150666011339979096094) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 765699907515662356) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252)) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 138554572243056) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 1098975076840013872) (lf 66528037642343) (lf 66528037642343)) (lf 3490073))) (node (node (node (lf 40134926016521) (lf 3375457) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139265060569100) (lf 92369177608216) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 16174948559) (lf 792721504474628104) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 846774597889441834) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 548880) (lf 44531361898505) (lf 44531361898505)) (node (lf 16443187349) (lf 1117002666804314140) (lf 16443187349) (lf 16443187349)) (node (lf 14564368537) (lf 91268860657676) (lf 14564368537) (lf 14564368537)) (lf 16443547861)) (node (node (lf 6789122479188201341064) (lf 13087801408) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 35738356228145) (lf 9298023796645367906344) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 96766955749396) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 1324114368157466630) (lf 86863432089616) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8560262142083443769540) (lf 9298086860234290741312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108807751488355205353373736) (lf 130854501482606) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3178809) (lf 1335443) (lf 1335443)) (node (lf 57728186064937) (lf 1116985074618007568) (lf 57728186064937) (lf 57728186064937)) (node (lf 15906513093) (lf 9298276015816687157320) (lf 15906513093) (lf 15906513093)) (node (lf 9150666052579047833768) (lf 846770199440212004) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1138699) (lf 3162479) (lf 1138699) (lf 1138699)) (node (lf 16040583311) (lf 9298023787849274884120) (lf 16040583311) (lf 16040583311)) (node (lf 134704738771141) (lf 846773496096096264) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057856721) (lf 1098981674983522352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 46731190542357) (lf 927848735823216664) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711688377) (lf 92369580261406) (lf 16711688377) (lf 16711688377)) (node (lf 1728715) (lf 114358605185036) (lf 1728715) (lf 1728715)) (lf 13872496543862660726840)) (node (node (lf 10478164980977407000588) (lf 16912769148) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 614467) (lf 123158187999296) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1062939682751217700) (lf 7315693605) (lf 7315693605)) (lf 3227913))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 1116998268757737488) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806735) (lf 1826976) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091627) (lf 1062952877159186468) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1946263563) (lf 3408249) (lf 1946263563) (lf 1946263563)) (node (lf 11216124835161333628944) (lf 1080950779503951900) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1777875) (lf 127552476479496) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 127555697705016) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 131954482479132) (lf 2080563219) (lf 2080563219)) (node (lf 12013887643) (lf 7822284265248361283614) (lf 12013887643) (lf 12013887643)) (node (lf 1810645) (lf 846770197963816974) (lf 1810645) (lf 1810645)) (lf 17114833147)) (node (node (lf 8191210140077751713934) (lf 1144019869408149568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 138552290541646) (lf 5302198343) (lf 5302198343)) (node (lf 7986864231) (lf 882798996190953514) (lf 7986864231) (lf 7986864231)) (lf 3522833))) (node (node (node (lf 13355786375) (lf 3342673) (lf 13355786375) (lf 13355786375)) (node (lf 7315267627) (lf 927825091356753944) (lf 7315267627) (lf 7315267627)) (node (lf 62127843434569) (lf 720652915320127496) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175194347) (lf 101166210285606) (lf 16175194347) (lf 16175194347))) (node (node (lf 10671480971) (lf 3383707) (lf 10671480971) (lf 10671480971)) (node (lf 16443187379) (lf 16643981340) (lf 16443187379) (lf 16443187379)) (node (lf 5973385289) (lf 1044923083876270092) (lf 5973385289) (lf 5973385289)) (node (lf 16712114419) (lf 1071986466303623276) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330573028832560971784) (lf 1144021518340046878) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 174830805049374) (lf 116559507521576) (lf 174830805049374) (lf 174830805049374)) (node (lf 1585320401457315920) (lf 855771900063236116) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 139104664527037)) (node (node (lf 1400995) (lf 1144046259834699888) (lf 1400995) (lf 1400995)) (node (lf 57729796874249) (lf 139654889193596) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454227529) (lf 936846589766008882) (lf 62129454227529) (lf 62129454227529)) (lf 3440925))) (node (node (node (lf 79791760605864921497911300) (lf 3490145) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468651) (lf 8855193843688383250456) (lf 16040468651) (lf 16040468651)) (node (lf 16174948553) (lf 1044923083607834632) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 936852087995236394) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44533509398541) (lf 107215269134352) (lf 44533509398541) (lf 44533509398541)) (node (lf 16443023509) (lf 1008919572671741980) (lf 16443023509) (lf 16443023509)) (node (lf 16711885001) (lf 8707628891700623392780) (lf 16711885001) (lf 16711885001)) (lf 8523817079)) (node (node (lf 7969822190145161576584) (lf 13826023502) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 175926222979120) (lf 8855337967672552390696) (lf 175926222979120) (lf 175926222979120)) (node (lf 1925351) (lf 1044938477575929876) (lf 1925351) (lf 1925351)) (lf 1148555359906676926)) (node (node (lf 1384489) (lf 109955994845200) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 9298113881832055013440) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835915945) (lf 13154648132) (lf 136904835915945) (lf 136904835915945)) (lf 3227943))))))
set_option maxRecDepth 524288 in
private def p31612 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c24e50478a6e13bc3678fca9efb06a47be837c9ef73dec1bd504581e20dea821c1170335410627b8fec90c71274431886911a6220445f88e111b21c643b886790ea540fe2fb88bea07b1bfc7ce503b8a8a139c2978f8aa07322fc38e50378cd640ca81ac3bf10db237c43684bca0671c34387858e8907153424184f90ac520de41c8836a063239442bc8af10ad40be08f86cf1f3540b6288819ca0571cfc3be502980ea0572813c6f50a821d92812c2bd06fd408e08f815aa043139c298855a9f831dcc7e0855aa03f154c1b88ef8894f04c4253501d89d6179438f455789ca11a42ab501b892214a280cc5c90c35405e25b83e6a02b14ec2408562a0270d448004f9580ea05627b9c19b1ee63e52807c553201d4046272846b0ab1403e1b18ef89fa714c47d947e7905a20d446f88810fce21fc7e981a89ebb12347ae500d9f6604ec44181a90fe320e43f8500b8a6213a47d9815b201321ec803c8c30fa5401638587070b1d400e29e90018e8a1d927ffc82d106a237c44087e710fe06a4285855a9eff3dfc0d44f7b9ef623727fec55306da3be27fdc5531ff30db47b84ff78aa20dac0dc85270ef93fd63a487470b1d3fce24887470d853fc62d3861a9fdf15443a583710f053fb6246853f094d3fae24684a69fd30ebc2514fe78b4e192a7f2c48d09453f8e440887e9fc3066c7efcf850fa13dde0c2813b1eee06a2781cf0302b53f761ab837a813b15441b986670f01026e04d800901393f6e29e87648cbb180c32e4fd98fce237c7ebc82d06f51e562e185a70f293f5632686929fa712c42ad4fd18cd619bc2c74fcf8dbe1bb42c74fcd8cce1dea7e5c11f1f1b121c7c64fc98a0605ea7e2c5491f893e562a48f949f8f1bec3984fc58ab621dc46f8f958fce23747ca4fab8a923eaa7cbc5371f2d3ec62a68fb09f37138c2438f9a86f30de443f888110693f0e27f860f0e613f0643b8fbf91be23727dec60f0d613eee07781989f731d147dbc5430c8e1d9a7dac2590b1d3e5e1ac8f969f6713a42ad4fb189ea14e42b34faf8ee6237446f882d06f13eb61ac854b1f5714bc7bc8f9d11a212bc46988790ab53ea61e283fe9f4f234c4684fa590f23bca7d1c869110223643ab4fa19e2a3bca432c8c310c93e7e24384dd093a3c747794f9d8a921cdc7bc877311a2234c4704f9b893a056c7ccc86311a61f427cbc5490e6e3de446888d30fd223847cac1a909761dca7c9c36f0ef93e463a587091f1f15441b2877c9f1b127443288c30fbe066a7c5c7570ab63c5678a88d08cbb1c242a885f90b1e1d2432e877a9f13144c3ab4f878d8a1d5a372c6dd0dca163a3f7c8810fdd3e1646987dc9f0714f42b34f8190fe22044634f7f86f23df63f38f7b91be20b27bcc7370ead3dde0cd8f758fce3dce46f87da9ee3051c77c4f338a9a3cca7b7c3bf07c53db629f83af09493dae18984ef02b91fee03f87fb11961e6a2e8c5d10b9e136a032c1dd0ba201927b4c8c71ecf22043eb4f658fb21fca7b1c5a70c3107c62e081f09ec313640be4f5f8d42169c2e482310c313d7629c84a69eb713fc30a872e83e3074c10181f0875b0e6c1d64f59883614a27abc4010fe5210e43a88429eab1ffc3f94f53883a10bc2944f518792008a1d5c39b092e0eaa45bc5a90c351e5634b861a80cb01940fe47338f2a22da395c72b098a1cca44ac8b911293d3e315864a9e9b06540c980229e970d841a147a7919a1e9a7a4c5430ec93d1e46f88bc8f0b1e140034f4583260d1a3c4c789000d3d0e2d9864a9e7f3cfc15f4f418736168424b83ac903310a420c85288fb3232c40c47998f321f623b5c523086d1d8e3b1851b0ed522d64208787914622d2168c10f0d6e076441d878710320b423ffc8cb0ff51e363c687fe911f15cc3ca888e8c5f18b431785289e7f1fec46588129e7b1ff4404c8cd10113cee08782cc9e732064465881e900f0e8402685b907791f262de81d503e11e4609287910f9110064658806800b07641078401000a0b4221dc4c70e5d10d621d851908693cde3d4883f917220fa79ac1db009a16e40f647f791721fda444c78d111215ca799c53909e215920f9c1d700ae07ca798c8df0fcd3cbe2d887609e5b0c441898a769e570c545424b5780a6100205ac0b50a512d2e35f85a90df12c8e37f871f06fa230446188308c4318845918b4d0bce2d2a593c8c5164b22bc42546218c422c9c2f28b248c4317a42f58b568c3f18842ba861e9e53082c1008c8e9e4f153423a840b08a53c362a78f0c9e4b02b40644f238e9e1d342c74f219dfe06fc0c7c18f004510062de81f487f7100426183fa9e3f14040be417f8a0205fa78ec8790bef234c43145f58bee15b42fa4f1b90ca230c3ef4f198a6206642ac8f178fba3c56469887890b3104422c47978f2e2162789c321026205f225ac4bb096a1dca788c54f078a102c23984529e1f153423c8f0d878a115a785c74b0efd3c262a6847d0a76158a783c29706913c160ae8f038fce237c3e743458ee606063f7888111cd05de0c084c702ed0d0e1a2852706853c062dd86290cb53bfe0a5818d037d3bf62d486169df7190c324858e9df306440dc4ef789aa131404983fc9deb19fc33d8ed69de7151426e852d0ab533be2748556991b02ac057852898c73234018802b18c532366778027191939362ce85a51c99) (ReplayFast.packedGroup 6 0x402232ec5030cb91ee623087b89177151480548b98a8a3ffa459c54b1eed22be29a8fca8fcf15143f348a58aa63c82451c5451e31227e2968f9e913b151480848998a8a4082446c59d0759222e1888f2a910f0824794488583b23cea440c21116ad21d627b8f128357152c0d541ef83aa07ba2afc5450abd0b3e0ec82ce85a7076416942cd83b20b320fbc1d503ed09560eb825487530e6c1d444458a8e111224ec4870939126624384988abb15142ae47738a921dca0d3c54b034d06b62a581ac8eeb15243ba47718a921dc23bcc5490ef1112e2a3844a8893151c22444438a8e110a223c547088d07960e981e48f7b22043de47e391021f8a426c88110991e2e45c878a8f3f22e43cf47c1919a1f023c4c8cd0f1120f6466883c8f8b23343e247f5919a1fd2439c8cd1139204645788108f7722bc3dd46b991861ae225ec8c3097921c646188c08f27234c3c9411191a60442406c8d31019145646f8514905720ac452486f9056226242fc82b10bd21164158844881321d4204485d90ea21723d8c8750f611e8643a87a08e0b228c38248239146208a3e3c8a30f8d211e46588468787232c1e1478591961e12428c8cb113d1eae46587aa8e0b22ec38246b991661ae22b9c88b0ae5211e44285728f9b22342b947c1910e15ca28ac8710a291e4e4398514897b21bc25e440990a210221e1c8470785050e3e6814282231f0408840078f26001a3c5c78b000d43ee2de81f583aa07d22abc5450aad06a62a581a8a1f313a42acc5450ab143de279853f1fd11dde2a48776a0ff1cfc83f4f838aa23e0a7a0c0371e813c2e2a88f0a90b3153c42c43bd87420ef2361c4910d850456249811483db076c0f641fd83ba07f22b4c54d0ad1159e2a685668acb15342b245638a9a158a255c48d0955129624684a48953123425444538a9e114a2b5c54d0ad511562a7845488a3153c22844578a9e115a22cc54f08b11e0e2a887828ef715443bd477f8aa21dfa0dec553037906de2a981b69df3154c77c41b98aa606e20ddc55303751df62a8877c8f0315443c050b589f242d283bc73f20ed3fce3868ff29e1313e47844eff8aa63bfa87ac5d50e5543ce27f860f0e5d06fe2a981bea013069c288844499df13a42a2815d201233ba878c40b086d43be3078728a1db00ec04a43e58bd60f92875c3a70c6e10d285ac54d0a7611f42b242bb85761a4a80ac5371f25212685a88489fa721a446c4fb38a9a40527c9c18503353e2e38487d690ff1cdc29b8756909715147c5465d8e120c9439687310dbe19723ebc5510e963e4a3e9c5451f6621fc43d88811186231c3e990d6894715147e943e5891a01e4277831521d612ec25b815d0faa1f5c45788811096231c1f28721074e1b14251504989de14dc82450d789de0c5403c85eb21ad407e0a3901e8ab715142ad50eb891a13bc18a85eb21d21c7c25c88c5118e22bc440884b0fae0f940ab83a7022e1292874c4ef062a01e42f590e782ba3da438f4f718a9a070c7b850e58dfe1cdc29b90e389c21b3c38e88bf11a3234c4688756a1c322fc38c50df8a9604ec0d450dd88d21a4a86dc6e90e593d1e08b8fea90a73d1c42947438e861d042c750d991862122854d0a90e5520e680481568fcb20e43f250d7a17a057286ac53d0905431e39f90c6a1a70bc417e817a91bb237c2a488dd0ee543462a68f82a18f154433390c69f9b15447e650cf8dfe43367c0871e9f8b3f1425884af0689432e37490c9864a1caa3dcc0770f71129e27b84a6a18f0dcc3bf50c58aa614741b981b88937121c24d50c38aa614f427e81c30acd4226844837ea12b42543e950c18a9a07242b350bf80ee042a7bec54b1ef942f625d871ea1773e1441750b98c5640ca3dcd0850212212446187b8a0df14d483750b7877e0f9a85ac8c311553e3629a8f8ca167076c18150b18e62171c26d50af8e121cb284fc303213e0c123c7c00710ea1e3a855c7452155403629881850a964032253c6f5094d42b609d815aa1570dbc83f50a98d2e1d8a853c07302b942961118c90a147121c08b849ca14321e43eec8d30fba067284fc04903d942761a98df8a1373e143db5099964a1f5284bc8c1212b230c83c4869910221a23dfc8390f7d424e46f8852a1231d141a986e90ec9423e01d80c882bf423c349415782be12c40ab4ff98a9a070c7fc508f9f7e229a846c117211541fe2a8907ea117144c284819aa113056c843d00710613fa62468fe89edb12347b650858bd613ac03b83bf08c20f9a841c0470191420641b837ea0ff199c3bf48ad915e22b283ec4c709b21cb283dc70b0bf21ca21e8c4db0e52183c1e8507990620dfa83bc5510e121df2811c4e32045129e2468541094d41d62a18766a0e721fc440883506fd41c615b837ea0df047c0cd4f7f8a963dfa836c48d094d41ae077819ca0d33de482ac71d20aa2342833cfa7105d0d162a48344a0cb13bc29b8487023e1b3c24e903fa07e1c727d7c5491f5d418e3628764a093121c08f9048a0c304cc0958022a0bf17941f3505d8a821da282dc40b0a51416631b87689f83151429787371f81218e2998862a0af194c6fb505591a622fa829c7e311022362431c7370dfe121c27086cf10c5414629a811f02763e6a80bd0170e310d161a281a8a09f13dc0bd502b8aa240aa826c51b0a3a0d1a825c4872093)) (q (ReplayFast.packedGroup 6 0x43342ad526f833a426c08341a1991a49440644197832e142c0d0526d8a0e1562935c4c5013949a63bf87810e1e3fd2933c4c71fc94996024804d0949498e1ab864d1e1549864568690a13317f433186ae8a1b1fb442b87eb0a9614321f4c4ef0bca01d40ae909907d1143606983bf097a1434222525f89de056a92ec4f10a72159a92dc50f088549660c881caa4af146c28e834888231044011525588ae115426b8525037d3db62798f6ca4a7175438f52518086011c25241bb8b4e09320c7c18d037a06ec0a6818ea49f3fd4926c77d206f40dc3bf524b89d2156a68fceab01f6347a7c7c74b1f1d49268e985f0a48f148c218524586c606441a35243832206ea920c4c709ae0ff291fc87b1e5148f614b81be831b06340a581b8a21714b488547f98ff20ea2805c18d201548ee1b181baa3f703048fd52398be201fc91bc7a1112d48d643c84a2a467148c3bf5107829a441a918c4e109d62a92917c36107253fde37f8ae286d70dac2b384c5098e3fda8b6c5e516550dae28e851b06d645b41b5877ca42318dc90850358a8e40d290bc53b242d437e0c290dea2df0efc8b7522d8dfe2f7a913d227245e48b4738522f84b6099c67e522d84c23412913ce27244e387a915c25b04d23a0a914c2631d39489e12e8cec9e0704ec78190dea2df01d48b752258a12156a911c5c70b8a136a910c67108a93f4e7e98f78a43f1bfc5e5521d8dfe2a5290dc4ef10e2401c38f84bb02b5486609d8b34a42f12042b4521589f2159a909c46f0ab93e4e2988f92a3d314c48f48898a28f435429e84810c8e451c7db52118c9a1aa2907d0072045483618a807302ad482e7c28fa4a413047c45d520781d63c42902c6cf0e39480e27f860f07ed48063678756a3ff1cfc1a883652172404a8fec00b012d3eee09d818509c6047c29a8f99093a21844358f310fca3eec0d351fb817647e61d48007908a001a8fbc045019147d60588022a3e71ba439551f181d611628f7c88f00d6001a88ed11d0be5211e423883aa3db18c47a151eb823e14d425191e990f23e147c951e7a2aa11228f2c34f2399478e8ef8762a14f0c5485351e180ba43b28efc6a10e5547761d28528a3b71b3c81d51d98b6e1be28ebc31b049d4756163838ea3a721bc00351d186ca473e3338f0aa39b0b148e5c361071d47262968558a38f199422851c58baa1a4a8e1c6ff0e394706045809100451806300860d0b1d42e63b385af205642e43bf51bf8c56163a8dec073062a33ba3e6c7cd10860ea28bdc0d322f6111a8ddc259069146e606981a6a36f0b041c751b583da172400481fc8ff321143fc4ea79d4e125c6bb51b38c221caa8d6c77b0efa19341ab91ad089146c60c281a8a35f0f845938718a35b216c3f881aaa2ff45fc0d351ab879a03a479351a989c21b3c7c64f179e2e156a8d3cfe30ab546960a48098a34702a406451a1878a114279dc53f1fda129436283a71e75467e43890d91e75467638386c2a33713640bd51998a0618441958730a217442c24e5197877a16c421b5195837e464e06f80e50045444623b840b222146463a283530ed118963128514a31f22442f7518d87ae0f7465e518b83f2019a8c4c7090ef5461e26184d702f94616305858e9fab032c07a8fd508b1405e86c8871202d460e205845896970c045a5830aa303215c43e517f897211128bec6530892111c25c917b8a22069a8bccfbf21261cdc3298771096e11228bbc05d049545d61d386c51fc945ce26a8458a07f40fc24e47539fa61d4a8b8c44320621dc28b7c13b01a60564895d007225545b626c81b8a2d70efc069916b22553e667cc849ca2d743641f35169a1b20f8a894c4ed0d8a12ac1d383e922520f8a8b3c4b902b945962918438a2c718dc3545161819606fa8afc059012d457639b914d8dfe45328adc6ef06461cb28acc37322af1d2c3be515590ae1fb2851c6c52145454e39b8770a2a312ec38e514f8c2a1caa8a6c6530ee1452e26a8730a293010401d8434a28f148c21b8431228b011c1de5143886202a484151418086032289fc50f0ee144f62898772a277095c1a448cb89e2232a7d1c7370a6e1b3c7d19048a2731cdc89bc6ff0ee144d61a08528a26706440df5131807a025a897c5a91dfa44b62c086f8a2571fac42a88c0a25312e438b815ca24f004c04b51258c6e1a42891c6ff0ee53d1e3628f46a2431d0c3b2511f877e111288ec7c11125446e46f8096a02f1b3c2f29016a23316bc3255117881a14a288ac4fb0ac5444e09d8185034d444633484549e3b14b43678ef31e3a1262887c5310ab6061443b8f31034d3dd67ba81a6a21b1dc425d8158a21717dc43c855aa213126c2fb88790ab11e5e3cb88b0a0bf0efc82f51078296008a882c6ff22071cdc3b951018a4a116278cc4ff0c2a3c641fe50ff91aa1d5a87ec5d50e5d43e62058450a17b0efc224503989c61b3c299849d1f3617dc25d9038a043144422250118ab23c7424e500b82960452804c357037d3ffe3c787cc9f97401c43884ef217a408a7cfc4ef023e41247cccf9902b13cee79d87189eef17f41264f3b896e0f82795c5d504a13ca629890f89e4318541ff8f1989aa1cba382c4150a5115ce38285729e271e243ce4b57878a0fda46fc03d00821292469c05f09b523361da8fe4919714e42b148c38d8a18dc3a948c18a8e) (ReplayFast.packedGroup 6 0x2d7a98ec5e716f5412e270904aa6370c6c160838ca633034c222405980b202522c2c5770b0a1be298bc5b7256d4c5609d91b8982713842758c12a62716bc37c53118e7e1d9a987c3651e1545de8bb8250a61b2ecc03a8a32a6170f1c2e95177a2ee025a984c6ff17b14c1e4c9899700454c16262915696ff287403a8b7ea607076c18053018baa0fea7f4c4f31fd14bfe0f4830a8ed318dc36287689f5313e423c8fa896470d647be84b116454a26158837e9efb1bfc1ac837d1efa20b428988dca3373cc47df81ab0a26448a873c4ef06261c7a649c4ef21cd2b361d1848f09b5051664985eb1599045616a81450229462e262919a80cf052403343c98792462a6bace971d3e125c6ba493985562d82497c9391276008a042c931125e008a041c0830002021238dc71b095e1c8242cc0e310b148a64a5894f0045456e1b692429f3b1bfc1ac8f9c964f3fac96886c5074e1c8459383e0a14f179c2f28a7aa02313bc8534f1d807a4a2235cc52d2021122e12d92288913137478e440989ea456a088c48b02210f0e24486b8873f0e7c204439d873a0f0a7cbc1851f2d4bae2a892eaa5cf0d5497344a18b6a12828f0c22f23c14a2e2e1928aa4fb14ec93e523189de48c297ec4fb215d2236019888c90c71524431510989ba14b488452f1828e4bc2968c4f125a149de27e927686d707141b552fb8a7a4452813c74506a6409a7f9c2d71fe540be29b902ea5f3194c92d87749f8b1cdc1ac8fc4a5ef3f640d5441188ae11541e68410a5eb155c23492f390fa22b434a52f18382403a834c6ff20d14bbe18583010d7e1be2976c1910aa61d142a18528a5d7123c1d185030e12136a974c3690f714b9e3748762a5cb13c429c8fe4a5c713ec714c53b0acd385e1d08c9989ee04c42524c87847207b2443cc871c52221c70b821319314a5694a8e7ea5c312ec0d44cef80e633ba96fc011003a032296ec33b0a5139e67498e7904d239ba749c25b04c63a4a96dc7450a514b661d083a50a86191c21c4e57874a0e8c8e34e29990e329471482051cad480e1d083a324054b5e29690a123914b5611d92b8a4bf0c4c92f484988be42dc42486948ea714cc3a9849ca5a7175435452d18a721292250c4a1077946162ff9184915f138c457475b856a4b3a3aac7550a121d6a967c63b0d214b3627e8f82a597198c32f858ea5932dd45b786cf16ed4b1e1738346a58b0a6c12752c383c2077c1a552c180720792440c1d511014afe7aa81e4a57b0b641a652bb808a4a1295cc5ad256f01140f652a985da4aa295ac6b705a53d967b281e4987f4ad461f42418b5a0904956c03f03d908d611a92aca56b0dd48db52b3848e1a9416452b18d420b22957c5c903f94ab62e492ab80ba07f2873c13b21cd4aa616d83469e0310fc78052a7807a0262952cf5525352f8e2728be2a547014c94052a180a607d294fc681253b16ec2f8529b80ae4a0294bc05703e94a463ff81eea507170c2a785510c561a5c33a52818b8207d287dc05721f549860c28531033147fe398872d0bf23f3a8e4c4dd239146de2a68553039d46060fa85f11e6f21bc4024e5d80b203b2717c4fd0acd342e281873099570c0c2508300991f00cc1d48f37018d274603f89cb908a1e8a373c3bf08ba1112330c4f50a821b9c7f243cb8cc20f2c228496d8a7e102c23b8645076a10c21f7c3ef0b5601041de494189ca11742ac493789ca157a496c4eb0bca467a48fc4630ca6247c3b884af096e15648c08442923f239447388571fc6110c2568558921f3414713826d1d39182e305872e8f730d4494885430f71241e4838e331c2e08346474907920e080c10b8c98920f32ac1028e5c8f731cfc1a88551252e38bc1d2902b099614a48ff87b9067e3aca3dcc73f06a24a5c7178765002215ec3dc81ed05ea46da3dcd2971c5e18dc008801d01921ee2481c2df06851ee639f83511f6e154494b8e2f074a40ac265852903061d9436283a123fe1364262877f20ee10cc22d8d0b244e0b7c1548391204e0bac0c889071e1211d493b82c11336243c481891f125a24ac49b88f10f7224d2481c96d12b2240c4e187b91395247e2778535023e127443587e50332244606188f8921f2444487891f123a23bc3dcc0d30f71241e326925902fa01a44c79261120e27444a0852d09ba030c941526189ce49844e7893f120a47240619280a4c3139c930855ea53322b443e5261a4c221f294bc1df06a207841a150378e7e3eda73bc00f00360322717c3510e7e38bc81b4c9395ea179c5634acd959a17945634c87990e085410582211909321e643821b040e324a708ce771d41321e7088c869cef39141338d1a9c5f150c32487669a1738bc73b82611a1549ee93d8e44a52b38ec1308d12a06f40ac39f9036a4eb4a5493a8cfd04c633b293ac26524e94a5668a8e3f04c23a0a949c00b003204d2948c73f20e94a3e18d91b6a3ff1cfc3bf82cb06a247fc946c38f04fe0d0a8ffc31d061a1cfc1a8902705960d1c1a1904d0322077c3b291ff129e1b144c3891720a224c2945c6971ec54a260b48094a50f00fc942c5b303d9404626e9010a5071564940c10b24ff1efc441527d88ea158a93dcd1b24f309847435277838e434293ac26d1c3d49ce0618a129e5f32348a046f18a821bc47978fe4a4e3021c0114e1184223842866c4e70bce))) (q (q (ReplayFast.packedGroup 6 0xd640178dfd208e376413d8289050e0a045198dc91c1a34e46da8629019a4a6c79ecf3d04a9411e01782cd17a20d646fe8df906622b846e48185113214c412e90a09efb3df409d8a929e1f00bc7ce802f16ce411c1668359005e0aac1be8b23105a17ac8cd8bb31e1e2efc0698a32a08f00bc5b38311005e0b345b3835905560df47be882d106a12c47df8fe317a248948914115832604527cec31116cd239e8cb8432859b239c01782cd26b22f7c7ce91cf17ae2b840c284fd1466030c85a853b176615942368475177e034c1df81070f6a1edc8498f85088a4116283819ca02b02340968176859b239c01782cd17be411480a802f239e2f5c27e837f10661eec85a853b17661594519846d08ea030c08380d3177d411680a802f152604ec1bf8831200e3dac85a930ca02b00bc7ced1cf05662f5a473c8e71b2b00bc5e848e7805e2f7c47382cd1b2a0c347ce87d69b2b0b344738d950fad3e769b8918a9b2b22644418837005e4dc48c5832116ce41c451948e7805e4d6427382cd113221ec4388a930276482480688bb0e962f241ab81170efa131437d871d07c31b147f642cd95c200be1f0802f2696239c7f1937715b64d2c474883711c23e9c7c2873706b2061429b819d06f609ac3ac402f87c200bc5e9802f059a0f846ca81851f3a045c09891a917853e76166901507c20b340178f9d17864d5482283211ec9411636784e10e3a232441b893906fd3e761f082cd005e263c4c584f71f3a1bdc3eb836f231640cc16f82f1205f09641a14f9d9fd614743a587d706de462c7ce92bd24ad365601783e115b500be16684e70a5e4d0c43c8f85005e2b8c4f6c185033a030c51a402f93da47a408b90150a5e27b40c284e7268621e47c2819d23d2045c441883710f621c41bf802f0fae1bec8c5871d06421b3c5af83e9856e28aa017c02f022e139c0a8849507d213dc3eb86fb23161c7419086c509523cd41338d9505b236621f4c885021e0fa24f6c4e7268621e42fb852f13da045c098904b15b127b64f69015861a3d968c587d693db139c9a18883106e0dfc3eb918b06420aac56142cd87c227b47b282cd15193e76262898f131609648198f698dee3fb27b2c9ed0a6e0614273934310f23e140ce82cd018627924f6c3e115b6296457184e7268621ec8038313215a045c273934310f621c43eb84c50df61c7436286cf1fda2b621dac6f7076a12aa3f7d0eb0ea90b366fc83750e260c4c2778ded202a0cb417882d905da047408c81ff1c1e37946d282cd0d9a3d923cbc53b090215921f0caa707c11e4615582b1056628721f4c79110350f861f083e906264d6a1f4c3e1269623a441b88e70fde23847c2835907d249744f6879714c13d76158837a8f2f061429b819d208a06aa1f4c5330d9e3e721f0d217216a0f8492e8a95062604ec5ec8bcb205e1e5a1f0c3e9216a0f8452c8add15b21e5e36789fb02760c4c7b48ad487d306141f090b507d20c4c09d9047178a2eac5158075057a42547b543e987c242d4389879715162a3c4f28a870d9e11b42f283e88f2f14dc85a923108b611d45458a8f13ca2a1c54486cf057a17941df80d324ca1e5c556c36f0df64d2231acf850827030c0ce43e99c0644bc70043e188260f8409d83131e66116c85a934113f60fa456a43e188260c4c2778f3308ea116c27890b50a6e405408b8f5d0d8a061409d831307c218d41f4936b175118d65d78aad1775104e52c8f33216a14dc23a845b0e962a3c48b891313ca2a1c54482bd09d6179406983bf0f2e0dbc32687810df6499436292e526da104c20f86352065499638c88bd117e424c7d384450a1e1d5a928c63b0ea9237e159837e87670ecc46f925124ca013a7eccfd903514de63ec8884a02b42b47ef9014a6ef139c9a153758a66412a9b9c4c90a514dc608b91e8a6df0af406992f6a6db0ed4972536b857a034c1bf882d10623cc44389151034d45a68b4887aa6d3163c3209367881a18d612c8634a68714bc2ad47978d261e5c2244aad82764d0a553c53b1c5d2a8e553846708da2a8a553c9e908be27aa4f7caa7155a11844f753418276116c57a8a0508ea01d49a08b00a2a312c48a8536585664b3a83cc2bd20f10f865178a2707c228a29b1d05303394d8645688d687c30efc2f283e0964f376464182131b490f86275853909e20f8459387df20854d7e2f284eb10e20f8425b901ca6bb0ae41bf535b8dfe0d6439b8faea6b30c4c549531d8bca4c729abc31116c14d5637d87d68de71bcc370858ea6a71b1431b9190a6a31e343d4534f8baa1b1438c4f0f8dfe3efc8cd8f0f0eed1c6e2f3871aa69b3c8c294534b86b244129a4c64d0f01176e2ed8888a39f0dbc8e7534789e23d7223cc4f9078a11e41fc4f5187463d428bac7b502111c863d3879c87c321c486c872122ea0f829a2c5e50d294d0e03a934181a60efc8958f6a9e1f032c3268f0e87d30fa47b483a7267f1b149724f6989de01d42f2815d1ed21c6a99ec5e517c14cee12d8e44a673169c30b533786b22f4a3fdc88100a61fea99ac2ab06fd4cce18585af25dd4cc637986e11fa14cbe1e785d2a65b17440fe532b8b06162c3888acca65315ec2c18616a07f138481f532784724c5a53eca7d00ee27b2649c07319254c961f9861ea6473efc89153218bca3ba2982c365260a159a98fca8b062a) (ReplayFast.packedGroup 6 0x7f403184daa54b4a940f2543184c63722a17cdc904c636927d4cdd919ca099c7d441b7819202ac0db542d8026002c04c542b81e6334a6c4c0130016025201ac03500723622a14d429006a00e46bd54299ad600dc71c542780763c92a12c10f02490fc639383f10c3d508e2d1803503c950862cc81e4a83f080c0f2541d81d64952a0dc3591165506627c8562a05313b48145417838e38ba8d2c17b234a05daa0ac6a10c3d1f1e09287c70759504e08781229cb308141098e58a82332ec1ee8ecaa4c3194c9c64f759e2e12c40c28f7524c1503e7c288790ab95036273910ea4ff49fc083523d9f0e4d1a7c0c3710322455c78584d92479272e3ff87d9254215c416940838b2e0f7404189cb0751155e27385e50aae3e0438c540b86ce0e52756cead0e2e3ac2a04d4091d5a19fc75554098d061a047745407a0621122a02c051004e03bc03f54038b2616f41ef86850be150062cb93fd11014ffe41e87fc99db41849a3490f921e33b29f4c4b109720f9a783c1910e963c1c7f752c785f24b1a9e6c4ed0972054c1f3506d89ee41b246ec73706b206147ec837b097623729c6d0931f7e111a9c5c53327e544fe27783130e39449638587070b1e1b949e650a18c6218b41a44fdb8a061cb27d4cd931f52367a487cfdb121e099c68a4fdb84da09a46824ced9c7e33b44874fa984d6333a5abc73f1fb522c68498f3127151e4e2398b56895b3c4406582bd2249110e45388b121263f8c2ae855f0a0e12b422147798c2a024c7d444b388d64e32220c4b308821e4a223c449088e12dc89f444b88ca45ec43b93e9214106b60d681ab097212ec2888513089640c43bc53fd8ffa20f41d453bf804e164c601c3dd07512f969df8be508da300a9fdc1851fb14fe63849198a7ef0af483992129e07047c78151d9a3b20c129fac5310ab54fce08f88b2896b0d647df8f31096945ee8498f3122f542862ae855f0a0e42829f8c52f0ab9142e81088770a15233637584f511990f2604583c8a7df0d447dc53b789ba4eda609c4e718250f4683d83d09e7713ac79d4fd581ee3f520d0c48d0341405e26f90169f8b14bc7e2450d88c214328cfc4eb233d3e662718f98a12b425421953eda2e61e029f5c6af083e1aa298cc52f1e29452e261914aa0ef0dbc83b5125820e02e4892515586b22f2a285c0d308ca49b42af850b0a0e12b40d591552631428625890a0a7d3142c2ae50a181a6428422353e788ca408225ac1ab035a144c25a493788d624da936c4650aba408443b511b997a0f3488d48c188ca034c272889d077e21dc936909311814f961b78780a7c7118c9b250fd861a43f2468c51311a220ba46ec8dd105948967988fbf0eea1ddc28992e091730d64416883511723efc7f1922509694f86186872e99db09ac6764b7b8e161cc250dca1b00ea2dea9efc6310c954f769ea8ea0a7b71d343a791851e461c2c39753d9874a0e8421c53d78e6e1d629eac2691c892e0650f8075170130867b68c20a7a722b49b252f98eee12dc97c53d18ca619544c88ffea79f103c12b80b6a7133c441459390a7034e249c08be6a71311a49c452ff86364bfa7f6c4f51fd916d62da8430a79b180c3955021a1263cc406981ad035612e481053cb863e0e3a9e4c6cb0da63ffa920c09324814eb619093aca78f035432b8ffea4831404920817ca78b2d2c128468d8c9a1a329e1c0cb0dcd477624791dc8e370c4438d51d9a3b20c029e0ca3708ca2f829dfd3bf146e11bc5f3468d8bca1a32679ce231c9e0994679445d88d6117451c53bf88d611a451e53bd8a5e3de2981c1e126054eee0448f1ea773102c22a4f159e2a1d623e3c7c710814ede2968498a6e7102c9b98458a76b18ec3ac53b38c763b8a9d8c46f08ca2eea9d7c1f900cd4eb60498f1e92db01a40be43cb891a153c2058477079625b282dc54f20b545fe8498f310a26143c8bf53ab876e12928bec0d322f94ea604d861f110d4e9e213841d08a14e964e883a8a74717c49d0c3a9273f20f4449517b81a645ea9cec315219944962058473272210dc3269124a2f745ec25c8448a73718ec9ccc2b50d294e5e4448826a72b1b3c38c53938ce64e46205847323414e3e1b7924ca71b01d4084526d8fda3cc442b887724da11129a6c0770bd60f9a4b6c96d2699406e2c78f2320354e2e069917ea38f102c23b91c6a2d317ec1fd494188ba45a44a0538188d24e0297ac5e525e93c5e2988f1724c14e262318be0a02b0c8480a513b9e9a44ec01153878ca62b9a9c2c11f09394e0e7f584c50ef94e0622e8bf2a6ff098c6de537d8ffe07d29bdc54323214dc628384428943012c250521ba43620c29b5c2b306f54d6e36293598a864d229aac5b907794d2e4158804a1bb179486e51a7a34e20d29a4c647232136d66418da5040a36d208ac12702290ece280812f07654d068218feaa57b20dc46f4b238572179c5914f8386de3e0c262902aa4cb082495152058a6a408c08f8fe0a35307840ef8342a0bb1bd482e519b85520dfa8cbc1311ed944be8978fec80c301840fe512f822e3e4a85dc0430269428642d87f1034d42562d8864aa0e315fc325504790e21c627bec25705453c3e2c4864a9e0b04ec78281a6859b1384902402f805e0b347879047154e3df2825c37b217606727bed3591ef9411e01782b114653c3e78781ff059a)) (q (ReplayFast.packedGroup 6 0x115c2088cdd098604b40bc4777945e50f45e6926f01d61ddc3c9c79308d62eba937ca2f287a2f349d887779eea50f45e68add0a6215744418837145e1ddc1ab8f5c8eef3dd4a1e8bcd15ba14c42ae88830f7e1ddc1928503028e28bc4c98997022a44cc0659193025a05f4034808d290a04223bbc147145e2b747ba943d179a18345ec853117aa226443b8fbf032249bc3bb8357037e032c0759495276251fe158927ea4df50f45e68f7517aa064408a8147145e264c4cb947f17764ec41b681bf0196464c096926f175e3bde9d68ef7290b0adc5b1526f828e2b742988f7503220db40df80cb113221dc84986e70a2249baa3fc64d01d60db492a543d945e3dd43068bd915ba50f40e18b3306b20614a428f31244a06ac32680cb01a651faa42cf750c1a2f641ac882d1eb94d8e158904aa69b06141ac819d0fb63cc47df91b10976440a7bacba1011252322f1d3631ef102260448ba11eea3e1456e85310bc6521285fc2ad217d4c26046817ca2f71bbc8364f7595ba14c443c8a2f113a2ebc2ae87939e224ec22f1cadd030a4bc45994089974228bc0658add25e22ccc04483290a061e4c5eb80c30c1a2f6439b8add1eea045c2f19343221e21dc441813709763efc3df817d0ee201a4326810508d64ec49c88bae8f270d841a8838f04fa495c84845e389ca1374a4340e381860412044cba117aa51445178add25e22ccc27380cb281a14c42ad887b063a436425c836116c6178c1a78089175e11ac9a64089822a2b7429884e70c1a156c44187bf10f621c4065940d026e4c244c9899707a6140407187190f2645ec0be8089011e44ea8bdc6c515ba50340a0813f09ce045c098917b0da22f123c9c6c50a361d14836948b17ad038e06585d50446087c084845b27620f1407480e30f260ffc02093068bc72d8c5178add25e22ccc273860d01965034298855b10f621c418e8141027e04dc98483611326265c38f91510bc617ac3628baf0a0245ec08b817d0112023ca488bd70d9e2f141a7811520da146c89d5491932e264c1b0874506a2045489d517b975e2b74298855b10f217dc4ca89911eea47ec87b849b178942f687b8bae8c1b45ec30692f1174118368bd814715ba52445e68a2f03220dc48ac81bf1e161c24065864d17aa226443b90930c1a2ebc23580eb217a2eea77bcadd0a62030c93f460d95ba52445e6917b22b21c245ea949d0c1a52645b1460da2f645640a38371032206fc785829d1326265c049874b271e0a2c306824d0b723bdaa4ec2b1145d526e31a8878a93322641889072a90f521c5e2527fa4fe1572a4bc37f02120c344b6549581862b72a49c0cb01e23f740df5491a18a45eaa45c6cf17894fd693e8bbaa2f74fd45e68993132e45ec5eb90b986de0d4c85c517b96664fd45e684fd22f549be56e82b1018649ba8bdc74b22f62eec1b7948aa2f745ec22d948f8a76158a8bdcadd0a6e28bc3a5818506de1dfc326917b0fb6104aa46cbcd154f071c553548b8ce61dfa9fad3f50fad52269bb88791f0a2b742988412a90f3db45d753f596661c245ea84e715ba14c40c293f510f23e14a42c413145d520e07d837ea903032c081547fa8922eeaa3ec7bd106933be1868cef17420c9c5b1547b89fe0ffaa3cc2e90685300e2cb8c02a8ef06443a5837106910fae26784c309ae1324911824707d6186aa3ac2450c3551ce0fa8f370bdd3c160c280d31e091dde37f877698c700b463152f3857a484c23792f28f070dcc07587830a46149c22c84d7037d40f629986cf20793dee39b8f7b224520e641c855aa8e3094412781e703f244ea15dc5e7057546ce19191b286f30de4251546f81de0562a36d0f7090951ae08b9346a0070d4c8014f899f120672a34c1e103be0d320bcc03b02f1519e0178a0ca8cb1e44a31d46316e60ad450c5463855a0abc51e407d908a1e8c03e5461840e4a9270dc2651c3541c62ba90708b0b161488c522b86b2061439b8faf1f8f12ec7bf4c938bce0c546494ef5877e151c2768487023e14d47cc81590d8a1f3c3ea886d164a1bec85b85d50e513b7e2ea830d1f8d38fe71f8ef51d9a19e47674e3f9da23b643428ede891738fc915848b1ce138fe7138e3f04be387aa2fcebd1c8a080c735545d8192516e2a18c8ca8b33b9c38b8edca8af085c1068e14a8ab119c8bd519d8b1e186479186df05ae467279cc3191e724ad20b2c17502ca136a91dc1c52475501e329940722b9514e37f8556a8a30d3c1b0928ea78b023409681e727894ed629b93b4a89f09f41c652e789f60c7c29e835525ce1ba45529444a34f469c1bd50b996ae14f43a290b8a89b194c7eb4b2386222c8a862c1c3028e4314717544ba22e163aa24c475277144f69c68876917320b445c87e71f7e12bc89e544786da0d1aa22c7650e561cb42e2874282ff0524044817ea8873b8c8a3ce450a3f098c7434437899a124c28f81bf086210dc02391928b6b1204323853d0ece1d8c8a385230b693f5e1ac92251fad5106322858e928313941df8940954b1bb42d3872a94fb07440dc47cd87361f32522c7090f011b6e2d086da943729f450d807900e6291253eca7d154950fe1ec83a8a87b13f42b548b5867e3d4a36dc497075622d436d543b892e0eac45a86d6a87319ec21f8470a86f131c03154358afe186aa19ccd91bea09946de406380ca) (q (ReplayFast.packedGroup 6 0x28bc1a98bd71147030c7c4485b82f220e60e88df88fa305e45478add179a3ca443c8f850a6228bc59987cf830a104a2b5c87f17b10df608b819682a72b740bc8a8f145e054c599813b030a0df42b587cf179a14c4794887710f23cc47c2906b034d1f3e5178179151e44a42b5ca2f02a62ccc1be856b178a05e4547813b0d8a2b7487b8baf09da1f3c0ac8117268e3dbc5e690d9247d1f3e517815316660df42b58bc50d8a43dc56e818502f22a3c09d87cf200e3cc443d91b9034e3ca45dd80cb179a3c9c23a9347079a44c465e456b95ba06140bc8a8f027614d408f84e302b21f3c3e890071e623e142fb887b237206e424d8f29177602e41d38bcd081612ce29d847508650df656e8153166606140bc8a8f02761b14517837d09662f1408f84e302b21f3c3e88f311f0a069c07981b8896728bc362845b0b2a232c5e6437d95ba06140bc8a8f027601d407e80f7175e069c3f48f85037243dc5e241b98a6a047c0cc41538d8a28bc0bc8a8f09662f140a9845b037201a4037807500e601ac07e8baf16c60df45eb86cf17aa0c8c27f8f2086fb2ebc22d837d179a124e29e941886fb05e454784e315ba047c4ca8991246a14d47c285f70332126c0c381890b4247e20dcc15308b612cc5e2837d145e06e45d0849317ae15ac5e6853d038a15a22b5c0eb2761124e22d8179151e138c56e811f0d8a1b3c5ea831f0ad62f342358493175e2f6427f90ae8ad713ec0e2856a89271cdc22d8179151e11ac9d89343175e102c43b887b23423efc803864d221906e60a9845b02f22a3c2598bc509c62b7408f853506fa1b1451781b917ae1b4c36786cb17aa124c5e6846b26862ebc41c8879061a0c3c42d8b6317b21c247ad449395ba05e4547811f0926055c3e8885b290a2f62249c179151e138c56e811f061a4bf45ec885b0fa2124c0ac485b95ba05e454784e3023e14d47c285f71f4e065c24d93d7017243aa249c179151e04f409c84bb0e6e032c56e89950f6e2384881877106ee040c06080bb01d62eec32b93d083730dd40a98add02f22a3c2598bc5023e0df451781b9179a07449d880e101ce102c9768493186a30c401e930683731b148014153945e0df42598bc511462f340a981b917422b740bc8a8f023e032c56e82b10186042484d819683731b140e2885b17ae14f486884c706aa1d9429383670371216e36792e317a9054e4518bcd09662f143628a2f02f22a3c03a8073175e2d8c27c815317420c6c8688bd70d9e453c5ea4153945e05e4547806b00ea228c5e684b3178a138c56e811f0a6a1b144ca899102a642dc3e88f850bee42f424d85a119dd054e5178179151e01d45d7806b00de01a44518bcd09662f142718add023e14d41be80cb132a264425c813902a6442442d886b09360e9c2d084791776111420391f8a21328bc41b87e5290642f60cb8adca16f05e4547807316c601d45d7806915ba047c92f902317aa0c3430a8f5b09aa11f4a3d48a382f22a3c2598bc509c62b7408f837d019628bc4ca89912392442444185a10f7e030c4514cefa3f6061c0cd4ced8f16209c1ad48a3820a228c037807500d6061c0c491f889670df40658ced01d612ca2cac46b217912ce0bc8a8f179a13a43628add145e26544c88bbb27623ca443b887b1106424c86c90070f7e521c08b90f70a7e2ebc03a86e7077e42dc259810502ae056467784070892087c2ca85bb0bde030409c813d23a5521e0bc8a8f15ba4ec4794887b200e43642748f6f8d8a05e454790f70a7e3fb45d78bd500ea33ba77ac0e720c133b636292e5074e0df45178993132e3dbc77a8bbb01c2039c6764f6f8d8a3dbc51750d1838a43423c9c461223d0df6362879306fa46f651792e5074e13c47b78ef527e93dbe56e9347022e05ea2e5c539091a4db4a24905b1e4e172c7914ef58fbe43640bc8a8f21ee2ebc276807508c23dba1bec7930a761e4c5e28a2f237a2f5427d856308b62b740bc8a8f1e122ebc03a847517763bd409b837ca90b1c248ac51bd8f262f1436286cf20062f5a894c0751eeb3c245d74cefa252045c0ab81590e2e4f323c9ca2f02f22a3c5e6879315ba14c47ba8ba106c644cc09b8cef17aa46f4a288b62a87b04dc2638179151e3fac08b815900ea42f2937d0611fd549b62a0852899df2f3409b8a2f0f262b7429886c502f22a3c677907c9eeb05e41ba81d122b53bde0c28fc48c1b414c43f417b8186065a0bccf75293a05ec5e681791eea18345ec8a2f1dee2ccc1ac926d01a611d45dd526d95ba061422d81ab0fda1eec8c1c0c3020d3bde0bd8ff9179905ee3068bd902f2116c7ba8add0a62157443b817b019612d4599855501d6039406f84850c1a2f640bc845b1eea2b74298855d10ee05ec06584b5166628bc0a38115260e04b477b417b82f628ba3bbc6c51e9112c6281832502f9115e37d8fda82f705ec5998411828e0df61b691328353150c9b9417b8c1a2f647ba8add0a6205e422d855d10ee3cc42aa837503460d640c293e70352073c9128bbb026e12c4326837d0822045c0bd84c32305104656e80c31e2d0df67ba8add0a6205e422d855d110620dc1868321290a0df20bccf7506ea18345ec8add1326265ca1e8bcd0a6228bc3bb8b33039e0d640c2926d1f8a2eec5eb8115094e2f1477988771e6212d491281a901961934a4a81370f26) (ReplayFast.packedGroup 6 0x36fc2ce85ef07a650c436b8d90875700dc1d546d798060be401b8d56800b17bc1e994311b2216e479a81ff139636ec36b8c750482321c1148dc31b6e369c2c986870b7a17c46de889105f60b843ff87d91b8e36e435b80048daf272c6dd94311b221b5c6e382fb1b79272ea188d9105da36f236bd4311b22013479a81ff0bde0f4c31b86d71b4e08941158c311b6e370c5ec86870e2e36f42fa82f9112e355c3d0802902aa3e2236bd4311b223cd40ff85ef07a6014c36b8d5700520554040879b111a36e41708dbc911b043c4e546d7a86233446c845efa862364431b85ef18ea1b5c44681ff0476089411b8dc31b4e36ec6978dbf19a201342dc90191b8e1c5c1de853f20da355c7f6815515520f7c6e0842128660b846dc9039821e3ce280cc04d0b720ef424a84a105d2355c6dc802902aa043ca1289cb0f8534be36b94311b22223411d8dc30bde164c6de8c7507ba00b46014cef8e2e17cc449883d0f95300e17c82fb1aae371c60183aa911b50c46c886371e6a36fc4468dc30b5a4ae40f6943300920bec6ab8dc718063d02446d4311b222234668c2f91b7922362f78c752862364479a8dbf07ba00b431b8d57111a50cc66893bf18070bec6978dc6911b3cd46df859d262e371c1d58d2f1b791b5e2f78c752862364431b8c311b6e2f646de86d725723cd46e18dbf05f20bb41ee82211aae36ec0bb815514f51b5ea188d911b7a0be436b47cb805a300a36bc1ff2862364431b8c3117b201146de82fb1b8e166c2f78c751aae00a44468dbf26aa125417082ed1b7236ec08786b702aa04943e187cb13961ccc6d386d7045633ba446d4311b2236f417d8dc7111a34be16882e11b712236a188d911b7a0bec7a08dc68bdf50c46c88637007e09046e18593111a30c46db8bd90d0e36f417d8dc7203207fc114823d1b4e36ec2de87170bde22443ff92971a5d406617d8dc71e6a36fc17082f91b72355c1688f40911b50c46c8803f0c6e321c11c85b70b72371c6df81672866334417082f91119059ea1680c8812b016c0b38094a007081c2de805723013ec611890189f33043c95a4f8981020144697d1a31a5d3e1e6cb82631b753dd69bf8df49edf16f4a39488d9aae36e424b82d11119321e01f8c869e5336f41308d989e433cdc2f94ef58f363b4e3ff88809bab4e842f94dc99c1e382438b8dec99df1c5c6e14cb999ca376412e8dc8986b0f4c04b4c31986209ac1328db69863371412e8dd497b3334c670825f19a12f5e069818501860ac408387b50f6e22c47c2904497ab20c486c9007179b4fa48144bc5a32622925ddc11f20712ebe39a8f8697433cd425447ed82624d1a223c7f111d21fb442b80d30ca6111a5b1c06f23dd2cce0e881cf028e44ca56ec3591ef52a3e1df8461089128be89e91c8932b14c4061947e9327047c24d48bf86b24032433c051027a056242dc6cf22151f563849156868b04ec0c2835906890ede19f913482a7150c84840e181c2116c0a98add02f22a3c1db88bf118e3e9c7f184a3179a216c5eb85370eae144c45787d490b705e45478add076e231c7f184a3179a22fc2fb80e108b6054c97d8bd509de0f943eac8cb17890f9629a9384876f038422d815315ba05e454783b7179a0f945d087d5178a14d408f84e3270a22bc43588650a261e6446a85950eae2f5497d8bd68fab0edc5e680e108b6232a2cac31322a2497a1dbc0e102a62b740bc8a8f145e14c4274846b09462ebc43c8f850bee4e145e285951eda42341db47d190ca144c87f43e581c2116c29d83e48ad70dfc1f3d08702ad039e29e909081c3039c5d080e102a605e45478a2f1e122ebc27680750ad62f14278927d17760efc3e88bd506260f9c8148157022e4b441d383e3164a23148a843e781ce2e840bc8a8f06262ebc1df8a2f00ea13b407087d5200e2c9441883e307ce42141d385d516c64b4497282f702660bfc8cd91768fa315ac5e280e10dde46f22b5ca2f02f22a3c0708f09175e01d4276853b01ce2e840a98add0a6a047c9c28f9910ce21ac43284b9164a1e6446a83e702ae1754186831317aa13ec848873117ae1c242b543e582a628bc0bc8a8f15ba232c2b48bc5038a3eec59941a7a4664fb2073c0e115ba28bc0bc8a8f02a6039c5998fbb178a13c409d83e50fa2069c3f590d9200e056408b92d11eda0e9c5d783e3077e4fd23e8ca2f02f244a454743e582f22a3c2768f74834f038456e8a2f02f22a3c0a98fbb178a14e42788185027646e40d38bbb019611d4788911b1e4d039e070815315ba05e45478a2f038a403c263813721a22f5c29b80e7178a047c7cc8075216a2eba073c0e1038a403c2638363069e3ec45ea853902f22a3c85a8baf07ca4c6c5b140bb81761e1441d83ac81c3216c3e8815302f22a3c56e8bcd0a6213a479488790bee4e145e2853f10f6401c7c28a2f1326265c1a7836301ce045c84583b7287a3b4c899946d01c23bd21dbc1530dde1bd45ea903b17ad039e42d8bcd02f22a3c56e8f2910f2054c29884e90bee4e145e2834f145e26445ea80e70dea2f5c81d85132911039e5178179151e054c56e8bcd0a6213a479488790bee4e145e28f6d175e01d43e8885b06c614fc43d9007287a12ac65c8ed322660edc04b80e728d926463778fec90b705e45478add179a3ca443c8fa71f0a216c56e853102a6))))) (q (q (q (ReplayFast.packedGroup 6 0x7542e0888e872f0c7c1cb4d338a86416a517c4630ca628ba697d0d1098e403a696c137226534a641b902499df0d4c7dc43ff87fe0fec1d88f50964b0efc22f865324b644da463c0eb2221231603a85e508da407446288c7164a3d9c5e647dd81e21f72671c4970335337e09884a899af04c44c841ad88ce06b266ac6ef268d334e7df90930ca6119c97c41ad86b2194c22380d3035933461898bba8f870d643e14863823e218a667c3bf0ca6034c8f391b8999313b47ca4c8181a611841df813b225640a263fc4ed18f701d48b54c79830a22ba32fd1990c220b0c892863f0cbe1aa21cac361072931de6d882191b1d31d638585f90e6131ce7ef815898e30b14a0542a39f6a0a8a633c7411e91317e37491e297b33f7c811489b802e00840a78acc911b515c64b47c3830a138c78143cb8a7e0f2a3dcc351058a48ba2b8c3830f710eae24088ca824b14d49f9405d8b4e1a5c325402990160952002d4311b4a01746ff8bd90756001412f94311bb216e41708f3503fe0bec17c8265190e08ec01485710842317c66b8cdf19c633240928cd48ae338046f38ddf1c0632f46b081258e2e319a014cf35044a08ec2dc8c8705c207fc17d82f90c4e15c46b18e071bc231fc6f48db102aa00a4087859b111a014c44d879b0f8601ec79c8081024a11b4367863c8ae33cd411285b9190e0b840ff82fb05f215c46398cd11aaa36cc6d58dad18cf055481c45718d0a164c0ff85bd0f8e31ec64087170ae2463a3e3c7c728052f6602e800504be18dca198def1b9e16e479a8c8703fe08ec1128c7d1be636bc2de8053084237c4a01937d112121be0aa802901010eae02e800504be50c41d58d991bde373c11b8f348daf16f436b47c98b7617c43e3ced311211b5e2f88f3703e517b633d85c1087e036432d882b0f650176a188df900ba0eae1768da480fb0144016859d07b250fc07b807c80bb50c402e8da4813f075c05380510f09017604f805d1bf20eac17c82fb1c0e37a40168d6302aa059c1708de082cf125c2ce81668757027c0168df90b3a0014132825f05f217b466b8cc902aa0bec1708ce3075633522f6c2f9005a167495c82fb04760b846e68d591bae372c0aa83ab892e059e08787c6813f01746fc800504ca097ca17809f18ee317c96a8c7e813f090417d8e0705f20b846b185ed1bc101766fc800504ca189c12f943107560f4c1ee809f00ba0bb46c98ccf18e2090c01d8166813f0be46c98ccf18e2010c06491a3013e50b469681ff18e617ce02b85bd1e7a07d2168c80904a901761d583dd07a60014132825f28620b446a98c6d1aba33246ac8239007e4c9c04d8099234a359c02e85030e2e35542f7c20f16c915c63ff81ff0f9231ca168d4311b4a0eac1ee83d31bf20014132825f05f60b446eb8c810ae2338a168c3ab07ba0f4c002826504be0b4463d8dcd19ae15c611c803f02cd0b4624b8df905c200dc1d583dd07a6167400282650ae217bc1688cd48bdf1c5c24b80450bda31e411c80990136469402e81491f9213dc36b8daa8bdb125c01b859d05a115c624b80370b3a001412f8dcb05a30b441d643ab9bf2001412f94310756364c17d82f905da375c6ac85f31b990eae2b88df9000a189c0eb942f18ce011498b81ed05f20b8417685750bde30c443780a725562f642de80570756359c01b8c7503ed0eae2ce839b19a600dc1d585ed10761c5c3c2810f1bb5334e6ad8d5d0d6e1c5c2de820f223917bea178df90ae2319c17682e105f24c5c6698c7b0bde3202669d42f1bf215c463382ed05f24c5c66989cb17b1334e2b8942f18ce4c5c6fc82f905c20bb46698d670bde3572669c571285e319c98b8df905f20bb4141886f00a200140538285005a0b842ce839b03ae334c6f18deb1c16043c11186790b764922669d42f1bf20bb417082f90b3a17bc1d58ddb26f220ea633c0051bf250bc13282f905f60bb46648ce30be6335a601c155044629ea2f7c7170bda31b46ad86b70bdd2f666d68d550be636ca437cd371a5234cc2f9c7170bd915c66fc859d000a0994a1881ff0ae200940168037180631cc2de8bd9199e31c46a982431f0e468c69681f3100a21bc2f9871705fa368a5eccc0318e616f40ff859d04ca08dc11c82fb18f62f6464081f30e2e3c82601c1ff0b3a099412f8d9318ee0bec1148c03047a375c6d48dcd0e2e16f479081f28ae337e4002825f2862319c2b885bd19a6364c6d4822704520bec6e68c770bde375a669cc670b7a15c46fc943118e6334c11b82251b5a0bec2f78db299a750c463385bd0b76334a633c1ff1bf21674002826504be50c46978c671aae364c6018da917b2089c17d8dcd19de375a6abcd2f18ce07fc6fc859d1aae33446ea4d57a86234bc6338d2d0506363a697c1ff18ea37e42ce800504be50c40f993a103fe16742f985f10cf234bc6c98da9044e0bec6e687171bad34be6688cd39b1e0a146d04cd1846e08946d6871705f636ca639ccd118e608946384cd1845e08e46c74c758b3a4ff2633c9cb000a099412f943117b2300c11c8ccf1a5a30c601d91a29807364c6698d31007e468a5eccc7118be319c02291a2971b1ffc95049cb87ba00b4a0045ed806e16741d586db2876210c31d8571112e17b236bc20f171917be38b859d005a088c1d4884110861e1c44b86d50c7617d2002cdbd000a) (ReplayFast.packedGroup 6 0x151c1cc80110042007400b852f0e6e4d0c89c887910f6195404288f911d6245c7d38441200e21fc7b5818703121b1c3668b62918315544b684450022005c47c88ed03a2025c4608c8291db10142a98713028e13dc995452b8a82369a222c4451b221cd46d389a3130e476c2024445927614ac4b68191080a25fc4618445135e2574476894292bb131c4ae88ed13a5257644c88791f4e06444de836d12ba06fa4dec6cf10fd26be4bf8405032225b429588c3088a26bc4de89e18e6e476a49dc96d080a24c44c3889910f6401c2a98713265604dc0a3893b122d23b639b8e01207511164e088ed13aa278470b8945159a051c222890a959b27044ea89e1128a3344494495d819625724e3c9c7138525b6498896d159a245c6f08986959b15540a889cd86e206443eb84d914f925b63a58d910a561014273855b10f217dc461896d2092268a4b6c977122e1d2c6c888c30a5610141b8819112fe051c0df80cb12ba1b3c475844511f12576484895988ca26524abc6cf0ea924ee08f925f12ed230e1d2848f25d91dce37f905510fd1ae61b2928d261d10162028db911861dcc49d86b9138124ee3b9899b1f2226aa3b9c7730a7624ec46189769277266c3b984fb12fe505c2b18dab08b6255c49d8a2b1242061409d89d91e12273c66789c292af1dcca0b897f12ae23c406988f1121a005c202801d01da1db43b9899b12fe00442c3858313b23c2433a893f126a025c329807518d5255e47c80110ee6266ca0b80211b5604d427d856308b6005c202801d01da25fc3b687731336161c2c189d90cea245c06984e3023e45bc69586531b6524be2a683a5091e14f496d48c393361dcc4bf80110042007400b89d9260e1ae44d581ad11f106ae0c281aa880b10144c7899b118624ae4ec80e09187266c4618dab12fe161c2c18677290a19d44d586530022070c01081351b1a245c6e089308edf1dbc1bf48c3a5c6266a460cdc7122d1dce202898e8edf483c41846b99f16266a285c3590a15198644187bf0209038e3df80e28c2b0d3c9e5444b9666456a202c8f91336155420286150ee623044d587730aaa185435c81cf0cc2005c00e80ed12fe24ac9f7844b0c9a0ca42328583002e142c2ae83570ede21e44d18fa7058a0a940fe8611118524ae4bf844b0ca60382460cf91039d1dce30a897f0022008400e80170ee6034c9144395858a0e523b9c017003a18540768d388d73005c00e861500220084914461592fe3fec1d2848f25da268c30a8db71355111626e84650aba220c41b88791f4e17dc43b909309321ae43ab8755006e144c287873b0e72167496b94930dce11141e087cc8e070e8429f8fe5175e364230ad2f108ca1554330855d10ee3efc2a98503028e2b3437d87370ee60d5c59980cb08ca0044010801d002e02144ca89768ab3045c4b64405922e266c2028f750022008409a8017012e00744bd8085130e01d408f8c6e880b266c49780e109d225fc232899b0aaa230430a86610ab221e42fb88771f7e07447c883751eea0e9424792ed034626ac66989a30ca613a41cc80110042007400b873722a6247c3818701010a23ac4c3835b080a0f9436993968c2b2304274897f08ca15540088021003a005c3308f750ab221ec80386151b82021230ac4ff07420e8c7fe813702b201a403983fd0c2a2592460c55512fe0044010801d002e03b43308f75039604d446084ff125e255c4958959023e257461b8dbc92af034c69c48c189d211942ac88771e62004401081350aaa072c00b809712ae04ec8dc88c1030a24d24abc9571256256403a811f18d9257e1ab91b092bb257c4bf85870b0619d44e6895c9f0f21e47d393b49eeb0e8427a853f0dde3f927a8c44301c2268c9b289769e93110c9b24f398e6e3c52790c19124753c0e156927e9da7179c76e4e8d862a340a727c97f0b0e160c33a89e10ca63632701c6cf038e383a4b7c5410742380a4b5c96b0bca17ac4b7496b938a179c4b54e1793aa1b3c4f04e0d939e1b3c4ee49c78d9e271a705c46508c62412703c6cf1ba9372e1d08011074a007429d847d1b95380e37a8fe49c031b3c4c34dff87421bd49724deb828e4caa6f3c0d3121534967278d2504c23a326e6c3a100220e9400e8dcc9bc73a1c750825f1dc5378629f8e169bbf13f49954ddba5a20bfc9724dd78aaa07326eac7571f4e43826e6c53b0902372e06484329b8f01d44bd4dc3924e01d44e34dc1823e261a6dfc1fd054d31c60e08c70925f11fc9014661925e24f429b85350cc124be297892e9b7b1c2444d4dbba5be4b626dcc0110042007400b9228925f14c4296892e9b6f051c9754db393b23c244e24d658a7a13ec86049d989f63eca330c3a10cc127363298d648cc3276433089cc925f0e840088021003a005c4978661128536c6187935c9b5f0044010801d002e02126d5c3a10dde4b926d4c1851fc242b26d3c7451b21368e0e6802e9b431bbc66f4d9389ee12926c8c5530322477242dc4e710b5363e29c8e1699bf13dc66f4d679eea36626b1c19d020a35860c191609abb1e2c4134c7f827631fa6adc53d0ac517b631185ec9ab318bc7f34d038a62433425d88ba99f70a4c1c7439786aa0e5a26fc4df0bca4e52675cd0319d6096c67d4d578262413a257d343095e440a461c72b11861aa26aac6531c19354e859909e9a6f)) (q (ReplayFast.packedGroup 6 0x25fe4bf8cf104b633fa4bfc25f04d2339a4bdc311163d25b6438900721ad0cf619e92dc92d7009c07e807e8bdb015c05085ec92bb044c09a455fa632157a4a2cceb128a389412e8e1c928b099c1308e6e92770ad48c148b986b222e236dc0370db524d626c943692531d2c9c7492786e23c1a041c02d01050f0626e83c0924714dc9eb4921810e4eba48ec4e31325245e0e28d2e80bb18ac02e490d80d2318a1f2c4e307c900be3a8802e919b14fc466490b9cae025a484c655278d0f4604b83d0920b15047f44901873647ea477c46722f923b62a7937291d70d4c80048e5954627ba471c77120622a3a125c24b02e20932461c70b0b92342a460c47f1f79221e17d8ba090c738cc1088e1290af14fc9d548559d4e3ac23c1ce2909091c0e65682051c6d02c60ef800b003a02c40c746b98f1a07ba2cacb45167e1b3c5a141a786e619cc07581a6888f2f1c18988de880b19cc0a3837301d61e0c0df84d522010e362318f488367032c0758a2b12b22eda0bcc535018204840cc4097871a268c2028daf12fe06cc1c68097088e25dc77b89ab0e960dbc0bc44b9855652620bcc77f030a226443b8f3109721934333817908c63d4225cc1a31bae00bc48d931511fd111e1c689a3012e25dc2028daf088e12e442b89171776261a25cc405036636bc29b838d012e111c25c818507424b4497281170d8a066c3ef8871200e165448b44b98346368c4d84447931e10141c689a31b9a05e46e6858b0e2615ec6c786f91b964ca44c3897b0d9e215204bcdaf080a0e344d180970366068c389897f0b1600742bd801701da23e40698de10df2261c36788f90022007406480c3198d025e4bf8405036636bc04b8917131e04eca0680d311f10bde2628f8e812f162c1c6857b080a1c4c43183a10df24b44175811705ee0d3c6c786c50366068c4bf8587003a160c00b80ed239a1ae433a809711f2034c07084671aa2194c4d540978b0e160c33a8daf0366005c0d1801d01da06141c6840512fe004422d847d012e111c4808905121613ac2f284410dfe411a223c0d30e0612e422386531b8631aa25cc92309722712381c9c9125212e62758702888f034ca038447097246e2431cf0907424b944c3838d134610140d9838d1b5e25fc70183a125ca218c48e89c713863eec480486387424b944318dcd246238342f2845f110e248409d8c7b1455221e3678927023e1c0c484486380220e849728021026a1c4c4318dcd2652221c49389dd023e17946c5488780220e849728021026a1c4c9948855124604ec08f8f9f1b0e0f746c5486387424b943898dcd139e4ca442ac5e51de11c0e230916e8a170ac456e44f38a7a15a46ad844989fa07221c6cdbb01c20e349748977036611244bf438d89e60e340d981a312fe161c00e8583002e19d438180ed0a1634e46aa8de68a17275c4ef89051c16142a381c0e10b0e160c33a838d12fe1c0c6aa89c08e0725fc1c685870b0619d41a89057135513ce1c685870b0613cc33a899712fe35544d544f39f060e360d9897f071a265c224c93111f20e662338bd6871b25dc0d981a3080a25fc1ba83990aaa139c2248e0b0396157c43b8f3121260e32224d2e913550e662c3858325d219d41a88745036611241cc89db0a7a49dc4a287651bfe24a448586c51f762752224c9d70a7a49dc3b28dff124624fc48286c51f76273a1ccc97f0ca60d44772438d9c1602248be88f886d7179c157869283670e64443897f080a36e427987030366131c0c8892f10aa0dac1b1923b01960e3446090b501c2230c431892908922472461c945126a1126329844890c726ac329844910c6270a460c011004204d4493894313ba274c08f8e4e871b0e841c692e490ab21544bb4887880a36e42798703098e06cc3cb4855880a36e40c8892f10aa13cc44348559b721c0c26c9158836713640c8892f036621548ab8887922e268c4d5831309de0e840088021003a005c0428cd10ee64cfc4c347039b721c0c3a5853b1b21215e18989168e0736e43818855201e25da42ac1c512ed1c0e20287131b72154c99584f109f2064449787030ac2268c2798db9032224bc2c584050e2615ec37c897f10ae21544e1893519a2247242ac45f10a9215e7008eec90ab118442a4449877e44e4472885708922a3c22f88559b9a2412381cffd1b7113ce6dc8553080a1c4c0a384f31bbe0e661cc898e89e736e41cc83711ee2263a220c85511c62c921cccdb907324bc42208703002e0d8c2028583069e4a3c0fe84f28e071554202871312fe160c2bd82c1058a18744b584851c163ba2252cfe505fe12922a3c2e705d212aa279c011002e025c38985830af618744b281ed110d110622086c521ee110420288c3130e1b3c4d14445892e3332220c40509ce25fc22084f3088a243429888ef08ca157c43c8fa70a561c0c493438d869e0e841c684a505d60bdca278342871b495c826827d05be0e32222c40509e60d8c0c8855321ee3db41a78713022e0bac17b82ff068e1d2c99581371262139c25188bb10f626ac18a8871200e1bfc4b281590e320b040348f2a8883245c4c3840509ce24c41e0c11f22150e666dc897712da26ac222852b12da10142a9871312fe23042798deb073221dc9bb889912850e667df86ff0aaa1c4c27385530a8e074461e932b026e21b44d183c109ce) (ReplayFast.packedGroup 6 0x14c48aa87e71c9d395e9b580e09c9f3d745154e43839e37e2044c08900d933b667691229c67116404b4089a5e22cbc044843b8a622f1c21d8898926f102c339917327c910ee43c8f850f9e28aa044cf9117964bc4597843b02a60dd42988089179228ac23793f110f223067c287ce88774bc459781530a6206141628a2b17921cdc2098f850fca21e446d89370eb22eac31b88c087d30c3c99a4355a02212ec9ce406d86aa2a2c03684e90aaa2f2456c8b9d094621dc43c887b110621f47df8fa710e220dc456843b03220db453e84d907d2038471981a71fde2edc32693e29c67038456c8bc91796340e31d892287d313645ce83e916be0b0c04e8b9d17922f2c43f89230d8a18dc1518bc7062644e490f864d25a61c7a1f4c30f07d20dfa21dcad9173a15540e68b2f117e00bc5e58f8b178d0a8e26c84c706461844397415d849e4aa4126406d951613a45e48ad90a5e4d0c43c8f851f4e28ac0368bcb23a2111c070406d80da0644515836109d24d0c43c8fa71f0a14bc4c18ad9130e0d3c39b8e3306360b0406193b51ef2065c07086c5022e0c2c97f830503ce0b5416b919523264b2c21d40d5a76a0382036c4e9268621ec803887110f23e9c7c28ad9130e0dd4597813b201a443c0658e4317960d747c891d1104a2f1c070806d0c763e4c3aa81170d8a0a8a036c13b09d2443c0658981130a2d7c98f90d71a0605745d5811d023201b4788878901aa2eda721cb2f027613a456c910f01964d0c43c8fa71c8603848888bb701a628aa721c737276a2b6271acbab27222eda719cb5f15b20d3c5158073018632ec68d8d899b12423a6c5c4d72265111e209851327690a8e160866f069e38941b08ff325fe3f44151443b9efa441a1aac35515b22a2c2a184a3110620dc5ce835308762f2c81b80e12122111a21dc3530e8a2e742518883106e21ec43885430aaa22fc5978cef01c210ec5e386ff20c644fa21dc1910e8a260c5ce89870a861ba48c886490c86401446f936b0d860c3418783571df62d7c2ff843b14f90d569748e3317962a2c56c8a2b06c6150c84893ef06aa14c425188830f7e03845e3846f0dfe362c18d82c10e8a06441a382d705aa0d24a3485431b4e096406182b5021601a403a94710c022eaa719d2e9179615542a1909127de0d545458ad9039614c40708b2f178e403437f83572636362e98f90cd16bd2f567c0947696c7220c3df8d8a87c73ffc5b1813d1ed502ee81288330f7620c480382bd00ea2f54814815702160f8c2ef8139027a047405d4e2f86ea27320c0c18113a9197e195865e9c5744e4189908111d12f5603a8bd506fd305e8148c16972b14f42b44b9397262e5264ac207192938a629d905a9c4b077c0f08f4a9c434b4470ec4211195386e1468dcc9c2f32ec722821b1db9384e68d8ee31c1b09947434e0b9c863a7c1338d189c07014c2de92389c033cfc87d4deb898613142e94de99d5a3a526f3cea11a2b34547434ddf8b9201826ebcdad054115be2b7865a9b9b3a1c99d8ea088a30e8c1d28451012d372e11f92b89b8f0b547a24dc58cc617ec3574dc3874e4c026e0c31f23e5257e2fe858e90c304ec82883e5061a21841c78f3112bd36f601c8dbb8b4a4a92358c6ad0b861ac26d6c669012e4b2a5ecc18502762f640dc4d1584ba346a4c9c9931b5a36ec12e8d149b773a0c6d6c26b04be33f2684c48d24d933a66dd8ce8831f464c0c74ce99b5a38920dbc03b186206da4bfc97f19d1341e905819c895715042554cf99a1238b2674cd0719d209b470d4ce999d2098c67c4dbb9cf2387412f8e349b730ad40704019803200340644d099cea09846844d1f9a3e32f26d6ce931cdd36761f28a8c9b2f15d4896466f8cde1c3c9f24c779b2e31dc6d64d979b2e37a41018d9c9b2f081c1078d9697272e4c2f28b8296ff23643f1819694ff2dfc53f4db3863a0c6c04d4daf82924eea6d1c74506a644ea361c2d70d85367e29f84f51fc9275629b88dd13aa4d343f48fa704d6248a4eac18513a9363629f906c9b17030c85f40dd81ba1e243d64d878a62104c7ae89950306361a39dc87b10e221e42fb84e5276e0f7438c46258e7618943ac4d8781964022330c661239135560be8d5182ee051c0e74d3989f649f2697c74b0699341e4bf8e2b1ce609846834d2b8a661cdc18986ff21c520d61bd882d106a12be7df8fe3095d33fe15882ab143d33c6561831115bd33ae6668f2d061e2a42673c3212611338627f870921dd334e281832521b50f8e27690d9200e459c1f14ccd96b23cb45b24cc784221fea63dc6dd0d851fee01387fa98df00146708dc504c2367a636c5ad0476186a635c5ad04761862631c543086530de04b924f0ce9276e298940f032d157e31d855e8e8f1d1c3a4903313b52ebe0ee81df0541143628691b897433e148214b4381c211bc5194acd838638ba4f7cfb301c1277e13f8e8693bb07346fc47358a6e1cd428d8f851f4e066c7a3875693b73f443c041bb8b6606ea4ebc2b301c127561ac92e12205274e1b691948c170c8c30549cf82e2026a3afc75f2231082e10590fa9393208c40049c7a73e17c24e2c599040e16f42f849c38b4e1a7c30d49c18b86124424785a7237d26f602880f500fd17b607985ec935f170494d8997a696196a4c9ce9d1a0a0994738497f92fe099c135825d1c41))) (q (q (ReplayFast.packedGroup 6 0x56448e8625061a0ddc1878069074e2da478c8bb507aa0f641ee886d0d2616fc2b94d9d91724daa67fca7d06b204945468ef7152529f653e91eb152929f699b81251565260677986518e6e3e1a052c535014a260446c85130ca1260629a88af014a2a4c54a88d91ef11d5e0c8836d14f919463ab8bd107822a4a052cfe310d23bcc6ce40718fb6152c24387e511b618943f087bb1e62034ca2a91b908ce22c4084917f0ca2050409f8107014a01c44c0409d813a3e2c67f84fd1d4e4b340e18b351462356c22d927d17ae2ef2753ccff013a13f47c58bdb126f27bc15990c5166a28c469c87b7126e11b42338bb127262ef249bc0c3020e2f5c06589371779027e29a8513030e1d6446c88d70fc620440cb827504ee048404f87f3284138ae3708ff299ff38ac04e8f8b06ea14d40e78bcf09ba156c43c88831f0a20dc75381171eca0c341908cff06fd3a9e7c99273032d38d60708bbd27c62f6a715cf8b013a2f3c202809706e6051c3a58115032244cca349195019604b43eb84c504e23e2c67f84c509ba14d42ad88830f7e20dc04e837f061a05f40348a310186040a673c4c504e1222669c88788bc30af407045d99d820ddc75e4271825a339a014c63b090e1f6c3f08f850fca2044456882f11b61a3c1bf87550c4a178410c85d90d9609c413b8889014600a26bcc07508c232f204ecf8b013a2a4269ccf851f4e2ac204ed1cf013a3e2c69c8b351336266485c8bdb2716047c27181850a6a066c3ef9007215a0ddc3ed8f312226032c7c58999133642e449b8d84925f09547ab81e4813b34e404e8d391af20aa44978f8b034e36126e1cc93051631fa6c2c11f0a6a2f6c0708a31177a119c0618ead032e01a403a87df0fc22ec443288ad08fa24746e1939a925f0dc43a5819128d224bc85c4d7986e21d2c08f8f8128ee309416c82e31b0a35dc1bb8d789a733e2c7178a91179e47ac59a4ce59bb20ddc6fe4ccf86ea51946e74c9386e23c2a63fd15906e213648994c2586e206441a644ed830a13b2611c417084a14a260bc1cf23492e5633980971fa12abe03484b095173f743ea4985a0a61d523a9d38b17a1056e27187590ea6236446b86c51ece22b40ad90fd0d1d26069e487568d9b1c5c8e786cc813b02742628fb28d9b1b345e34773861e01cc1bf947d02051b365458aaf06263a7438b86cd1456435491882b106fe20c4438900726b21b148e19151182d1b365458aaf179228ac5e5898513020f8e18984ef0ee61b3436386ff0a6e4a2406182b1105e20c47158f851f4e21c4803819d032e4f5c87381870312047431c85bb07c5261e89c921112451c5e07080bb978e02ec74e8aaf0e2e3fe4597471794560af438b8bcb22aa06b44c1cbb7030a3f5c97b864d0196512238bca2b057a261c4c18b95217228ac5e48c150fc21f9445688db0c761d5438b939b0d1e11b4233864d1c69305629b87ce972b0dbc15e837f105e20c47c28fa710e22e548158f090df640745d54b9595622f225afd34f04a12d261b8844a961b072490a476183221d141b694690a7a369c49486490ec12c26048808b1b452bf60758f2681772f1c54580e1155e3a7405d8a2a956314dc22340bb862626144c080bb1e122eaa557c43b173929c6236844121b2245a05dc46d017529860d181c9005d245e277807520bd238e83388de91770c6c8ea4565822e22ea292c5230a4a0d1a28cc5190a1b148c3b244ed81a60efc23091ac887714342768e9d0a76159448b874506a22e5455e87671456109c21d45659d3a13b42b292e3178d15962868e9d09da485c85a853b260a2cbc8078f21098e032c2b28a2b08ea2f245e5921f0e6e2eac0708ea7176d143674e84ed242e42d4971853b0346143493b874506a22e543b38a2b08b611d42138ce501862c2c5578b0c8a1b2b6474e84ed0a764c140c2921714562f245e587371d3e0382276ce9d00da071c0e28a2b09da1204784850d161229c45a480c300ea0d3c7748d1b186232ea286ce9d09da27645e38e9d038e13b42408f09291e13147c78bab151604ec90f90e916bd13b65588e9d09da14ec8488bc689db3a7451581c70a7601b455884ed14c22c245858b0f161a3e4427d8f091a7244545888af315fa116c39b865301a631fc6408edf11c513b60708e9d038a2cbc5588e9d038e2a2c0c28a2b0a7604ec2768bc71e1234e488a845b17962eac6678bb689db04ec5158f9106ca1d2c3be8f09098a1bec60a927d09da14346124ab195b2038474e81c5165e3a74558921f1d3a28ac0e38a8b19262d7ea288b5e956307140e383650e961df478484c524fa514459792310e2628ac98f809b1436187c65f931d15623c146114ef18b861cc2758c6531d613bb62308ed49dd33b546a780f901ee3a8465d82c701352abe57985e5155d3ac69da93610eb53ab60cb909b02153a9e32988e29d3f14dc9da905308253a760368bc2955f298455e8af318fe2bf2538caaf038a29c2584cb09038a2af274ac53124253a4e06193629d07146c29184328877030c67241b380ea2502044c6ff273901b656c806d011210ec0d94e798642079c7394b33856a49fa0d9c555173a2cbc7fd836d03662cca73ac641288139ce04682489ce314442094e6f8b5a16dc397443b811210ec5ce47e7839e00ba21dc43b0fce3e2c727cbcb1dee2f223f3d077030a) (ReplayFast.packedGroup 6 0x152a084c10900d602743128a9514d20c349158a928c4b0424186806b013a18943e1800313b204240358b3106461d4a312c4e3023e0c3429a8da91671042603583750212152e6b281cd21390426001806b013a04242a586250ea73bcc441883710f23e9c7c285350fa22cdc5348b1f27ae047c18787db06fd189604e800300d61d4c2a5c791167227643124109813a000c035854b02121e6477988791f0a1f44534881f823e05ea3ccc09d000601ac3cc81098f22207c4ec8108903f0d5c1ba81c91bda0b0c67247d19dee22fc549454b8fa201ac2aa854a8fb709ac0cb47918aaa1e423e8c09d146a1e66001806b0ea727643bc8b310ea62a323bcc3591661189699b810996aa30b49c58ab280d701ac31281088edf36b41d291f1012d04260358ff900d6000c04e876f111214d420880cb0ef204245198959177d042677988830f7e21e47d38f8510ee424c20880cb012e045443f89230c6e1e6415881090f9f25644be4109882204540a39193021204b422d914909611e660658097028e14d451488f5232604b42588069011e289c37389410a22338a3bcc4110196025c08a8147145a0ac44c58bb92326030c09684b100d2023c0818bad0f6a1edc23090931f0a40b488f476f918e10440658bd3146a25645e0406b8006276403546d3898e136439440a5898e1d5a035c06b19de000a035c09d00060dd43ab836d029a112c06580eb06ea07440358df9014a183c30892af0d8a026c83e82ed05de36d46b4811f14ed01ae0358a8d13ca15ae4ac8a8880d7136409b84c70ad62f441e0806b241115ae26c8137098e056c36282a30e5e0c3490489390edd01ae36293e08007038400180e700d5027e233809e81bb14442898189030e247c06e406b80d6000c1ba8625039e4272035c00301ce01aa04fc93b0ca64e343da406b813a027c03582bd0f2215ac23784dd0a6a469c1ac8a69023e030c4ed456b8f222a3429a811f28362cc2035c00306ea07443a2835322b63ff40c8836d069203ac26384d904fa025c0358cce813f000c073809d013e15ac51a8a2d1de6220c41b8a0d06b24daa2b5c411019603ac2b58a348c4b1044075809701ca1d141b6819128d2051c1a98325022a1ba46d1812d061600fc258409f8006027404f454b93ca28348f58a2c813f039c04f854b06ea07441b69243019603ac2b5ca2d145e28a22afc63726f5152e4f28535023e506c506406b8e8a51a41a986e90d860c8c035409f8f220dd40c8836d0eae131c09b84d9013e2a52035c34900d61cba04fc74528d22f4c4d5920906a61ba4361830d061e0d243978b6900d709648c24003813a157c035800317be28cc7fc8535166e06141ac8e9280e3428c180402988ea43e2001c0e100d6157c00180291ff20af446e873700e22c7c4a682bd0c76030c69c93b50b7e027c3db88d708da119c4088b2b165a09dc7888217290101c64a6809f08da119c5958779165900a67fc82b311ba2832001c55f00d6027451a8ff900062ce45b482bd134a26a40c2854b0a6a18ec0618d390f9e00a441787b70fc201c4326902510222f0413b821729025122001c09d0a6a2ce42a581850f9e07fc15e81510a6a121c3ed87e11f0a1f94408882f11b640943128319103e208420087f50c76030c3aa827504ee1b4c12a800303c9056e29a856a80d703840358a9300d602745ef8a33023e14d4a0d8b3706da056a1f3c30f00e60f9c812415b89c6047c15e853502f6030c3ef87e11f0a401c43287bb105e24741f29025074e1b14186830f16ce056c0818159019634b20adc0691e324c32035c0e10abe01ac0ad82bd11ba1cdc3cc8a69122a1f4404fc2bd0c76030c69c93b50b7e3a7c3db88a911ae204413b939b0432027a3e8c46d08ce2a1c9038a888f331cdc08f877581862dfc9da415b8a6a279408f941b141a0db408f85352836283439b84fb0c764ed446788d91f7e3d9c2b987710df6056a2b9c64d0ca628a423a941c80d7027451a82bd00d60dec69c882e8ad722bc3e883e480d701ac04e8a950ae62ce2035c1a3057a027429a8a95135226941af811f09c6209c41487f700d61dd4060c30f00e615aa035c7990fca066c0cb8189030e03043c7813d00d605623bac2bd0a6a21ac46d891d07ca168431d80c315621f8440892c104ed027e06186951276027c085455f81c21dd404e855f0a6a28cc5e88ef310f23e1453e87cf166d29f677988830f7e28cc23782bd133e268c084488981d61042084c115028e064420889d3019604b455781088abf29f4070855f19fe0af446e8b3111123bca67fca2d1dee28322afc73719fe0af476f84dd08de157a774c27d1d0d3b7e0a3811506da263c4c591332326032c075812d177212c4233917900d245d267fc7371dbe28b253ec0e117a63bcc43c8d3914691dd604e877514fa2a4c59b91eb17a129f63ba853501c229f467f8a0d14d22cc458f830f27ed29f605286c5064643d429a8cff141a2cc431d92f28f2329f459c477586ea07443ba83230f220b246ec477586ea0294362907d0ead056e08f87370a6a1dd48a984bb20460ddc0ad4edf9f0e3bca45bc72d116e1cc2753c1dd03b6092224ecfd30939238e2d38fb08b7f238c9da4573830a152c04e8535090e047c2718c79024a04ec0cd86c50d961b4c4d489a50fb61f7c3f087e5200e219445688db215a)) (q (ReplayFast.packedGroup 6 0x2cd23b7c51d0e8e000c00f86cd068a2d4c09d835923621fc447489d51856150437a93488a3b14741e841338a821bd46d181331fd51d1e1a283750eae135c2e587470b1715ec2c5876e8e8f0dd43ab814b029a131c1b6801f00061b3422585cb0303037c0c091928a3b007c05b8e2f0a6228c454884a310f2230459a415da8d20574303895e868b038400f83450a3a0f4408480b70a62367459a4735803e2cd477b8bda8e530e8c1d28e328dd7220c41b87bf292d0d161a2851d003e104444480cb17ba28c404f8bbc8ca31d1c92645cb803e266228ec34506de1f5c785870d0006007c38b813109ee007c4cc8f6917290d161a2851d016e007c548801f0b9622fc5ee45cb803e2cd228ec01f152202dc1b7851d1e16193433984a310fa22b400f8e348a3b0dbc1a991a90006007c38b874b20ba38ac337899b1df50d1600f83450006409c38b43d1803e2f721a2c01f016e38bc5ee80e115222f6c32884a2816f2f3c00fc01f13b2007c1a283d1016d12d693e8bbe881349f45eb8bc087cf46ac7a68e2887a314e48bd40b7868a007c05b83cb86ea072492e4345803e02dc0018b2f01c23e2c5159155057a06149b789831795007e00f90270367000c74e401f816e000c1f3801f19ae3a7200fc01f03663a743e8876d068906ce59786ef165e13d4598853114d2128c4a7894b141a21e47c2851d21ee367c1e58b2b074e06cc596401f88123a743758531003e1f0c5ef401f8dde13d42468c3f0e12226c25a907b0b96005400f814f07a219948c48a450a360d5c7f581171166244a375cbd30dde13d461f8709113612d483d898b0b9510261ba81cf165e2ce437784f5091a30fc3848ce1113612d4204907b0136018c39a85ca896b13d437586030e510d163cc84b5266e06147e38344896b12d4546479988121bec1a2cbd117a62a3439b83448e6b076c6da89468b973fd47e6412f825e215a1f3c3e719ae172c1f380b70f321cd43e18a93117e2f7a3e1cef70f9e2a5239aca6901c214c437784f5094621e47c2851d110620dc61f8db1163e10243858707129e252c39a4799816e172c1f387c30f9e1c2437789130f311f3e37784f5094621e47c2912e8f871c241b7866f09ea30fc44d86ef1fe61d2c534853109ea128c43c8f850a3a51a439a45cb87ce172c66b87c3266e06140708a8d02760acc7ec47c38e121bbc4c58799919a1e467f98753972a4f922e5c0b716610f9e05b800307cd15667e791b287cf3e2c5e18e4f165d02de2ac80e7000615647fc8753016e0f9a2b9c0c31a350f9e4ec8dab15261bbc9a3812b0266045c97283af032228cc4cf80e117664c348c989d3057a11b4756910701724f3a05bc9d907ce1d4c39b80b70dde4d1c08b877501c102de6d581910dde4d1c099812b01c223d44e99193220e4d1c08b825706da23d40c88f090b9615cc2078a27145202dc22f80b9032e4f4c3f0475393b22f2451583e70ea603849038737176e119c75847538ea61de623a840b06da03ac6c584528ea70384515873717562edc35ac46d1d610f9e7fc86b513b21d4c6d58191290a154c54a86ef268e045c29c848d09f6269c07083e716d20c8c46687010e5e4f6c2ff86c30e6915660018e9d0ef20dd40e880030ab23a748ad80eb01961e643e780031d3a0dd40e8915b01d6025c07280df0f211e668ad80eb012e039406f88f50f2341844c845599d3a15640a381910262368408a898f131612c43c3c04113a51de60a386ef0262368408a906d09620e8428d80410ee706441b687788ab33a741ba81d1145a2a341ba875722b6156406582b116c2030c3b94779a8d246523a9d48514691cd624688cd0a7e3c8ca2547018e16401479191168dab123428884030e6a14a235ad4851795147628e81832681156626c84088a97114c04b44b5861e2d820d5c62f0c9506068308856818304cc42b409d86b24d3446e80f1030206aa035c5590205000e035800306b2061425a85351d25000e04e854b00060304548806b06b2061425a8535023e3eec09d90df27161fa43f58f850bee401c0bc891d199216841d488410f0e1b5435a87010689030606084b500062cd41a98745013a14f4001819106da0d245488253023e0ac4061817b0fbe1f84432881107ca4d4c13a40c18ea6000c5ed80031522047c04e8481096a01ac29a84950562030c060819716ca1f7c3f282c310ca236c48e93d7074e18dc21a8019217635da3a9c003166a0db404e875301d649f426391328ea712d404e80031522038415e8d848a97000c7fc8b34896b000c51844578cd200a2084c359166901c60388302813b01ac0018535013a1374779887710f23e140848b35146206141ac84b5033a03c48d34109813a000c1ba8a3106da112c06580eb12b22ef204ec003179d01ae04e8bdd0007000c4ec854b000601ac084845706b2061431f85350ea62f4426e8ef3234e28cc43b88790fba12d23a9c8dd056233fa22bc3250a0631d431f853508ae1de44a7894b166e3bcc43c8fa710fe4f5c36286370e563f6c3018707200a4b2c791936688af18fc59b8325166213747d58fc10d8a115a2a5c09d000601ac084854b0c7f1d14374832519a6432c1a990910c0642a43b1851d0c7e1a7c96184512009152e4ec854a8c4b40148ff454b97be2ce429a8bd309ba4d0c43c8f8513d90426035810906ea) (q (ReplayFast.packedGroup 6 0xd1437f87370212007c36684e10a6e1b3c6ea887f11b221a424c8597119e3efc89c88d710221f8c2ea849d02421d7c81e837706221a544f28f2d04ee06540704277868a0274084801f0d9a1b3c43f88cf1f7e44e446b88ad11b21ef437f873709c214dc6ea869522ba179433f8a89150e14ec25641958c9a06541618a890d52195431b85370186104c13b8275031224ba1a2c399068a28ca1ccc09d0fa213841a286cf08120e6451a91cf030a3e3408b853501c20ae450b83210c760acc3aa88d911aa235c4348871115a12641d3871b144e179426f8aad0d1d1c6e27e809308fa461c1fc45e188be4d1215cc2b90e3510261a287dd0732431450643998fa21a544f28345868a1fdc41043458fe217843e88821068a1f7c8e780e1133e268c27e811507322efc33993e509aa136442c827108110d160c2809d16ce0c448e780e10a6a0d14812482197be1fc62f087f10fa11fde15e91cf01c11fc604e86cf06ea298427e8fb301c218ec4c28c148fc313f47d945e18fa21f842f08b37056243143ef47eb89f2180423e91c107fd12ee08f831309751f7e549899d027117863e887e1239e17848e7809d0d9e14d427080e10e3618ec06187550fbe236446b835f0fc621a44088827032e126413b87f7024216940f2471b8622425c38d47e99cea10c225dcf9b097640fa3f0cbdf0fbb1f743e8809d0d9e2ce427e81470386383c8698df88e3b425c38e47dfa09623441bd4139813a0c4c08f853509c242241bf84bb027204f44178831207e3e142fb90071f961b440cb866b02ae0f7448047dd8fa22f7c34a8a948fa3007c08487d10d991f6e084801f0e2e430c8558b508fa313f47d987168d27194c34988a721263efc59247cf87922f12084d02702111f2637f901d257a23223e1c5e51769196e2e0865a8c171bb430547998e9e4d9a3b7c37519d51d7e872809c8eb30be4443474d8cfe3c023a3d49901391cd626689348def0844a01458b8746162a378c74b18491b0e3a686c28dab1c1c63d469599a20272335c535123918d621d8ae8825f13dc09745cb9132027200fc713003d12d639b8537013a0d6488288e11f4e1d6425a826b11b9145e753947081af035c48444378a2e10da2dfc321278916268d4913a89cb08443e444b58a6e4d32001c957000511ee2cc90028353153c0d4440fa3d20272084c10924b91026011808701d24eba1f3c31314d10f4629b88c087973db417e90f686fb3c8c9659368868b18d4417419586da0df20afc43f135d04ae0ca840f203504261d580e10212070c278812b02be28cc59b8bdf035a12d20afc12b1196116c08481c30a7213c483686c502be0f2c1a28408879711f429b809d16722cac37f87370bca13ac6ea415f941a0d1451a412b821204ac5198131013a3db44cf874b057a04c496883a70a7241b437186f70d8a363c5d985e508da467c45586930d2a193431b875326ce40ca095c1091b1e04ac0988f6d09e214e483686f70e96153404e87130cde0dbc77e89290b1246a44bc80c30c761d7c2f281a11a4104ae0848d8f07960dbc47a86508213042409580e102be02747848a93062648b44628bb282bf038404e84f124fa3c24465845b057a0f445438a89152a1794329815f22b90f4615e809d09e249f478488cb08b614e4189837f105a20c47df935f176a45745d4410986ea04ac0e4809d09e23c2493e83d113e629345258a5314920c4c08443d181c2027478484f124fa0644465845b0a7215341e889eb13ea27a432986ff0e6e45741df91710daa23821e8c09d062628d439b85be82130424220412b86ea04ac0e441098a7213c422f935e816f0c4c2f3921b1b6102763cc80b7013a13c47d984e50e8a11ec246801f021204bc7fc83d11332266c0708b3507ce06b45de451da20e1dca084c09d016e13c44b78fb309ca1d1423d8539091a007c4cc8a9117ba038415e810903220db482d8bbd013e032c8998eff029a04ca084c01f166a486408493fa89cb02743a280b709e21bc4337836f239e3c2c339866b0b9630da172c2e305ca4d1a1e5c6f726d904ae1b681910a721d2c6c894690795027604e8191003e2f6c4cd899908f602dc27883751ff20db454883cb17ba1cdc27280e10902231c5de80c10562030c0c0882f0f6e4a24675851d17623db41d7861302560fdc26b91948a3b01d4230810a89cb007c5ed80b7013a26644cd83cb17ba1cdc23d84f1119649f422d8eb117790f2e1b681910a7213c4246854d0e9614a4060840f220e465409584e4813b0f2c00f8b35003e11ec5ed809d17ba02dc278893687970f2c05b44e585aa402a23dc01f14610df6075866908f649521a2c537030a0d647cb87370d8a4d1c08b8f728367194c660409d8a6e02720c0c5371f0a3e9c1be923c816f060400f851d0f32129c05b8735179d060600f8bdd239e0d1205bc51d016e06cc08a84110eda147427b8147187e007c99580e51332060205bc0b70a3a007c00187470ede309c0988a510006007c61385310562469c2728c208edf1e641b881910e9651a428e81470ede44ca3ccc01f00062f1a3a3c0b70a3a051c00f800306ae44cc0658747184e29440988003003e309c4ca846b18411d1e28e8357028e44cc3a381910e9651a43b7c1150a3a13dc20280e5012e06023a3c00300d9147600f8a91003e14743b78747117e) (ReplayFast.packedGroup 6 0x103c1868117039e462a13bc2750b9611e44418837013a027c05b827706fd0f9e1f3809c88f309d404f847901390d361a682750b96220c41b8e56869b0d341a984b504ea172c0c28883106e21e47c28531013e02dc1ba81cf06f6067413586471be912d613a85cb110620dc04f8f5d14190d3604e82750b96220c41b809f016e3d741a6417f839e05fa0abc0e102120c8413a85cb10fa22b404e809f003e2cdc78591570c9a136486e8b2b01263c7c43a811702ad12b613a81092316045c207447989722c7a1f3c4b916d109de1ba81cf069a00bc13b434d86ea073ca334275813e02dc1ba81cf04ea0d3425a909d17a109d613a83e6880b38ac33785431df6464499887990de50f9e05b8a2c87770d4c16f902f0de509d6084809f016e0dd40e7827506a61d1461f837518720f9c85580e1057a373c16480c3202a517466c434d816e027c5984275813a02dc04f8375039e06566ca8b30813f042413a809f013a0644444841106da025c0728195069a1d14a34811506a6368c1a4827d051e39e4256434d832a172c43c8fa70a6202745198737277a48043628d8d14550d164c3809c832b104406588890b96220c3df883710f23e140a3819506420ac46c3806b08ca11ac23c4195832a172c44187bf106e21e47c2814705620dfc6c3830d08ca11ac035850116f1027e13a8109013a051c05b8345061a4d5c4c78a2d13160644444841106da04545dc80cb13a6027c04681e701c20b0c739825103f60a3c3038f23069a0b5c1be4345813a1bfc0a380b7068a0d5c8998191111204544c78a2d1316032c06f8bb913a6030c158837f106220cc43887bb020e040c22d846100d22eb4097850117860ffc2709252868b027437f80b71f5e144c2848e93145909d6084827507760d14202809d095b12e450b440586e610142e588830f7e20dc43c8f850a62051c6c382b108261194235837f03060c340df80cb00d611e62808ba8877728d42e588830f7e20dc43c8f850a62051c6c382b108263d74232846b06fe060c1ab830d037e032c075806b0a02304213ac0b7145a04241f38275068b101404b8147022a1d2c3eb8ce70ee509d605b809d26ae101404b8373028e154c1ba8191022a1d2c3eb94690ee6132c13a82c90ca23e040f58d2f28ee0b641a242758e96101404b8147022a1dcc09684c50822032c1b9819128d20ac406180b7013a0dfc417883110663e1440688710f7601ac083845b077609d469782d928ed09d633386fb04a6096413e8275206618dc35585d50c0a304c38f43bb898a1d2c2a981a1077651dc13e8d04877713141b981910e9651a416c82f10de212a412c83bb206511060c889d287cf02dc5e9406b818601ac0cb4345928a3d4c67443118bd630620b3c03702cd0ade61880a923ee09220d0c53f0341065615b874682f71b14820415790b61c5a084c1090b9621e47c2853102ae2794209818514d1055e4f280b706ea0744084915b019603ac2b54109951a02de05b817b0212055c51583590a6a02740c2819506a612b459182b325ee3f647eb904b0282193c32980bf01b21ebc3d6878d101207bc12a8ea11d820a0413d8e5282f7055c0ca817b11f223d485c417b946a055e0ca8745016e068c29e837506a613cc3b3813d818604e62138d1a8177076c91340b7813a055c186813d095a19dc00f8109017614d409c80b7032a0d4c08a817b12f62834595854901860d5c049894f141a1d141888467165a11e48d583b10b110c4623e853d0a9a344c628945b01923cbc023871a82f712b404e8139016e04f41598693165a13f493e4157827202dc2568677027a02740ca8353003e042405d84e10dfe237c41888710e3e179c58f83211d7904f60ca8139016e04f429e8375161a2caa09ec4ad027202dc04e83e7097503163f080e0816f06548618109003e1b3404e8311068a1b44189811f095a110427080b70566237c844882f106204f47c285f7200e05ec0cb866b02ae03149d24311895a11040ca853d1b4e06441b681950e8a51a404e801f06ea0d4c1a4834704ae0b5c16a869504b20c4466687eb150d1a560ca874506a60d1c16a82d70692094c1599469013a042400f86cd09c21bfc29e871d11be1b144178831101a21c438f85e7232218dc8508275018627a43f589e28d27117c34744ad895a0382220c09d08820c4c25684bb01c11a3e2f286928a9302747498f5d0a264c8c41644bb8f920272220c9e5032a0d4c0c88745095a042400f86cd013a138424386ff0a920ac40708ea106da0d2413f827d035244cc5448137077e12f422043458a6a12ec04e4139832a1d1409c836f0efe19cc04b8353235242e209cc1391ff22ce209cc1950e8a14f42a6837502720dbc3378f830fae1dfc0e484c509961c346d387610322370c63f8d5b0a520a5ca348d2f1df6105c174897e827312b409c82b10566293a09cc345146a2a544d28138895b33bc0ca4345832a042400f87db0d9906561a2819506b2061425a8109179214d47498a32881334dc4024195832a2cdc7fc8109003e1b340ca8a3305621f7a1ccc1fb1bad09de15b8b66832b06541a28ff909fa1cdc29b809d0dfe04241cc830d12f62cbc27086cf04ee21fc6ea811711b217544348499074e490459585e513dd0e663af8b2e84ef1384367849c832b0d14084809d003e1b343af83e7013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d631885b303b6172411586f71e6a1144146858f05ae149482684328107040421692bb1d9607fc01683d90d963b7434587cb0b2e020c70188431cd6225c11385f51d7a51640aa82ff1b05176e2d981db083e109c7658d1b1a2a00b407d86310bb63b9434c82971a9e014405080c70f521e9441f87ab0f963b742e180d9087a0a5461b45db8c62109c68d80fb083e3b2c01684230bb63b7434f8fe70e7e39ac029820924ca200c3d0807f00f60f4c3a2876505fe360c0aa8ebd047e1c9430f473f8c623f9c2e4822b21223d8a37bc6970b8618ac2d981db053a08ac3ca8f11053630da365c02d03fe08ac73580530ccf01fc3cd879d0ffe20f41d4856d03e90eb67508ee3075a196e1358d1a875b3b8c34a8cbb1d42378c3658ed5075a0a4414a8e6b0cb63b744408f370ded196e95c8dcb251e172e2ec8ad2875b32ec3658ed502021a247728623075a3cd40ff865b1dba164c1ef86671122225c3ff885d24ca50e42e5465b83fe04046e5822b1cd6499432d87ff087e204c6a782bf05261762365ccbb08423b2c1d68ee505220a5c14a8e6b1a9e272c07a8edd2572372c94785d914490eb6765859d19760eb476e82210cb350443e5939f0ccd0eb6311867d005a16741cd92b91b9608ac75e8e6b03aa49942e087fd100a223c43987c5107a20ac31e83a9075a196436583db0a663b9c24e82e902aa504c759469599761b647088ea11c8a084c0158427085a3b5476581010b4a0f641d48dcd108a1e8c4de807f1a9e014c34a47398e9a181a399c17103a11b6e3a8823b18da31ac0f68f3507a61c4c37480491d963b9c36d8d828bb71a042ed456b9a3615ac771470d9a363b8c1358ea08db33a849ea8ee28b97172c73546d18d1638020afc15f1a9d1aae65d8ecb282200b42cb89bd246e4a7a32dd2652696196a34ac28f1cd519be13c8e6a8ccf19e494e464f88f639aa306c5b3190d181e1418d4e8bc70f5c1d445db844203ec12e8e87004e0f742cb929f1c06225c73587a1280a172e1478d4e8b470a2c6a740a3814602847748d4e8ad709b4722456593f2295c03a8ac68a931c8c031450984c23912283d38715e112eea088edc8973081473544b593ce2a5c03b8a78895b27e452b8ac919022b1a244c2611a3511e61428e6a881f2bb43678634880b04244f343e7850a517a1f1c6ff0e6e381a1bcc2b50d1d0dde8828ba2833f14d49ba886b10ca1f9446a819f0a2648021afc5370bc50d360028df4868b0d8429242f18076449c06442ed8c62446213bc2091c3109d60018b58832b0384512800302962e6a0bdc60d1829055e7208d1704c23a120a5c18501a624ec3da87b711623e1428384128267000c5d141098212286403c8a36821301d40398b6a816f0e2c6fc409f80062e9204ec0031651007e542800380060544084809d0626007c04f80b706f247ac20783570d9a045c2a081330e7e1bd49c14133813a000c084813b016e172c43d90071ed60c4c441883706fe061429888791f0a067407d88bf146902de099809f016e262c4c784048267000c084813b030a027418980b7266e3dfa04fc09d021202dc001815106ea068c0e6802f030a027c29885cb10f23e142098a3282130424099809d0296000c189837906ae41fc1f34109813a027c00183130b96220c41b837f05620424506409f816e04240018151013e02720a5c0b702122cc2099c0b7000605441ba8109039a02741898ded1bf20bc417782d905da383c6b48de51b4a1adc08f8f9903b2168c40e87d90e661fcc36c94230972256c5aa83e31421042604e80030626054405b801f06ea1d5c09b817b026648240ab86cd0a820422099c36d02f606441ba800302a202dc3ab814b029a04dc263874528d2000c04e84ef0626054405b801f131e04cc366811f21120ac4516417b8006027418981950b96220c41b88df01c2000c04e83130b96220c41b837f05620dd40a880b70eae13643eb8a3302f628d20cac09d016e000c1ba81510eae13643eb8bd3131226345e883e3145905ee04e80030626172c441883706fe0aa443d887110f23e9c43b8fbf0dfe0d142ea90e682af000c0a8801f0d8a1bd41e086cc821302740018313098e04dc2b28fea813f0dd40e681948007000c1a980b7013e0dd47214003816e042404f827706420dd40ab847904ea007c084834d02ae103c08b835f0b9603841ac88791f4e2f7c31d80030eaa05ec38b415786be09dc1a68357095a12241bb8156895b0d7c04f82750b9621e47d380e1166e340c59c448986be09d41f3c5cb110620dc4eb837e86bf02dc084809f04ee0c841ba835f07ce11e63eb81cf09590f9e05b809f069a0d7c1ac809d06ea1f9c5ef435f84ee02dc084809f069a09d42e5887b10e221e47d3809d0a62139c1ba83e70eda1f5c37d8479129a252459b835f165e209c42d800324021224367883f0242167431c87390e32176c1d4447989b20c840e78d5687cf09dc16180b7013e0d341ab837507ce073c67243e784ee0b0c13a85cb10f621c443c8fa710ee3efc04e84e7013e2cdc59c83450dfe494a13bc27704ea11e404e84b9069a0d5c1a991a906b20f9c4b2840484ef09dc1a6847906b209d42e5835710fa22b44418837013a03841f382b31e160dfc3a3864d0ce63e749f18b5c84ef0d340848275013e02dc1ba847906b20f9c85587d704ee) (ReplayFast.packedGroup 6 0x11e2087ce45042a015c000810f19760eb428f8e8709120a147358e45083a0a2c6a785a31dba16f411a93ff03e5168e315869b0b4e170c12392b100ba0fac97484530ce9168613f9278821f391402b8001042a043c73585a11daa147c743848900a600ac2168ecb0b4a0f641d488450f4601fc07b85a28b4339141d6c215084e346c28f9278842b000402b8ee3042a3b740eb85a11a35075e2c9827f1d0e075c31381f51c8a17d40ff93171e6a3b9c765839b050a39ac2de83ac8beb09fc74386270bea32ec1428e6b0b7a0a14735827f1d0e30c46a780a71e7a07ca2fac2851cd617d43e38ed48beb10842f1c9cb1d95085677180570002085468d800100ae168613f8e0c8a3f000413f8056842b3b8c96a8e4503eb09fc28f410f80ae0a14000405780023b9408780570c1a32ec0fa8edd042a39ac10883f31a36028c01389cb25463b2c3fe841f0f4e3b5407e80c687e716ec65d8427085a3b5476594110cfe165c4e387ca842b07d476e8001021e015c3068cbb044a4aec79a8d1b1d9650440518597191e03bc30341f58002043c02b860d197616cc77292d50476346c0f68f35014601247658d83073607d474381d70c520fcc73585c105a21ff4951820d1d7a0bd416d8ee71d66168410a43f380ae043c00085b3047646d20fac057021e000411d92d51a361a843068cbb04fa09e48f68d4f1cd6150c3a290910c7a1d94a0a82f507a63af410686b880af043c77280011c8a015c76e81f51cd60fcc6a7827d1d0e098468d8427085a08d476a8ecb108619fc1eb889713890fce72280571dba07d473582070b32043c772929b0ffa20f411a8d1b00624a9211ac599084e10b476a8ecb0072178a0facee500ae3b747228599021e00040fa8e8704c2346c213842d1daa3b2c01c83d7075220ec428873880af39140878ee500021a842d382351cd6015c74382611a36109c2168ed51d960fc465d83eb048e43e42c8945f1862353c21f8ac887e3169401c820500a60f649fe928080af00040878e45046a39ac3508ee504fa353c02b85f51a36028c018863d018e1ea43d2878d0f564a6c06c81ff28be081421e843f19763b541f992b307e20e2c3c1463d8d42316462d80ef01e632ec76a8df9048e0fcc4e192b301364c940b981630b8a0e2c85845f58002043c13e8d4f1dca109c76a93b9087e2b5a11ac5a70d423b941418fb11a9e0f4c13c8e8704c2029c68d8427085a3b54765843f007216941d4883b0f56172c11a8cba8b97014407b80d88b230b246188381054d043e77280011dc6188c08785cb1d0e075c13282631a36391496a93270472321c76e8ee71e6a15d42c885bb1d960e6c2ec92ab075a39aa2eccecb07363b8c7728edd1dce4aac73585d900ae1bda2e5cee30c46172c11c8241190e09e479a8edd0b2216dc7358ecb0b7609f477381d50736353c02b85d9075b083c75e82f305b60eb46c145d983aa19e42dd862325023dbc3fe88730f821b1c31e45cb9dc6391413694271a35057e2cf862309ca3b2c0af84210cf63b52272c0392549043e7728ee30c46000465d85cb021e3a1c0eb82651a364b5476e85930b7619e42728ecb282211ec01687cd03fe088c98b8ebd1dce0b6c35b8eb289cb4b5476e8f350842089476a8e6b07be1392087ccbb1dc6188c00082791cd6043c76e85930cf2084423d815f1a36009c2ec8d4f01de02843af410f800209e4735805303aa4b542d6823b1a3607b479a802700923b2c6c1839b04fa353c07780a1018e1ea43c6883f0f164a6c7a0810f041a3b9c75982df1d79172e65d8e450b9617d4735465988f6057e210827d02be3b522facee5040a3b8c1318e870056167c2ec92a51a9d176613e80008b973b8c722826303ea3a1a23dccbb0cb23b2a1d6ceb3042b3d0435b884683eb09e4000cea1075a1b2c2e58ed5042a11ec01f85b30bea3b7434581ed03fe08a411e8e6b00023b2c2168d1b1a2a03fc14b8d4f04161ffc40982bf052a1762000c5bd0d16165c1eb85f11122224c3ff883d03ea00041d445f58bea11ee10a85cb1daa1b2c7508e450e8e3b743458e111b9a0a4414b842d1cd6353c76583d708f51d1e36582150c56172c62c8c5b0b4e170c34b8e111b9a017414b841d085e077c19e8745186e1d9478884531dfa0e8c37242158b963b5436583ad1d423b9410a82410d5e1cfe34180e0842b3b947508c5918b639147088dcd085a3b2c01c85a50e7e3b7410a83d707524e7c94f473f885e107419e823518620a922e5c6cb075a3a8420f84271d96346c019873f007e16cc68a824103da3b741148e6b0b963b9414b8d4f014203c43a3820a8b970eb439f86cb0b6600fc0f682291cd607fc2138d1b083e3b2c0198ea10b96353c05080f10ebf4a6c3a3d351018d172e1d6873f0d9616cc01f81ed047a109c7508d1519f60a4c2e5473f8d961c962138e108def30c46a746cb9dc63a841d686958cb6509c6f145f584820eb22edc2691d410eb67508cbb0d2a0eb42ed8ed50202020c68d8d150bea3b7411083df0d72353c14787fb1cd51ae601380a1280a1c8406345f599763a8434a83ad0bb63b540418d1b004e345408085f51cd6014c10486cb1dca0a5c6a780a1018e1ae43d446cb8412014c0418d1b004e040434192650ffa200c3ff87a70f42204c063896b057e02841ec8d4f1d960a4c79a823f0bb1)) (q (ReplayFast.packedGroup 6 0x1b1c3c14593954a40147e141dda55e005c2e48f630b4e186c27f81dd0c56270494185928f4f34fc1308d3a8dbb1b74630478b8b661e2c2c7429f8ce60a7c61b47a593a21f2a2d1c673012e077c2d147a3a6063f3a3c6c3691f224a3c945478b8de6319a3c1cecd19620f74761476ba4b214a236ecc9d04c2322a33ecd7f092e3b6a079c6dd0cfa03ca02fc09b21da13fc02f83f68a970e8c1d2854a8dbb1b7466240f39a8203cc74c46dd9a0a03e468946db802647f236bc361071e0bd480946c38b4e18c40ef85f9200a163c7e786c28cfb03fc0788d468cb7030c2ed4659867a0a92286c5430a1a318a2f8d1d72575176e6658d11092e34621d6c3ad193e341407e8e9887eb1b7463342879cee3bea10fcf2919b1053e3729120801b00340a7415f82be087c14883f502be0a1c1158edd1dc6087c13c86a91d421a1c070428782be087c1488ee302be087c13c8ea11dca19f40708ee304f23a8414386a88b27401403143f59c8a3b8c2ed821f04f2057a14dc2230f050996119829b071d087e0af821f288608946f1421fa886057c7438ee304ca346c95b81d70aea07f20fac21f1d363a441118c9e82e700b40138d10818f031c0b98c9e83af002400980c882bf057c77181d703ea3a842c983f50cb516f611f8cfa87eb3b8c1fa81ff1cd63a8476e86870b7a353c61891d68b7b00040018e0101ea509c65d43f59dc63a84134836107ea39122c9cde303eb075c160815e83af3b8c0eb8ea10cb6075c3af8ee327ba075e0eb8d1b0db63b8c0af81f51c1a3b74771867904fe3b920fac00101860b0c2f641d78db63b8c0af81d7047200ec792914683af3b742c98e6b03fe07d402291a31a9e19642de867903ae3b922dec5bd0dae17c4743889104fe1ffc94d8ee48cb332eca0883df08423b520facedd1cd6391432c867903ea3b9232cc59303fe098c0eb8e871dca188c32c46db9dc61b6c750865b0db61b643afc7231bc51d1e2348a3a8db739ac0af87471dd2057c771823b0db51d1e11d8e45048e32ec0158ee30b3e07fc6a782631d0e09fc9528ee48e73352c12f8d3e8e673cfc9324723815a47da0b9c1731d311a563d5879a8bdb28140018a3c82bf057c73585ed1dba1c8c75086951dc51c8e65d86d90def3cd42f145ed82be17b2353c3a9252220ea02dc05b11a517b67508ee3050f09ac1348d1b257239120afc5ed050e057c37b45ed8d4e0a1c000800302be346c771826d1c8a17b43998a19063e1c8a399c0c300011a9e143815f0d4e1bde37b8d1b1dc6000479a80c3143a18ec2ec907514411bde0af856a8d4f3b8c0af8d1b050e09b472280010d4e17b412087331d7a51642db8c868bdb19dc68d8e6b1dc6000465d80270bda3b742c98f350186504470145ed8d4a17b402684348d4f030c50f45ed8b5a07b2143c2871cd617b465d87391cd6090476e820f1d7a0c7c35345ed841a3af46fc838b064a0742143c15f1a363b8c3a386f71cd61ce41438cbb0e721d7c735428783b6084476e86a50d3a16b476a890b1dca49a42f682871a9d1d1e3a386f79cd61d8465d82c90dee1dac76e820f0f0702dc75e476b8b5a321a37bc6f705911d8662d8c59040a08441068e451dba3af463585c70b8a37e41c5816503a11d1e0af8d1b0e7239ac3a38cbb0ebf090476e820f0e663af23a3c001000608441068edd1d7a1a9476a80fd1bf20e2c51f8a431476139c86788988e7339ac722945f040a32ec399cdf907161cca391cc87048216dc39547218a361daa2ecc51b22c916460e7847b828e06fa0afc47b1dc609fc7728e6b015a3c948fb803b04fa391465d8d4f040a057a23dc47b288639ac77192d5008a4c5c79a8edd03da3b2c2c989cb03ae15d465d85d90b22083c75e46a78e6637e223dc6a71cd609fc7728ee3015a47dc0648e45008e00ec2cf8ecb1976081423d8edd0d4a0fc476a46a7a88639ac79a8ecb25aa3b7477191f703ae272c3538cbb08fe50b237bc0b728bd1b6e1318e448d971b2c4468e5a8d971b2c10294571c611b2e645820319511b1e3638ec507be32ba363c3d707b232ca35ccc8b196a098c64e45f58bea3b3a33dc67b1c7a322c1118e308cf719ec10b8219196519ee75c821b195118f63cf88a08c0f34ec1318d3e8beb39fc1318e3a8b470a5432844898452089c244417381ee35020b1c17302c6136a256c4ad15690fd611f838e875b0fd41d6440f881e2bba2a4d2b903da0c7c376872a8a3f441c0df4489a58a0e3a1fac10101f6344a063c0c7196203e463443eb8052130c93e43e79cd2398424b8d6e875b318407f8cbc846b01d45c1421f843e32cc10e8eb8843f088410f8ca8842b1724393854883e709a476b410f8b4a00e41d4939f1389031e08080f51a8d02562e089972545015e0ef8f228003000402b82150d3618ac04a860d0b6632ec32581f31dba031c1088478818f000402b82150d3602542d9862b0c9607cc76e860d1976043c68d80a3004e0a147358053046a107c76a80fd07be031c390807e846b000402b8215012a183465d869b0b6618ac32581f31dba0a142f18e6a83e7170c36d410f8c1a32ec21692d525763b2c76e82250f9639ac41d85bd1719025602b8001042a1a6c62c8c5b1c8a043c0ff83e703e632ec1428e6b040e3b742d383eb0f2a4a2c1fa872309b6147c7438489007602520f9ce45040a) (ReplayFast.packedGroup 6 0x384476581730eca02fc1cd878f00f60bfc08c8d82844f373468a823f056d084e31585c3089e19d447d829e80c33a840138cbb0002000c6a780f500c23b741098ed50d1628f2109c0611dba3a846a781ff02be084c14c8ee48427084c14884888427018476e8ea11976353c07a81ff0002000c0af8e6b0da20c9c76a406183fe3a840308ee5029e08ac109873f1da9084e392815e829f3a846a78ee502be32ec07a80010006316c62c8e6b0e663b5413286311fce150c20a865880c30184735822b05223732030c5c302be18ac2d38d4f00c2152c04181df0b1e017463383f51dfa3c442d186748107170c0af862b1b9a01740ed878a80c33a842e1815f0c56169c65d80f5004e000400183a90c2e12240ef805d0a8623fc0a7402780c20b140308083050632ec0af8d4f03ba020c03082791d0e009c0308cbb04260a6c76e4213842601840418cbb18b631640af85a71ebe46d472282170145009e65d808300c2084c6a782271dca093476e8051004e3b541ef874d0c7a178a013c21300c232ec0418d4f044e3b941268edd02be109c68d802701b10936028815f0b4e3ec41e982791d0e029c1268ed5087e178c34a85ca849b029c1e9815f084e346ca02879d0c520b42113c061050a020a109c2c100c1077607b80ef027304e476a40d99976353c028815f083e3b2ca0887a480c3020c65d815f1d4201840ee8227042608847228edd2576172434b869f1a363b9476a83ad01b2353c1478d1481b31a5c34f8451257616cc33b8051014210fc06c87b310be3454361847107a61872113c1dd00c2020c1138d4f053a377c357828f0911089e0ee80610cee3a8465d8001000603d41138ee5057e2054409879f0f56093476e93eb0d550936028815f0d3e3b5421f85e301b20f6405087ba844f03d402886770002000c0af86990d2e3b5476e83df0bc61e8440b82be83bb020c11381ff00c23a84041815f1a9e077476e824d1dca1abc14cc41f0d5509360ee824c80c33a840418cbb02be018476e822105320fb414e8ee50d020fcc50e43ed85323a8465d80611dba08840418d4f01ea0fb47728681143915be7438dcd04ba4aec68d43ed852237340af92bb07d90a66041856f044f0a3c14c838f044e37322b7cea11976018476e82210002000c6a780f50b7a3b942dd86810d560afc40a8813112a21442f88ed507be10fc2b7929e8be3107c0af45bd80c2093404144899d4209960af84271a29093614884891b99018675080831976316c62c815f0b92169c03081ff043a1864051c2151d79018604185c901461b5c1328061049a020a132cea11dca3b54341815f0b4e17246a7843f03ba2e24786861a849b08cc14c838e83bb08ac1198e1b071d028e0af826503b9020e04182c5010619dc7358cbb0002000c0af8ea10412028c76e824d1dca49943ff8813057e0fce07d83f2849b39ac65d80831d42028c76e82090cee0004001815f0d323b540808e010be2353a051c2090002000c0af86970d3e3b942de8ed4810739ac65d815f049a020c0518edd04221d84772878d1a9e09f474386f707e70fcc68d46f784c21bdc722478d8422014c94d843d10063b543d080f707be178a3b0c28b197608440298d4f0a1a3b5407b83df1dea178a286c15f084e346c65d80ef04221eb40af40a38106093465d8e6b0a1a09f4743828b1dca18a43b08ed50f1a346c05182d11bf21ff41c592a3041a3af23c6c15f2576468c722804707e23b2a3b0c15f04fa3a1c2d380010006109c68d82611c8a07b40248d831bf20e2c75e820d02aa4a8c4e483168a1b057c041824d1cd632ec6a787af1dca1d8476a87c1040a08343c68e451d7a3d8c96a82f50afe3f9c79a850c8f8310fc07b805302be4a8c40187a10f62178c06c83d901461eee76587b7885a346a3b0c43d0f1a1d8221ec15f084e346c07780a300a64a8c40187a10f62501406c83d3087a12123d7c15f049a1e5478885c30c5619d4974805c8f1b083418f8ebc810739ac65d800100063a8410480831dca16f476a86d782be109c1f6c15f1bce38448f685430dad020e735824d07da32ec750815f010617c614b8dcd0be23452041c15f0f1a020c76a45e382be25ac03f8d1b00564aec72243ed99763a8410480010006057c6a785e31dba169c1f68ee524ca16f44018ed50f421ebc30d9071084e108c36b8e108bc73a8465d80f504120004001815f04161b442b6c8031daa1e842138cbb1a363844a028f3528210fb60af862b0f2a170c78885e287530f4c10483ed0f5e3b2c3cd879d005a1ffc41e92970ada0ea2126c2c104990a961ef805302be22044e588031d961e84216896b1a35093615281ff197639ac00080031d42093476a87b58b7a020c77245bd82021cca041cea102be0a5c6e680831a2909360af8ea1054a07fc7358cbb0002000c2de8edd049a17c468d80fb0f6a3b9493286811e7d1ed614b8de68b7b3a840af84271c2216f468a478d8c56113c2e185e38f1a19d2152c2c105490c9e20f85e2854b00040018e6b03fe353c7508cbb01ea0a9476a86d11dba1ccc772815f03760c9c3da47338d061cca3d7c3d307da26f40168eca854b353c3d7815f03760c9c15287b58c561e342e186171e2219d2152c36105491ebe7358ea1197603d40ff815f1dba09342f88d1b0f5b1fec3d4c41f28210c9e19391ca8f07))) (q (q (ReplayFast.packedGroup 6 0x6ec1d48ae2837724ac06d4181a4fa130c22b414f830a04ec1f640db869e0d4c0c0820b030214ec06d81c90ace13143eb40db83021d2c0dd814f0a763c242a69159032231fc64984c509961bec29480cb0ac60a5c201845b0de22b4c172813d01b62a6c54e8a97153e2a6426f8853223d036e5d180db1749053e0c0814f041719cc1f5414f80062b7c0c081bb0006056c53089fb000629640ad80030416053c55f420b8626000c7848c7f19264564065864d0df60a5c378820b05ca1222105c31309de000c36782cd0e3a22f415e909316022a3c57a41bb8302485c7d9926b0391060629d822b043a2e9c0dd821d1e120fcc39b818115da28fc6038be90d6a2fd20c0cf09041604f4465845b0572289439b80c3030222a447080e1229a4cf49cd42b995ca296c4fe8ae714e22baa105c737041614cc90088cf1f7e44e4238811f05722a6a238c50715d50fce54f8a41181a30245fb8a7117d506ee10e8ad3043a12044658ba503762e8a10ec53b043a08ae23a927d0ad2130c57e81c8843b087478483f308b608ac0018afb14ce2c6c5058b07162e245c1898d29109d08ae7848003043a08aa1f9cf09043a232c00183f3093a11c21f9c00308f201a424e8afb14ce2c6c5058b11160e2c5c1f9831320f11276001822b845611e2244cb0b118a2bca115c22b01c111e658a8b19163a2be45328a0914e22c12238cafb14ce282c6bc8b06843b1204465800302b62b8c10e800315be34ac52c445f91b21ef408542fb85f60904397437b8a160dea0ddc713027a06ec389813d0416047c00f444fa8d62b6221fc7f903c910f60d68b0487e7117c80b43ed89c641bc08f8c7287c72b0455d868f15710f2e0af8ba2875308ac569437b967e000c55e4379941e000c4fb43279676000c55c42d193f60afe0018a24849b28dc00189fe844f0934453822701a62ca215cc9e715422a5c54c8aa306f10ade49688aa854b05444458ba2853f3e9c09c418f818206360c6818e853704ec0c2920485331cdc681877511ae045c08f88ad19aa09343bc8bee852b000c56a422189fa14ec001863b04420ae43aa8ac311b2235446b88db064221344348871115a20dc1bd8357052a13f429984e126ea126408b83a702fa1c6c26c8ad50f0211b434642218d8a1b3c8368ad8829f1d44001837514c2053c11089f6852b099456c846d0bca04c479d4221857a000c1ba815106260724530837f216a20c455c90d9200e0882132cad507962b620a7c00306ea053c531422b8e6e000c4fd863b04562b5a126c65308ce1d6a115c65308ce1d6c45388a921263efc7d3877127ae12dc9b8422788ce4982110c3130bca01d42368bcc843b000c56c421380062ada105c4e10d9e14cc24e420980062b8a0eec003056227ea0eac00314b106ee06d8aa08363222c66641738186047c0cf415f80062b7a0adc00315c1053e0018a6514c2295209ec6cd0c6904e6299920081b3000c06c40db8d9e056a03cc07900e601dc5544079948e01e44f840d99416282456e89f681472e04540408380062b0a03fc5330d9e1384834406189c20f8a000c0610002009c1644001804e32ec000800302be01fc04180a31daa2f9407e87b707f5028e0af80a300fd020e65d806100fe020c6a780270002000c12280d91daa2f9407e8df91a3607440e781b10152450478f40d982be028e09e8000810707740af407f80c2020c1418061004e00040018e6b01463b5406c8ee500fe391411d8edd0cfe28f203fccbb03fe39ac06c8ee52546200c3d080a31daa014c0138001000600ac03f874714790366041828b00c1028e65d806102be020c13e8e87084e346c0518edd0f52331a051c15f084e346c11d8508810701840138cbb0002000c6a780831cd608c476e80a31dca036476a867f07be10fc5f38f0d17e5036603080831cd608c476e82251c8a32ec01581ff01b1028e0308479010707fc0418edd1976028c1528ed4814714346a740839976353c02881ff00c2009c11d8e450056020c76a80a31dca10fc94d88030f421ec403d80db02a237e40d181cc8147353c03089df01063b5465d806104763914015815f00a207fc1308d1b085a3b2c1ec86668107018411d8e4502be07fc65d8427087a346c2d08ee480c332ec0af8ea1027201847508027197600040018083014639ac14e8ee5029e3b74110868116e5053e04180610146377c73540a3804e0004001806119763a841048a1881070184750802719760004001815f0106028c76e822116e61a0477282910add028e030815f010617247b18c5918b63a8465d814f043a028a0a7c061004e00040018a18810732ec6a780611d42009c000800302be39ac1048b7301063b74105868b0ad9020e65d8ea11cd608240138001000601844b3896902be169c0a7862b0b861e5404182951e2230da030cea11976057c030813981f6040409c406180c206ec14781d502e63b547508edd0d16009c000800319760f7c5f383fb02be10b468a41d580c206ec115828f1b9906ee0b98ed500c207fc7508cbb0002000c3da8e6a82e7018475080270002000c0b9829d1dca06ec76e8681147906ee0308173051e05cc1158dcc82e732ec0af8e6b02e60c9c76e4173997639ac02981d502be06ec03081ff1d42009c000800304263b9493288030f42089c3188fe7084e107c21187451a36) (ReplayFast.packedGroup 6 0x824017405da0e64d0a017c34f01c22b4c00a802f00ba1cdc06a8cd705ca2e7206ac015005e0354115c52f150a2ca410ec185249621e47c2906f04563e4a06ac05d043a26cc4da819115d603542818325028e335c08a8bfb147a13749a1887911063e143df841113a6032c138946500d5035610e8aeb0e6e007c54d84e905c21b143ab907d05de264406a421d843a2b4a02ec05d181508ae08b899100d900be1a7802e843b052c5124099953a22245fa405d95e2052c521402f8a5e00540708ba717461cdc10e4015805e092c00a402f805e1c2400a8375003e01741158503064a0a749fc80991fb63f0c17e8c16853b00bc00a800315c2038438493e50ce61934001838d15ad08ae8e7801502b60054017870901c207549f2864d0ce6000c274934310fa22b49f18ad680bb52140174015869e0a7415f805d27f2007c28183250e123f0c7ed82fd002a305c04cc00f0022197200ac709064a3f0c9fc8503028e36dc0be865d002a003c04c405d84560174604837f16ee0abc4dd829d057e0c94281870927ca0dec32686730dda06ec39784630886471202ec2bf053a0c941b9852f00ba26cc4a98933030a335c4d6819b1de61b1443c8ba1056d017614e837f00b9066e31d87551f4201b202ec52f0e120afc192850306e6007c9f2837b0c9a19cc3768e6f0e5e017430485ab270236842ae88791f0a0ed41718185033a066c05c8117060e0ccc0e78c6e85c72b1457582e30c690ed65a08b2105c62cfa1d4c4dd17c50dfe115837f137626cc499814b11f50dfe0178709057e140c305837b8e121d4c36f879086e70dcc14e82bf0a061c24192837b0e5e1bb436f83790ea50dee15f829d1b6e0de40a383250a060dec0be812d024e06448ca437b857e0a741bd81470e120c942818fef22660b2414b805d05f630c44bf437b857e0a746db8503028e09c408a874b0ee50de60f081df0de10afe1a782be85cb14b431d8f151de50b8e15782d885c314bc42542bf803e2e7c5428ba5057e0a7456984e9268621dc79887d506ae437c59442d9a3924a6496742bfa90a0a7206ac4a310f23e147d3806d023e422c06a42b783c2076c183429d97461c4c017424b800608820d3cd8d173900be0d3802f02b5069e0178133869e2e92017c02f02662b7a017c29d034e407c099824b005e069e15b829d02660d3c00f9377110620dc16c8b490496069c1704265a6ee220c3df883713f6077456c813109ee525c2358264834f069c04b82be85c333c4944837f055627e216cc34f003e073a15bc13304410a761a7801f139a0d3c1258133003e0734017c02f156d092e099834f15a504ce001834f17460d3c09981150e96007c12582b7028e0dc40c88b4928d2032c14c829d00da13dc0608de123290a769bb88791f4e17dc7c28877212614dc00192010a26143c113819d01720a7423f8477146e1b9c51c42bf8e9606441b89469028e04543eb8ce723250ade14c813300060d3c9bb88791f0a0adc1bc80c3044e065c289811720761b148208594856f4ddc43c8f85069e0ada15cc00304550a7627086cf0fde1262125c34f02660ae480f814722b231fc6498f81098a0a2c14e86f105b20b8c170817d186233e44bf946500ba092a15cc299069e0ae400182be832b04c40ca413385ca0d3c09942e585320d3c00f82b9139a027215fcb4102960de215cc89910f23e1415bc00305673054512429980060d3c115c01f173d052e29b814a844f14dca4d93768443007c56d421d8c7606b678a9376832b14fc1da414b9d2a21e47c28fa7088d036e465843a80ef03642b2807714b903660a880730ac90316352872a803f007c55380c5057e036a062c01f01b6000c55384fd24fa2e6c06280db003e13f429d856308b6052a062c0c501b6036400f84fd24fa14ec7d98acd154e3c243a58003180e2d045f38bf30e1213b20a5c14b003e2a9c29d8acd013a036a062c0db0006007c5538a2501b6000c00f84fd24fa2a9c5cd80db032a14ec00f84fd0ac6116c0a580c4832b036c001853b003e13f493e8fb3159a2a9c1bc8b3d16820d4c0018b47044e2d1206dc01f154e2b4c0ca80d901b63e2c50340db832a036400f84fd24fa036c7c58b0281b7065406d80d90a76007c27e856308b63ecc070821d105a0af45458ade832b007c5538ad301b6007c27e927d1f662a9c0ca85ed1402282c159944c832b038456b81ad15c5036606c8221000614ec00f84fd0ac6116c93e8fb3154e0652062c0c5003d088600f8aa70a762b3404e80d9803e2a9c06c8ad2843b4084931945481b30d4c06c801f09fa49f47d98f0901c20acc5708ad713f62b54110863b09d61794034884881b7007c29d8acd156d03661a9853b003e13f42b1845b24fa3ecc5668aa71e12036c09892d1268e0e9c362821d01b22c745058b0715f62c5c31d82bd056e178206cc35904560acc06c8f7b087908ae2f68b1505623dea06dc21d04563fdc06d422b961e28ac1bd8b1081b7138406d8b1d14162c1c57d8b170d9e14cc26f80d30bca22f48bf8dd481b70d6481e8a09160a06b406d421d86f22afc15e83e284172c640018c0c83772c140018bf681b730240018b14803f0d3c29d80db09f6159c0e4948501b6039c0dd801f14b106ee29d80db09f6159c0e481bb0006027c5128003174e24ac00182988377036c27d927d15c2)) (q (ReplayFast.packedGroup 6 0x28c403982ad0186327c6c48d0481ab21ec8038b69146a01cc808813701a9035e0f382b8811320944048827107e4ddc43c8f85013a030c0d38197011206247a08f3504aa34443918e7c81ab220c3df88791f0a030c0d382ad1ac2040a044c531033a065c2898117011240ea05bc0b71d41022636282b880df01bc04e8bd480df038404480d5023201bc09984a310f6401c0a9853117ba0d545b4406f8266022423780d50946220c3df88791f0a21dc7df811901ae054c1b3809d0346030c15a893b0216032c039805100de1d148d491330322131c0a6834904ae0374180871712de05f2180c003037225844b185130312061c67640dd80a214c40018b8112e225cc482813d01ba06e2044c0d5011204620d6c52f03590856119821485fb01142a442fb803e3b7217cc09d1aa50a9618782a485df027462f42e5813a4a3a171c09d19550b86269873485a7007c2da42bf813a0c2215dc09d06090ae604e830a856f027418142b3813a0c02151c58d0b150a763a086d484db007c5ab4265813a4c0a115c09d18b5089e04e85168443132c380412b803604aa10ec48f086d01c604e807084271c2c8584005800a47620eec0050b7d076604e933283ab00145a541cd800a4bba0d4c01f1d41069e29b84128317000c6784089946a054c0c5808881af1b1437a80d68317128c43b818b0dfe0b0418d809d03220d9c3a2834705ae0b5408e8fbf212623e40d38a27164a00bc514843b091a150482d41a7813a46a43a286011612145a017c4a310f6401c86c887110f217dc43b84e90a8a11a42f2901d279a00ba0c5c15314610226298808882330d9c04e818b01aa128c43d90070a620464947814b034d04661b3818b08de035425188830f7e0c7c08c893b019641f489941a797b60d545b3418b831628d20c7c0eb012e464a044ca310112285a0c5c0d5094621e47d38d03146504763a791ba81ab038454a89e501aa04cc08e417d8a8249ba099c09d06ce4a3a08ece9511061efc237811d10fa22b443c85f7056a030c08581910e8a04cc53b846f0576193432981a9151104ce04e819106ce1d141a3834904ae44cc26b84cd098e01a48d48153124a2a0403c9107204e10ec09986c505d20bac9db83a7009e0fe420b92ec82671464976411d819624ea08cc6c50dde035e1e0843a81ab2a4c0a589e4817f102c2398f11228643c2058c147275a049c09691930f9d02960a384c509aa09c48c98921178902761a9800480d711945cd402f890e047c335886d07aa0562002c02f00060014570402f82660016002834f01a9005649e80031361001600a802f000a0822017c015005e0014052834f15e2061404e8015005e0014052834f15e201ac5218c1519ae3e147d28c00814b0d3c02e406b800a00541048015005e00141a7805d15e20614035809d981e089c521406b802a0d3c002802f00ba2bc4550852f043901765608003168d0016297805d000a0d6445c8f5d000627ea002c06b000a0d3c39b8ba320761b1436781a680d7001402e834f15a6335c5ce8ef310f23e14159405d805e084c017834f16510016017805d003e0dd40e68c3f0a5e084c1ac8fc51f5a20d4136818303164f5c134826b000a0cc419a83331876336c6cd8ddd05f21adc1698d5f1036210c0358f411bf501ae2158f5880bb0d3c569834f005e007c0e587370a5e15141158c3d00ba13a4251822105c221dc43c83331e623efc7c28fa71bca4f5c0ec86b70b3618e40358185182a3e4c8898885033a145447e8a3f0232047440d80bf2272035c1cf406b869e00bc04e405d93ce29ac54e8185044d00be017801504120d3c14e802f8e6e01ac001802f028e017420880cb15be476c001826515bd017608a81470322140c208888906da037c07280cb012e017419281470dde04c46d084b1056e01048ca405d800627ec0ee8ad915ae02147798465025a1baa017c06b000600bc0af8a5903ba0172017c06b00060dd439b802f003e1d5c0ea84e926860b8444186c5106e0a8c1f48ac280d701ac052813109ee1cdc05883e1207502c6035834f02fa029408a8147032226e44db812f13a502961a7806b15a6007c1a781d1014a08841988dfd12ee02c2052c01f069e0744052818e81630d5c1108ef903be02c426380c1220d05f603584f50dde064415c8147064a04540988da102fa0adc1d0878685730d3c035802f15a6007c1a781d10dde13d42a9852f031e128c110887906620cd47d3844b1df206849eb82a30c6e1d6413e8fa8831f0d3c48c891b06da063a035c06b00da0d3c39b84dd05c21b3c5d1406b805e0ae403682bf15a60afc512852f1de621e444187bf1f0a1cdc26e82e10d8a140c19281470186065c08b84b100d60d5c1978fc1060e1bec17d406b828e0afc0618197022e12c40348503064a007c2258d63019611ac03582ad17324eb45ac42bf864a31c215cc02f003e0d3c0e88ad300da1cdc29784dd1de60b8443c887b0d8a3e147d3900727ae00141988ef9026e13641518a85023e48240cb8159061a030c7e18404853b00545d342998b9a1aba136c8cf095e2362125cd0104da388a110c52f0946001479c40d585720882017c02f044200bc14c409f882222240658bff145e2fda017c02f069e027c570405d89ce0c4c02e402f805e035407080030a5e18ec9eb88d91fc6484c4fd40d5802a) (q (ReplayFast.packedGroup 6 0x3cc41b0807101c22d0c4778bbf05ca2d9c0be893b1766032c78840a5818201c6052807100dd03a679893e7116246e4203835d028204fc6ae40a581c2052c017406f80de10ec77984dd005e0264549843b005e3bcc1e88878813321ec80388791f0a21dc7988185023e04ec889946f037101be21d802f00de030426e85310ab621e47d38f8500d6026453a86cf114502667c2881e80df155403581cb063e0e540358b3708761374298802f0ab621e47c2881f00d6052c539402f88760294017806f00e30c748f2406f9de621e42fb855500d6072c51887b900dd00be21d802f00e228d497480e114661b3c0cd4071814a28c2037c9e5209228ca017c0e1014a10ec26e853100de3bcc43b887910f6424c7df85f710e200bc18e811500e228c447c86ff01320d845198119058203a46d18149013e28a45178b2501960f245134119887613740528ef310f228c443d8871013228cc3a286ff013a285c2f387770e3100be51886ff11e623dc01789e481d3079c0468b5f01ad027e074809e80673bcc43d8a95134a26a40194111813a371a082c03f007a0ae2060c06b166d0296052831f23c9029607080a502a628ca052c43b1f22260451a40a18dd2065a038c1e103b601c204ccfa70a621b3c7bc406f80d62832019c06f006500be01780339de621ec80388790bee3e1443b8f31030a137408f83c10276444c0dc866b1d1a00ca037c5e5078200bc38a8fca80671b240ac886701425014019879b0fb21e14167811080db2cd4035c06f111201bc0358531035a0294232855d10ee424c09b855500da2d2406580c10006465c04c40c180d601b43a58191091a154c201853f0a5102663738b9880db0644037806b013201b409b85530006303c08c8bf911321d1468488770806424c060919717d902c627b887504e249c2052c003026e2e6a035c12900d6431c058406b823201ac09486651fde13548e3406b823201bc08a81ad026e15545a480cb028e0dc40018379013214c404b8133113221ec44188710f7e01ac3eb86fb014a030c93f8105055a01a45b78b7725921cec42d82cd022e0c3478f8b9880d701ac0d64133812e04640378115035a04dc2aa8b4901960dc40018379013214c45fa84650fae02940618f0316e904a60d68137016215545a480cb0a62030c070810788de2cca072c2eb05be36ba06bc12d01ad02c609b800300da2e9a04cc06d026e01bc00180b1290a26fc31f8098816304dc2aa80b100da04dc00189bf031d02c63848b49013a249a036c06f01ca01b40998541076614ac3a281470ee604a47b6406d80de222403681ad1de621dc7df88790bee068c2a18da70e8a220c3df80e5032201bc0a381370aa601ac208836d0196037ca3480c3020e198403480b108fe191c10e92ed081a11fc280811526b20ffc91186f28163000c058946280d704dc001806a834713743b6813700de14c40018099137607840ed809d00e246a4192829e81cb01bc444806f0266129c0d68003026e068c09985310aba220c3df80c300de10440658107055a0aa443b909301ca0db443c8f85012e06440d381dd205a1b9a0eec74528d2000c5b5809d022a368c1a4828f1cf1069e0d68003026e068c09985310aba220c3df80c300de10440658107055a01b433081910e8a0db4a3481a7012e2f845b6865f17ea1bfc9ad873a834f06b409b8003034614c42ae88830f7e21e47c28877212601bc20880cb12762fcc1098be682671db408cc09906da038e04e91a881834f0c208409f879a248204cc13700062e9c04c80c100dd0266151813701c6000c5d28137000602640998b9c813301bc04f8411019604dc0a8800317fa02642328a2f180e027423f8ed4813f01bc4448097026e051c29880030752156c43d90d90232027c1058beb17ee30248428b77022a0b0c0ee8440823304dc00183a900da1cdc0d385310232156a0d3c531026e000c1d4855b10f23e1443b909300de1044065815117d2069c04c42a380de0a8c060c4f7028e222404b811501821102151c13701c6000c1518a4282671cdc09942a3826e000c51f8a4113c228aa14fc35706ed084e73886e6834f1b9c28881a681c706b40c7806f19ae04dc03781470a62000c08a84110546222422080cb025a12c4034808f0752068c2ad80e3110506b600181371449063e09b8555000601bc28181470aa6027419281ad022a0644208836d1112063c08e8097025a12c4047803f17ca121415c8c5d04261e8a0d6c00300de04dc66b8a2b148628f42088889019628bc51c41a388ba4f020cec0031735065e0f081db056d05f6298846b16c6227205bc2a9070e02da0a6c09d072104de978806e8267226408cc29f10f1040e04e8df881bb3c4c040406f8aaa01bc06ac09d107101ce36286f507821c5a037c13300de33bc1b3806f058a18540398a9317b6128c43d9007146614c45b387d3241a2ecc08b811f1eda10ea044d4591d7901cea28806f23a20b141b1807301ba128c06a84a310f217dc824843b10f621c443b8fbf09ce1cdc37f87710c9a0224186871f0baa0b148b181ac8113068c25186ff0e6e139c7e0887b000640ec0d686c50c72040c044835a8207285c4b690f7144d03760378363058a474403981a3243a139c04e8003152a279453b8737055a3f0405b903b035a0d6c31c808880e7027430a8a9116ca) (ReplayFast.packedGroup 6 0x4e8a16fc09d20260b7c1c7435183ae032412580ad06910cce166872e84b7312c626825b18850c4e19785b7255a0d440138351065e16dc95683330dd20bfc1898f3524ee0b147848cbb0c3e3b7475e8d832822300a1a7cc651a3a33dc4e58d22866b3c2430f433386260d448e5433193f600bc51640a380f2028a197c54320250c4e17a82db06a20d84826901286230bfc2db92ad02ed09ae6ba85db04d6360476384971dc105f631981f2802300440be40b1802202c20c6c01103190a1e0088286861700442c94309802249a202bc01100ad0c1e008851e860b0044312430380221562180c01107750b6600887e882570044095415d80220572169c01106f908860088220859f004473a42cd80224012151c0111b450a7e0088650844f0044113429b80221bca13bc01125cd09d6008858884e700448ce42718022406a12ec0112309092e0088f4c846b00443a1421780223f3a109c0110dc9082e0088f2284070044452420180223bea0f9c0110b1d008e008802283cb34946798263049507763638cb083a7429c55485e91501018629a8060823f047c61785eb1839047e2f3811e838315f478740078346001c0e085e90bce306a067c011019d07061888c2881af035c0e08219043632b20e0d0a51c6d06b62d58020834b38f40f98e9a834707fc0a28b130bd22bda0cdceb71d763ad47188ca907e2396a09dc275158504d642a813504ba349c2228d1c826b3a3c6b984971d1104666918e4b04c23a2a06ec4c109a21cb205dc1190e06083406e409798ca09ac653408584c238da037c1df0175008628d9246803b00440ef91f4802b00443b18aa50a7a13eca2240119262004401083a1002a045c37a84aa802b005400e806b129d005600e801509ce244478b401d802201bc4c74011802200740648021012e0e841d285870af614fc0ee4015802a266a037cdff004324c40018977126206b4017898e802b068c0cd8011003a03241d2848f010a005497685870af6192c04e81d2802b021404b80eb06ce00840089133098e064400a83a100de04d4963851b094901be0cd8153010a025c07583672266131c790854b08b60e8c1d284590c9a0e8409d82e9095210ec4c7806f11e224fc4a182b505b104ee0cd85870af6007400881530c96027404280c907421764922408580220074064857b0276069400b82c1010906960cd8011003a032400a809707420e942c385830af6192c0d28c63039611cc1cb82c10c36370209dc19b002200740648015012e153c1d28587091e15ec1b0813b03ca070432583510e8a150c1c981a50ed50796008857b28a207b20e0c011003a03240e9801f03963ea2042c1ed03a60e246374017813a264a00ac1030022008400e8017010a070c0e08014810b07940e383a10022008400e80171b42263c017808483cb06b40e741dda7b210cc23b864a83a749d409d890e835b4b7c0d241a78a063d8468541a5812e0e841d284b2802b0054035808483470044010801d002e25dc00180848337025c23b866908a10666213948e831f10343178430805319c4014418783960e420bec2570a3905e65638ac9159e1a4c5684159a8123abc777868b1dd5052e656838b194d050679a84a4827f09fc10f413b84fe09f439441378e163bc2099c3ab05a504a652c806b1519047e2f48c1e8233397c64d82171c31042e3428e9a820f17fc5bd40e98572044c15b40dd8406324206bce4b1d7e085c65f40d1958601bc5b040cf8e963d341a440cb85362852060c0cb0182396413b40cd805e2d82065c0c11922080464d40c1994e396471640a5846a288204fcb8f00d62b3a04ccb8f005e2b3a038c46308de2802036c09d004d00ce3158674805f01bc9f7800781c200bc21d84dd0a62156c003809900e201bc3a2809d01863c5c08b8e2500da10ec26e802f01863c5c08b8531020e156c44187bf08de0ad4085818510f23e140bc809900de4ba42438543013e01a401780d3019610ec26e85310ab621f4456803317820c742058f11230e1f0c7ea409f820e033406880d30ab6220c3df846f056a042c43e88ad10f621c443c880d10ee3efc3a2809d0a8a1bfc05280c10bae17742f380810f361e74200839d0fea12f40f281a52246489439e867904aa09ca036c55b11061efc23782b5021601a408380d301962a4418e91870ab621f44568543013a266c5de840b08b21934338866d0d221bcc82c400781c200bc21d806d113e14c426e855b10f217dc24d86c500de21f445688830f7e20347c2836108de1d1404e853101860ad408381990216060c0c4818700a20d24129855f005a0ad41cd939904e61f2c0e9800680db038421d811f00d629a418e802f018610ec26e85310ab6220c3df846f056a042c034810700d6047c534806f0236048408b887d115a21dc9749187013e01b2060c7190ed24e62052d2f526a6514a04fc0cb129a252459c809f165a102c788916d1fa9027e329836b013d01b6038806c813f01447df9093164a033c06e407182a601be06091d1005e10ec052818509ba14c42ad88791f0a05e443b806f01823e443a583650eda01c400189a101c226745a18bdb01d22efc33987810df6027c9c98bb2813f268c08a831d013a14c42ab817d0d8a2d9c06b809f0b110306037831d23ca02940388bdf08761374298802f0ab6220c3df88772126))))) (q (q (q (ReplayFast.packedGroup 6 0xce47a9410f9b3237dc0878dee806f00dc03c4071826601c42338afe80ef13d403b413996fa4e245c3413380e2280a092c31323d9048630680db02ed047e3038d4a82371e9c662410f8072086403c40db8b6601240f640d98bca2d6a069c7810efe131428d8566819713c429c831b0281020e01d804302ed01fe20481f680f319fc1a94077832e0cca008c1df002101d608f8b9280c30bd4188405d83be05f202cc1e10d7e07ca020c111044d003e2688220800b01640078151000a14ec4ec8481003e010451f8a070906036c0308a13024a053c1ab80791176287a020c00513f61204002800f00b2010402e8fa301b6289202ec005026628ca020c005239e276402e804114a1017600291cf0266294a020c04100b2003c00291cf0902290c5058a2301b6018418a80ca808301640078005239e120400f8a431416036c03082c70d9e218450a400f8082003c02cc003000a27ea020c0050a76505c4f2400f944a00160078797098e3ff4002400f80ba1204465800f00b23c2400280611ff20b0c04d8077008232f202ccf2709863eca020c04100b10176784800f000a3fe4240801f01e60bc40634059800a276409991cf00c23fe402c846102b601745b58a7b01062e1202cc13300c23fe40dd807516d9010600289d9026601847fc804108c206ec03a811b00b204f203ad1cf000608240af8a5e808300144ec8133239e01847fc815b00ba0104001820901062972020c05d023604f40208a9680b306ec54c8bf500830c545dd400f800a01847fc8481003e003c8d1804100b201d478491a300fe01de084800300ed01fe63086dd191609f41338c9e80eb3cd4942843480830b0c002800f23463fe4240801f075a3c248af400f8902007c06982c300ea00140d781b5008201fc007801f0016034c161810f0c82191429d854d244e107413840d3800a06bc0da804100fe120400f80d301b101d60228074821f264c8fb848a81b3003c1a1834905ae0d54167848a81a72764099800500c23fe402081af036a002c1d58481003e034c8fb9141008e0cb41a481d90041034e002828b0506276409980611ff201041d58481003e0cb4069803f01b20416666818b03620a9454e40d99a1a3adc07e8ca881a70cb4004927503b23c7402586cb199a066a03fc00f07562764099800500c23fe429d8481003e034c06c807f0506365c0058677186247dc8a0804722d204143509442820b043c0848a1b00060f9c0ee8565040a38e206cc66309020a8435740d38b0215d4161839880ff01fc19683490a461c841aa84330096076203fc2c303ce489a020c0d3000a06bc13e828f001e0eac4ec813300c23fe429d801f0a9a03641d888070082012c1dc890f039a190420c807e81b3034c00281b504fa0eac4ec81330a76120400f8433086a149432282d70df2036408283ac82372b9c2308ae481b300140da83ab01a6120421a864513b204cc29d8433003e149416b86f904fa01847fc82dd05b6382c00f80d9056206a206cc13d0cb6103a069c005035e06d4005827d051e0a5c00783ab13b204cc0308ff90a76120400f854d186247dc8a0804701a6087421880210d52063c29281d505ae057419640d38c8a190420e81d900ff09c47bb832c80eb00fc1d64061838a485a02ec35d17d100160c0800480ab198c105400581a6001429d89d90902007c2418ed508c22ec2002c00501a6036403a91cf0a76120400f8055282e120c06d8ed50d9e31e40bd846115550156240853b06f1001606c8003239e14ec240801f029605cca0b8b3d00ba254c37f8005167e465c0ca87ed02620c9c36286e325a211841df8dad074e01542ea85eb1642030c1618d13085a1aa202ac4eb235d00160a591cf0a7605cca0b805d01b2000c59e813300ea25444aa815113b21b3c2708495090e1bfc39b85370186018409c819f00fe0d7c46788d911aa045c090811b061a14440c48fbf10d244e424c86570caa165c02a87cd0d660f0c165800480ab424c81a879300aa1e240a141738296036403a853b0902007c0ce817314de120c76a846114d906764ec84810d9a036c0e48f32829714ec4ec8481003e2d3c2418eed1699036606c819d156d036629d8481003e505c90b8483058a034c8e6830d0636273c25682ad1d56052c23080d8833b2b4c03a91cf13b22b8c2858ade81a701d4069819d15ad034e069853b13b21204a0b80db15ae2a247d18bbc81a7473c5e0407582662efc03a80d282b72be40018bea81a714ec0998483176501d60998b370266056c09980750a76505c5d240758266007c2408a9301a611841e98075197a1b6c72e8d4682bf27640af8083810634ac15586ff09de0c3c00183e90e3a20c4362900713f6113c90640d981b22972131c5c9053107764e5867c8213042425a410f995e32cc64b81dd021e322a07fcc4318aa09a462640f9989631541318c4281e303c407c8cc301fe34c207cc0f928550de62b184490ad10dde65a8c9f04d2322a182c32506090dd60358ac48697092c1a5437395da01ac602417d8b8605f21b8cb9f00d62b4a1b5ca3b00d627f21b3c4230e090a862e185c9054103c66e88cdd01e234d21b2c36517e2119c51d436588de118c51c435d80062bda183c191060d0d6e2d98f4e84bb0c8c12e872a86b3174c0f943558a46146c022804d08650d4e2cb83d70b76) (ReplayFast.packedGroup 6 0x352469e8c6913963512007c065058607b402f803100ee003c04e82c5000a01240338f3502a2062c75e82f505b63b8c7598ee71d96059c6c1406795a6390c2b9836a80cb00c4062805f85864adc018807702a20274a21827d04f202b4792908f008e00d43528ee31daa3b2c6a7807d197500d676e8ecb1cd6272c65d403180ee00c400282c3256e0b1402f822b0d461a6c350809d085a075c721814700ca00d40b881b680cb051c141828100ca07f42e781bf037a14840b24035806a05ac6fc4037879e019a01acedd006e00d476a8ee51d96385c03c40379ada39447238e4901a600da018c2c505861a8c34d86a1013a3b7476a8ee51a3600c479a92ad07f650440878cba8063346c93d8e4504fa09e401885991a9e5184735405f80be018203bc00f058a0b0c082832d00c1003e007822b00ee0424041800f024104260bd810900060b0c5614109801e0424090c32500c1042603b822b001e020e04e8ebd013a078c161867718b2020c04d83d30c1e3b7408482070cde49ea084cc3123c2193c6a7408383c6385c65d8215097101de002809d058a0b0c72292ad03da012441c83251aa212c2030c09d1d79003e186805f013a0b141618005001e018436f8077256e020c73b81d11b5a359c13c879905a60b342fc914b0ba5020e03b800505864adc04e82c5288609ec13e80ad1e4a450404182b3067e164203bc09d0ad6001404e82c505863cd495682ff086a1a940d3883880c3003c002805f02e6027416282c3020a01dc062806101f3062c0a240c5813a15aa03bc10504564adc03b80c5039a13dc0d040c5820a08ac021818b03ae3c9409540778a361af437c81311b260b8c1a09442801f017c04e82c50586065c17c80f90d820b4c1a0800f02424adca21400f8a4e146c0cb80c5001e17e403b8721004243cc8a240f985860be40cb805f0212049c95b80f9057203a413f8279015a010c011879905ae0b340f985f9265d049e08480c500be027416184351e6a15aa07cc2c305f20014115809d058a4adc15c80f9024e010c797853f12b9049e07c822b0a06075c6b3816902c2049c99680030d962b0a084c0050456017c04e82c5058604140848121256e0ae40c581d70257359c0b4812781f205b40b0813f265a1b2a090c10505f2001493a8f35255a0b9c21a81770d4a02240c5815e82130b0c17c8005013a0b1413e81090ad64ab4173812b02ed042695b80ad22820ae202fc173058a0b0c02f81df04f218c40848105045604bc26486450242049a0b7c341116904be32282c50586017c0ef82790c62042411581050d361a840b981270ba6132c090c12f1b2e0482097c131025e14fc0f68d9305660cfc1a088188243017c3188005058a0b0c0ef82790212041413e86a1013a10440c58121039e022463b8b74824f0b0c02f81df059e049c16b82f8824f017c0ef8631059e1244161822b00b21af43718127257610bc79782b2824f0b0c162805f03be09e43188109000a041413e827b0d46027409082b3024e04b48268275082214940bf88e68243001413e82c505860484095c411039d042634d86a123be2a948a582cd0ba6085a02fc6a10212452c55291df00be060434d809d058a001432082cd1a16085c0e885d3043e0a04a3c410f81fa0932084c0050586062c162810500be027493d81450241017e16182c5021204140b986a10456017c95d86a30d3602740eb80050c821914217842d193207648a0810f254e05bc1fb83c70255043e08780d7027d043e6f8810f1be5042616182c50302017c04e8aa5000a19041858185013604240e88c7c80bf060416192bb0d461a6c350809d000a1904322842d03121dbc8a5805f274e035c0be8ed48313062c0c2c5030609060604e8e7703b649ea0b9c09d02e63af20becb5d142e11945b0417b85860b145ac417385860b141778173020a129c5128b9d15a6030c29a8005173e0dc459481851a0d05ce161818a82bf0dcc0e7414586e2073a09fc1cf06ea2dc2069ce4b1c32084464840cb841e088c642407580ea032a00fc0b91e120014553830d003e00ec02183771c4210ec18d861f014606940a2862117b2429c07040cb9e1214ec09f817b003e034c48780cb100e10e416d834481a714ec09f817b003e0e041c580d30ace09fc18d84c524ea1df479a85d880eb14ec0bd807507164c1203ac13f00ea007c3af407582e63c240028aa7027e057c0bd830d1f16007c2a8848b06c20e4c3a58f8f261e0a442b081a10df610ec178831b06ee187c9d480a30aca069453f807520ca074a09fc17b003e001409f838b02fa16cc392817385ee523a09fc005030209b429d801f0ace15a4262842702e616cc1b48781027e0e4a0c0c00502f63e2c2d7817d24ba4ba42c2417d8ae20e0c0e08f4f061105ee7c7870f02f63e2c0028f0926722a9c2628199003e0da4974838f03820b0414f809b0b5e16cc04480a30dba09fc785417b803e05f41b4838f02f6076c2db829e82fb007c1b4838f02fa05ee987827f02f505f60cb8f8f098a13547c5801f154e3c241b4829f071e16e42d682c1013602241fe80a3197505ee00f944282e7192c7a787490ef5057e00f853d2621028613b831f01410576043802282b709640f9414f800a03820a5c09d18b1050e6b882611ad50506013860d24f504f61948aa480ef15fc2ba80768267)) (q (ReplayFast.packedGroup 6 0x8e4036414185b60ba40858279009201b412080610112056c2f7815c80ef0b6c0858141028d012617482db05ce1cac83e8077021601241b0814d030e4964899811d04fa3d0c0a340498e561a84024410b86c2067204ec09d021504fe04e813e825f02740974121813a0482195c09d13b900c604e803082af02740ab4035813a00d2031c09d00c50ca604e9446828702740a14141813a0502193c09d0d71031e04e80c6864b027436e431d813a17d218ac09d06950c4604e84ba84d70274135430f813a0d4200ac09d0029033e04e80ce80df02740374187813a061a185c09d2489022604e8088823b027408e4309813a0eb2079c09d01e507d604e81f4860b027429242f9813a389217bc09d28f10bc604e942884eb027413a42ef813a38fa172c09d28bd0b8e04e92c2823f027408f42e1813a4a5216fc09d24ad0b7604e8de6859702747db42c9813a4132163c09d19e90b1604e8e148587027462042bb813a3122155c09d1cc90a9604e876485430274622429f813a351214cc09d1d690a4604e8cae851f027473e428d813a3a5a143c09d1cc10a0e04e8ec2850302743b34277813a351a136c09d1d9109a604e8ed084cf027465b4263813a3b6212ec09d1a99096e04e8eba84a30274733424f813a35aa126c09d1c89092604e8e40846f027470f4233813a38e2113c09d1915088e04e8e3084430274665421f813a35ea10ec09d18a5086e04e8d7c842b02741a34211813a32ca104c09d1d35081e04e8eb8840b027472a41fb813a389a0fcc09d1d3107de04e8e6283e7027468941eb813a31820f4c09d1c75078e04e8d3c83c3027472d41dd813a325a0eac09d1d6d074e04e8c9e839b02746a441bf813a34ea0dec09d068506ee04e8e528373027474041b7813a33f20dac09d193906c604e8c68835f02746a141a7813a3a420d2c09d1951068604e8d4e833b02741c7419b813a1b62099c09d0a8608d409986e10ec904ce04e8235040241d202cc09d1bf2027493d809d004e150c80980590706240a02cc09d004e150c07f90130e8a08ac0cd805904b604cc16f4059813a03fc3248643004e150c809819b00b20784362902708764ba48488745084e191c05c82a9070a0d241a88183007601b493b8f090332130c014816711ca0194160817981c20cd406b817882730384198846f08da119c09c80bb255e035a0cdc09d05660d0c1c2817a8237027476640eb813a046a013c09d004e066c721402781fe0414213819b004e059c0ce874101d5067604e85430eca1b84075c427050e038403880eb0339066e04e927b033603fc21384f28337027407f819b1ab612fc93d841d25d9066e04e819b01fd067e04e819106da0d22013c09d0c8e009a0cec40b2441066e213927a82fb02746f84105813a49ea060c09d1dc901f600780e0804f003c2454023813a19043228e111b9a316c0a5841d084e10bc0ef816f004e4264138819300fa077c056829103f21abc011823300860aca03ec09d1c22373420e8c5b085e00140a5833d004e0b94322864103be109c84c8271032201f4124832113b9009e013807d813a3844a138dcc804f009c0608005020601f408281ce818302747088dcd004e109c00280c1051e098c170828d2266073c5934027813a473418e8dcd0c8238440be81df085e109c20e8645000a08ac92c82711b8a36cc0134195813a32ea0c7c09d1d41057604e8e6a822b04540ae4095846e01e2040c15500f74a8c40187a10c52014c040807b08c211b404a418d87a6128202fc03f00be08a42ba81ec831700148f64189839e040a0c0c09d1c2105fe04e878282f7027417f817b1c2105f604e922e82f7027417f8dcd015a45020bbc4cb021105ce04e8c43189e30cc62b8dbd188d05ae04e8c5082cf027476a415f813a373206cc09d0e72350202ec09d00ba001478480e101b2057c30f8ed281b30274034805d05fa0c7c36581d7255e19ea02ecaa7000a3c2407080d902be028427d805d0332059206cc09d1e120014389861f01b23b720b2c09d2765057e5538f090145056e04e8edc82a302746f1404980921caa07fc09d2885037618f832300f1029604e8d6680bb02945414049813a184402492b9001e122c2fc860300ae03fc06e82b7067e0b5c02e8c230d5901263018611018a07b40a880490575054630181970bf2051c16b815a828f02747094001813a00020a2c09d0e19032e0658907028a325464441458436218a042cd0f010a39ea09fcd7b1ade272c6bf4131a65a02ea020c24f03f609440f4820b008104be32183f50dd20972095c23d2559042e0958689021504ae76686871d31049e26783fc82430d8c1a1410f8a7e151a084c4c909220d62065c9070432032a083c6ad01c104160358ac281f3027468d40d3813a3b8a05ac09d03220db40888011069101c6038800306c9020e05980b480fb2dc40018aca80f3003c16440678a06019a03bc3250962090415c40678656041a032c3e51e3606e2031c1db03be122a02fc2292555003e8e78005058a017c04e8063001e1914a21827b04fa112a031c2c3058a027400785b70b5a017c03190c900ca0b140e84065813a003c02f85b30afa07ac0c6827b0699018e0318ffb065a041475e406383a215d42bc8711029603e475e85ad1e6a154c2ba817502e2018c01a405f800a02741628e428063) (q (ReplayFast.packedGroup 6 0x2c4216800f00ae012400282dd016606440c9824b067600a4043832100aa010430988068163003c0a280490156420a02bc1db03be015c0ed81df01fd015e216810480ab0524058404980ae01240a5822b1031012602b8049001e008a024c0570b62107c02480bf100e184c0ed800f00aa1aba05fc057085216c420f8049000a0ebc03a80c1018a08ec64380bf23be41b4003809903a2372205fc00705fe127c6aa80be818b076c06286e321320b3a062c00520da00ba060c007025608fc19080bf83a2382464183df1c09015e02b800f0289012679a804880af02fc2168421009216e40608057001e1ac2060c00f02a102fe0a5841b085608ac29440bb82fe02de1fd807481470b740a291ed0301005e19180168143024c03a409fa16a01d204dc40b234201d204cc0070795023e2369320802b065c00a4075852a001c5cc4073800e0742036c007174901960fc81d307b20a3202fc209034e07d41078219040a017c0fd4061800e073a02ec00705a1013e0038ad28093003c004403d800e062201bc18f01f603e2017c00701a900a6003832a804f001c09d401f851e01ec143400d830216dc00692ad000100360f385b705ba05149ef875d0002001c03780b504ae0454195400b800e076c0ef80268013008c0cd40078012040c1c580070302002c056800d0012040c1c1838b0016077c18680070a9a071c0e2831b063e0014070802f017202b402e91410192423c29d8f091c42007c30f843b0332109c20e84bf098632f40b782bf0d8a0bb42d7830102ba00a40c18aa300ca12b415781a3194900be0818009071600da005c007001202dc0af4009800e002c07f80090016001c06280ad001900265538f090012042c160805d065d00260058008803315dca1a400b800e00640058005005e042c03a80e1154e0b0408280051e1241c47f8809b0c620bb413f8279009202241f580cb172e028c0d98b8a805f042c005800700b20aa432481df026600640508f09000a2a9c03a82c104fe09e404d861f07d637ac06b81791ab6107c1a780c3142d002e00583610299002e00c8007005e00dc030863104fa47941768fe705720224160838501c6002c0038b6504ae035c01e8169060e072a01bc007030100be00387450a86404c017830b039601640ef86430e8a08ac14d82b302f605a40b0816d025a0e1413e82150a42092c2e88036805f150c809800700b21d14165800b066e067401792f1058209e409482e516c201cc561402f8396150c809800700b20cdc0ce82d5204e0cfc13e82eb03be1d1416592e900320b0413f827911da00bc07282a30762023c027402f85520384005800705ca2d94561802f17222e1c3498b7c80c3018400cc103003201b4003822b00160164216842f01320ae40ec85af091a326492c91e50355026600c806d000e10b4217914103ae02a404c816902c205b464c809f070a057a04fc22b00b206740a582c10262034204cc1cb25260d8c090913305d6499a00cc00700da0164213842f154e445446581d9003242ea036c007015a4504036854d03320acc25f816e80db02b48a091e50c62001c0369119057101b6056842706c2067413c842d083a10bc84781d7228206741608007017601b497681871586364c066406d833a0b048f28007091a04e462e4061800e0412005c00b06c20b040ce400b801647940038361029a496408e806102a60124062406180da002c6c44049954a192a005c0070016041400591e502160be47c8800700c20124618806c80c3140c09b80610cea4e2445b82cd154a03fa030c62b01fd0126005836103ae0a9c46181fc8017095c005800da11e01b2005d1e5000e0314552815327bd002606280078016003c004800728a20bf404c800709f6040c0e281c700125144115814b063e076c8f28259002e16b413981ed001a488a00bc72b0e621c2c10b400b800e0c7c085400980120014003945105fa0024081831303b601240058121070a072c00b813d0c820612004d451000e0c4c17e810300120ccc00540098012001ca28831320e20bf418f81031e123fc439582f7070a0cb2005c04903790026003945105fa051a003c10328a2001c0e380091b1201740ca4009800e514479a8ddb08760cc4189806100123cd400b80db0b0a04d2004c0610206001ca2881c506620c4c1c281470b660d6c83883eb03da002400580ed1b7d01860818007038a071ca288f351bb615341988313031601840a5809f0b5a31ac30f85c50b8e07b427c84db001b0024006409fa8a23cd40038ddb0626062c030833104fe038403bc0c101a5018621d810b1e6a0bcc17a826a800f0cc4081800700ee018404cd451024a01dc0818f35028a0e1416483050871018619981bc800f514495d872302a2043ca2892b70b6e1c8c04f80990aea075c0fe804523460b6c2bc857725724aec19881031e6a076c0a5838504560c3c16f80cf054e00843888675089a018405f8163000e06541068e6c821f51446c4806c813f51440818f35021e337c09081ca8133514495c92b70b6e0b6c04481031e6a027c04c8cdf0395027e044809e85b7040c1c182db0e4606f2198c00528a20cc42d992ad00d90cce1c282dc8663003c0a8872302890cbe04d81948183056c33c80c0865b062c16e415d8a521d740d541419c3a376a03bc2e9065e01dc16d810b0282) (ReplayFast.packedGroup 6 0x1c02685b3007e07b43a2802b216a024c05a80868057032c016801500ba01d40158ea908da0382015c07525f600aa026c00b009900b60058015000e09040c0400b800e509c003803b00ba00542a1800b0c8e0164324841d04824aec016822b02960324055812f02ba026407082b51bd101160398cb8803b0074149811080330fec03a804500a20064651405187ae0f7c650404587f6011403a404d802a0602022cea9194a0f647524015801e0144022804d01c2005404c806508fa01d403bc5e505f5011602680e1002a02640328045023617942498074809b09ec13e80b3007900560328079009618c413e827b04f209fc0ef804d008a005403b84850c920b34084930b03be18c432482cd083e13fc1008213046a0a747ad833f0486049c1b34077816601b2038c0ad211e001a036c06102f9019603c8053848e001a015c02b01c10136205804d00a209fc13e8459099211d43a28d33032200f2026c40b009a014601b8058809b09fc13e8454808b011403a805d08da01f2025c5430e8a0a02023c3ef000d0116007938901c23c240384039847201e201bc079006b08e4003403195c2000c036402d847a4aea00bc611002e37ac181402b8bca026200fc08d0229006675183dd1d51001e02280e10032001c01b801f008e4b5403b4019808e00dc00c801f25aa01ea003c019006e011c00f92d50176109c01b80470032007c96a828b04fe01e411281ff01a600c400381b503ba084431380a70be5001e00c8037008e007c96a8079044a09fc0ad802b006e007c023801925aa01e4112828b04fe034c01880a70c4e001c0168051051207fc0de825505ce202c09f879f062221ba016c2070532272c0f0402b851e272c0dd401f806e007c142802b006e007c13f869d01fe169c032402b808e0064016401f805600dc13c801e8057011c00c802b005b00d405d402b803e006401b807903fe08c40158291044e099c0ee80390b4a09f495281b0805700dc03c823103fe007c023801904fa012c213802d049209b412e8e4d04a200ac02892bf03dd00b603c81ff048a08c413e804b084e034c056825301720aa4311804d04660b0c150826f037e088c162839b005a167440780510b824a8c3fe8801100601fc8a087c510461e84127815510de0f541ed8319062e1bf400184bd021a048a026c07903fe08c413e804b084e034c2cf802b009a05cc9528079015a450411882bb00f2091420b8425076e0aca026c02b053e078c2d292bf2545012e02e80ad2282012c178828303d207dc1348dbb04ed012e07b81bf04ba0a7c1f881e2803f011c00c8037049a03fc00f826704da012c2d2802b00f207fc118842704a209a402983d90d4d012e00c80ff00f6011a00fc0ff049a011c00c801f00f6006414880390b4a00dc03c81ff048a08c40d280d703b9007e1268019006e020405d804b005601e40ff8245046202f400f828303ee169402992811eaa507a00fc02b017a055400f802b0b4a0f6421f404b81fe006404080bb0096011c04280c701520f6403a842f009902a613b821b01524502063c05d01ee08740b5821b228202ac21780591ab10216141821f0086017407b91a3053d020607f8427008d01ee21380ba808f03e40ca8085008e01ec04081be817b075414c825b07e2078203dc0d5018e02f404280f9032a0064023890d006e017403d80ef04f209fc2d281e3035e097406bd2bf03e1035605e808501f2065400c803700ba01e403d80ef048a08b40f189cb0399031e01b81ff00f102f607c8195010a011c04080ea810b011c01b827d0209019602c8f4e8097006401b86a30d4202ea023c0f9006e065402380850096006401b805d017a019414381e305560a2c13e87cb04a206ec41d862908020952032c07903fe017405e80c700ca07340dc828b04c618a479e92a2818f017405e888113961ff403d829f10120a3c145826d0c520952042c195010303bc02e407b80ba03bc13e829e80cb0174077827d0399012e11d8078808f00dc11280788033065400c804701f1006602e80ef003200dc13e81a0803300640a380478096108402380191e4a0174193831d01ee468c08f404b806e003c0008f090282201a00cc019008a0ebc03a805d083e0384012c46d02cd005606e80148033011421685b1006e031c03a8807077a0094025841f0852106400c827d01c201742368cbd00ca11b413b401980ea00dc1708059064a0f7c83890951e9e0464a3a801902ae238c04281ff0102035403d81550286088206ac1bb04c20b1a03dc07b036e03f402e4081849e08dc04082c4818f107c02284290099019607b80ef03e50136a0c8000808b003c01bc037008a10b4026405580aa000c57f404d808a00dc02e804d018e02a48fb802300020134065806501a33c2403a40cb9b720172026c045084e00da022c0370336011439191a301a6013402e80d901ea063a04bc2b508da07e2026c1d304be06d200ac6e9002900de02e80370612074c0f5809705620ad406180d3009a107c34f80ca819b11fc03a40cb88fe0c4403a4035884200d2062c1f904120f5c14640c1811601d205fc3c500e90256a0c8074800f001c04a4071800e01c2059c007089502c600391b680f3001c03c4087800e072202bc00712e901560038bf0809b001c5754049800e2e7a014c00f016210b40c0804d1e6a)))) (q (q (ReplayFast.packedGroup 5 0x11b400284350096011a032c065000e09040af40838b4e01ba040c01b02f901ee002816680ef01cc6ec40338cee00ca03ac677011d014633b8050805700ac07040538cee014a014c02901c1002600480e08047008c07040718cee0242037c677011901ae33b808480b719dc03d40598cee01d2000c677000100fe16980e0806f231c07040178c82038200ac69d01c1003e34b80e0801717f40704005802a003c01b841f0846001464c802f1bb60602002c007006e003c00a80710b664a1c1148005013201bc16e806b0c621a6400b400580e200dc94382290b6604ac120803f0456108c005800f002a01bc3898077000a0334320869902ee0b7404493130d761af4041801f00b2016a03bc015001e024a038c015001e060201bc00f028a0056038842702a2003e01b8015084e003c0824015801e079400d80a4801f052c0078079006218c40408091082a108c13d827d01c2040c043819108f644cc03986d3002a01dc04c4087810e01842a683b706420ada018c00f0061023e04682e080ff1c9ca47406b811a0b7202dc05b186901562368054805b00b40704069852e03ca02ac087013d013e237846700a9000e001804e80a716c403f403984fa0a2c0ab81190cfe0b82018c0e100160594018402588c2014a00ec2bd0351000e001805d0016030c003803100d2007400280e1056a18ec23680d3007206a475686c500f2183408b802480cf0dbc0354039800e030c15a925100d2117a00ec0d1000700740018048804b090c15c401b800e009403880790072423c12382430162006c05780ab00ce13ec0cc80fe80cf1cac039814b01fe019c6858427085e10b4552815d0e0e0b62029c46b00a90096012842700e201e401a80fe804b026402e802500fa0174039807900a6023c04e4025800a14ec07080250129013626384d70099025600a8094812f102c04b409d8142001a04bc0bf08a5024e00580a280d7038c06740118022067a00ec06b0039024600582ec811b002c9ef408b83220ca2042c00b1e8502060058fe680ff002c325407b8016070203ac00b20e101661e9850480a30f4c30f404d87ee01d2025c3af00e901160488074805b17ec03a402b8c0a01d200ec5550079005623e807480270274069400d9b5a0382005c04b002a002c03780070a861d14026803f001a004c12b831505d223aa006c01d002a1d1400585430c8e0034152401d800e0054005806f009a16cc01f81ed003e1d1405a8087003a00b407380990c8e11f406580e100ea17946e9401d8c8e001c02685b3007e07b43a2801500160174015805100ea024c0458073008a0074078405181c2005404b805c8057) (ReplayFast.packedGroup 4 0x53c03b400b800a000c0148001001202dc0a7805d055a009c050802e8013000c0148001000a0314001814f0002001402e82ad0562009c02b804908d601b41b6817d00e6104419080df003e0102001c0050002004c001800500ba0ad4000842d003200ec792815f0006001402e82b5000210b400c803b085e01ac115814b0c5a32340644003800a0174001806905b9000e000800502b10006000802f0016000c00480050a7601fc0288094801700040a7802e800300240008171020500060ca805d000200140b3810100fa063a000c1030016070c00481710001002e0048175000a523c030400380120174122800b029e0074001400b805e0c84004c047029e00f402380370322011c002802b0012076c132819705c60634010807d00450026007800d005606442a98047000a01f40838009002e0904008842f083a4aec00582708023053c002805d004a347a007c0050b5a16a42d385ab01d20ae4010843500860042006c047000a00542e1800f00c600340d6820a801b011c00a800d0b5a0022006c015001e0032015c047005600b4032807d06da2ebc105804b007d0196015802d002a003c031820b001b018c006804b85ae022a023c07b00ca020c02380070482066a023c04700ca01742368005003609fc04f809b009d011e032808300ba)) (q (ReplayFast.packedGroup 3 0x1f40008039012e002c02c80c1008a003c08c867f02ae019c019400f800a002402e800300f2001c11c807d000200e4005805b01820114050827b00de16c4026820300aa0014004805d000601e4003823900fa000401c800d812e013a005c031000500260018079006a000c03e805d08da0004002811b000601f402e846d000a002404082e08013000c02e8079000a00248c6822f00fa177c23681ff04fa09fc0f481f704ee13941344009800601f402e846d0012000c13f807d0002001414182ef0c62014a004c00505c20c7421682828007000c00480050052000405b8103001a05c405080270016017a006c00b0006) (q (ReplayFast.packedGroup 1 0x6001807d0016016c0048079000e030402282390486001400082e100ea09ec03885b11d06092c13a821502260ae2000c0050012000c03c80070472) (ReplayFast.packedGroup 0 0x1402e800300fa002400380010036027c03d8c310019)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31612 : (runProg 6 (evenMask 217) (s31612,get4 s31612 0) p31612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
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
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h72 h78 h87 h90 h91 h93 h102 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z990,(R (R Z4761 u72 72) u78 78),Z990,Z990⟩,⟨Z1889,Z5778,Z1889,Z1889⟩,⟨Z2664,(R Z7383 u16 16),Z2664,Z2664⟩⟩,⟨⟨Z165,Z3763,Z165,Z165⟩,⟨(R u87 Z1179 87),Z4949,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u102 Z2089 102),(R Z6777 u16 16),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨Z2847,(R Z7600 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z372,(R Z4016 u72 72),Z372,Z372⟩,⟨(R u90 Z1354 90),(R Z5174 u78 78),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2277 107),(R (R Z6970 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u43 Z3011 43)⟩,⟨⟨Z617,(R (R Z4489 u27 27) u91 91),Z617,Z617⟩,⟨Z1656,Z5387,Z1656,Z1656⟩,⟨(R u113 Z2512 113),(R Z7261 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3582,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,(R Z4797 u72 72),Z1008,Z1008⟩,⟨(R u102 Z1982 102),Z5815,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2680,Z7419,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z195 1),Z3821,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1196 87),Z5020,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2201,Z6822,Z2201,Z2201⟩,⟨Z2879,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z477,Z4100,Z477,Z477⟩,⟨(R u90 Z1453 90),Z5198,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u109 Z2324 109),Z7027,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3078 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4507 u27 27) u91 91),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5668 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2530 49),(R Z7304 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,(R Z4866 u72 72),Z1031,Z1031⟩,⟨Z2008,(R Z6313 u30 30),Z2008,Z2008⟩,⟨(R u102 Z2763 102),(R Z7458 u30 30),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨(R u87 Z1232 87),(R Z5072 u78 78),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2227 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2937 113),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4180 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u93 Z1510 93),Z5273,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u109 Z2361 109),(R Z7109 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z809,Z4588,Z809,Z809⟩,⟨(R u43 Z1801 43),(R (R Z5692 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2588 49),(R Z7326 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3707,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1101 22),(R Z4915 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2056,(R Z6722 u30 30),Z2056,Z2056⟩,⟨Z2819,(R Z7532 u30 30),Z2819,Z2819⟩⟩,⟨⟨Z341,Z3882,Z341,Z341⟩,⟨(R u90 Z1338 90),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2245 43),(R Z6928 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2979 90),(R Z7792 u30 30),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z592,(R (R Z4265 u27 27) u91 91),Z592,Z592⟩,⟨(R u93 (R u87 Z1600 87) 93),(R (R Z5358 u27 27) u91 91),(R u93 (R u87 Z1600 87) 93),(R u93 (R u87 Z1600 87) 93)⟩,⟨Z2479,(R Z7182 u16 16),Z2479,Z2479⟩,(R Z3205 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z5754,Z1858,Z1858⟩,⟨Z2641,(R Z7348 u16 16),Z2641,Z2641⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z995,(R (R Z4766 u72 72) u78 78),Z995,Z995⟩,⟨(R Z1913 u38 38),Z5784,(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z2668,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z176,Z3769,Z176,Z176⟩,⟨(R u87 Z1183 87),(R (R Z4995 u27 27) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6783,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,(R (R Z7617 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z378 u16 16),(R Z4044 u72 72),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1358 90),(R Z5178 u78 78),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2300 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u45 Z627 45),(R (R Z4493 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1665,Z5399,Z1665,Z1665⟩,⟨(R u113 Z2517 113),(R (R Z7277 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3611,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R (R Z4842 u27 27) u72 72) u91 91),Z1018,Z1018⟩,⟨(R u102 Z1986 102),Z5863,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u49 Z2694 49),Z7429,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1201,Z5026,Z1201,Z1201⟩,⟨Z2205,(R Z6839 u30 30),Z2205,Z2205⟩,⟨(R Z2888 u128 128),Z7673,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z489,Z4120,Z489,Z489⟩,⟨Z1458,(R (R Z5248 u27 27) u91 91),Z1458,Z1458⟩,⟨(R u109 Z2328 109),(R Z7037 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4511 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1754 u38 38),(R (R Z5673 u27 27) u91 91),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u113 Z2550 113),(R Z7308 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1036,(R Z4874 u72 72),Z1036,Z1036⟩,⟨Z2021,(R Z6368 u30 30),Z2021,Z2021⟩,⟨(R u102 Z2777 102),(R (R Z7478 u64 64) u128 128),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3864,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5081 u78 78),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2232 107),(R Z6901 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,(R Z7779 u30 30),Z2949,Z2949⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4205 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u93 Z1516 93),Z5279,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7140 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4620,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z5696 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2605 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3418⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,⟨(R u22 Z1108 22),(R (R Z4925 u27 27) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2066,(R Z6739 u30 30),Z2066,Z2066⟩,⟨(R u87 Z2823 87),(R Z7537 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u87 Z345 87),Z3886,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u90 Z1342 90),(R Z5151 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2249 43),Z6934,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u90 Z2985 90),(R (R Z7836 u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z602,Z4276,Z602,Z602⟩,⟨(R u87 Z1607 87),(R (R Z5362 u27 27) u91 91),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2485 u128 128),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3209⟩,⟨⟨(R u90 Z924 90),(R Z4742 u72 72),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1863,Z5758,Z1863,Z1863⟩,⟨Z2647,(R Z7357 u16 16),Z2647,Z2647⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z999,(R Z4779 u72 72),Z999,Z999⟩,⟨(R u109 Z1931 109),Z5801,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2672,Z7399,Z2672,Z2672⟩⟩,⟨⟨Z183,Z3793,Z183,Z183⟩,⟨(R u87 Z1187 87),(R (R Z4999 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6792 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2864 u64 64),(R Z7643 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z429,Z4060,Z429,Z429⟩,⟨Z1431,(R Z5182 u78 78),Z1431,Z1431⟩,⟨(R u45 Z2310 45),(R Z7002 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4497 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1674 u128 128),Z5411,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2522,(R Z7294 u16 16),Z2522,Z2522⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1022,(R (R (R Z4846 u27 27) u72 72) u91 91),Z1022,Z1022⟩,⟨(R u102 Z1990 102),(R Z5966 u16 16),(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2714 113),(R Z7444 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3831,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1215 22),Z5043,(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u43 Z2214 43),(R Z6850 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2892 u128 128),(R (R Z7687 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u90 Z501 90),(R (R (R Z4144 u27 27) u78 78) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u93 Z1494 93),(R (R Z5253 u27 27) u91 91),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R Z7056 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R Z3103 u128 128)⟩,⟨⟨Z755,Z4572,Z755,Z755⟩,⟨(R u102 Z1770 102),(R (R Z5677 u27 27) u91 91),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2554 113),(R Z7315 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3668,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1041,(R Z4902 u72 72),Z1041,Z1041⟩,⟨Z2043,(R Z6578 u30 30),Z2043,Z2043⟩,⟨Z2793,(R (R Z7487 u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨Z305,Z3874,Z305,Z305⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5087 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u107 Z2236 107),(R Z6919 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2960,(R Z7784 u30 30),Z2960,Z2960⟩⟩,⟨⟨Z565,Z4213,Z565,Z565⟩,⟨(R u93 Z1549 93),Z5302,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7160,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4684,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1833,(R (R Z5700 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u113 Z2617 113),(R Z7337 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3433⟩⟩,⟨⟨⟨Z153,Z3733,Z153,Z153⟩,⟨(R (R u22 Z1117 22) u30 30),Z4931,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨(R Z2072 u38 38),(R Z6764 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u87 Z2832 87),(R Z7569 u30 30),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z356,(R (R Z3980 u72 72) u78 78),Z356,Z356⟩,⟨(R u90 Z1346 90),(R Z5156 u78 78),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2269 107),Z6942,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2989,(R (R Z7848 u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z608,Z4301,Z608,Z608⟩,⟨(R u93 Z1614 93),Z5377,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u49 Z2496 49),(R Z7218 u30 30),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z4748 u72 72),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1880,Z5769,Z1880,Z1880⟩,⟨Z2651,(R (R Z7364 u16 16) u30 30),Z2651,Z2651⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3553,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1004,(R Z4789 u72 72),Z1004,Z1004⟩,⟨(R u102 Z1975 102),Z5807,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2676,(R (R Z7410 u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨(R Z190 u72 72),Z3800,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u87 Z1191 87),Z5014,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,⟨Z2869,(R Z7654 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z460,Z4082,Z460,Z460⟩,⟨(R (R Z1437 u26 26) u27 27),(R Z5190 u78 78),(R (R Z1437 u26 26) u27 27),(R (R Z1437 u26 26) u27 27)⟩,⟨(R u109 Z2315 109),(R Z7007 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z693 u16 16),(R (R Z4502 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1678,(R (R Z5663 u27 27) u91 91),Z1678,Z1678⟩,⟨(R u49 Z2526 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,(R Z4861 u72 72),Z1027,Z1027⟩,⟨(R u102 Z1994 102),(R (R Z6258 u16 16) u30 30),(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u22 Z2743 22),(R Z7454 u30 30),(R u22 Z2743 22),(R u22 Z2743 22)⟩⟩,⟨⟨Z247,Z3854,Z247,Z247⟩,⟨Z1219,(R Z5064 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2223 43),(R Z6854 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2916,(R Z7736 u30 30),Z2916,Z2916⟩⟩,⟨⟨(R u43 Z516 43),(R Z4166 u78 78),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u93 Z1504 93),(R (R Z5257 u27 27) u91 91),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3111 45)⟩,⟨⟨Z773,Z4580,Z773,Z773⟩,⟨(R u102 Z1776 102),(R (R Z5688 u27 27) u91 91),(R u102 Z1776 102),(R u102 Z1776 102)⟩,⟨(R u113 Z2558 113),(R Z7321 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3686,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),(R (R (R Z4909 u27 27) u78 78) u91 91),(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨Z2048,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2048,Z2048⟩,⟨(R Z2809 u23 23),(R (R Z7511 u64 64) u128 128),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R Z323 u23 23),Z3878,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1334 90),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u107 Z2240 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2971 u26 26),(R Z7788 u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z587 u16 16),Z4232,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1582,(R (R Z5353 u27 27) u91 91),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(R Z7176 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1850,(R (R Z5704 u27 27) u91 91),Z1850,Z1850⟩,⟨Z2635,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2635,Z2635⟩,Z3439⟩⟩,⟨⟨⟨Z161,Z3759,Z161,Z161⟩,⟨(R u87 Z1175 87),Z4942,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2080,(R Z6768 u16 16),Z2080,Z2080⟩,⟨Z2841,Z7593,Z2841,Z2841⟩⟩,⟨⟨Z363,(R (R (R Z4004 u27 27) u72 72) u91 91),Z363,Z363⟩,⟨(R u90 Z1350 90),(R Z5163 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2273 107),Z6959,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2993⟩,⟨⟨Z613,(R (R Z4478 u27 27) u91 91),Z613,Z613⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5383,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R Z7256 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩,⟨⟨(R u87 Z968 87),(R (R Z4752 u72 72) u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1885,Z5773,Z1885,Z1885⟩,⟨Z2659,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2659,Z2659⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z991,(R (R Z4763 u72 72) u78 78),Z991,Z991⟩,⟨Z1890,Z5779,Z1890,Z1890⟩,⟨Z2665,(R Z7386 u16 16),Z2665,Z2665⟩⟩,⟨⟨Z166,Z3764,Z166,Z166⟩,⟨(R u87 Z1180 87),Z4950,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2092,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2092,Z2092⟩,⟨Z2850,(R Z7601 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R Z374 u16 16),(R Z4028 u72 72),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u90 Z1355 90),(R Z5175 u78 78),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2278 107),Z6972,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z618,(R (R Z4490 u27 27) u91 91),Z618,Z618⟩,⟨Z1657,Z5388,Z1657,Z1657⟩,⟨(R u113 Z2513 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1009,(R Z4798 u72 72),Z1009,Z1009⟩,⟨(R u102 Z1983 102),Z5839,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨(R u49 Z2682 49),(R (R Z7422 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3823,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1198 87),Z5022,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2202,Z6823,Z2202,Z2202⟩,⟨Z2882,Z7667,Z2882,Z2882⟩⟩,⟨⟨(R Z480 u26 26),Z4108,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u90 Z1454 90),Z5199,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u109 Z2325 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3087⟩,⟨⟨Z724,(R (R Z4508 u27 27) u91 91),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5669 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2531 49),(R Z7305 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z4867 u72 72),Z1032,Z1032⟩,⟨Z2017,(R Z6314 u30 30),Z2017,Z2017⟩,⟨(R u102 Z2768 102),(R Z7459 u30 30),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u87 Z1234 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2228 107),(R Z6885 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2942,(R Z7776 u30 30),Z2942,Z2942⟩⟩,⟨⟨(R Z533 u27 27),(R Z4184 u78 78),(R Z533 u27 27),(R Z533 u27 27)⟩,⟨(R u93 Z1513 93),Z5274,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R Z7128 u30 30),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z810,Z4600,Z810,Z810⟩,⟨Z1807,(R (R Z5693 u27 27) u91 91),Z1807,Z1807⟩,⟨(R u113 Z2602 113),(R Z7327 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1102 22),(R Z4918 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2057,Z6724,Z2057,Z2057⟩,⟨(R u87 Z2820 87),(R Z7533 u30 30),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z342 87),Z3883,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1339 90),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2246 43),(R Z6930 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u90 Z2982 90),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z596,(R (R Z4267 u27 27) u91 91),Z596,Z596⟩,⟨(R u93 Z1601 93),(R (R Z5359 u27 27) u91 91),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R Z2482 u128 128),(R Z7183 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨Z883,(R Z4735 u72 72),Z883,Z883⟩,⟨Z1859,Z5755,Z1859,Z1859⟩,⟨Z2643,(R Z7351 u16 16),Z2643,Z2643⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z996,(R (R Z4767 u72 72) u78 78),Z996,Z996⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5785,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z2669,(R Z7395 u16 16),Z2669,Z2669⟩⟩,⟨⟨Z177,Z3771,Z177,Z177⟩,⟨(R u87 Z1184 87),(R (R Z4996 u27 27) u91 91),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6784 u30 30),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,(R (R Z7626 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R Z379 u16 16),(R Z4048 u72 72),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1359 90),(R Z5179 u78 78),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 Z2301 45),(R Z6983 u30 30),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u45 Z631 45),(R (R Z4494 u27 27) u91 91),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1668,Z5400,Z1668,Z1668⟩,⟨(R u113 Z2518 113),Z7285,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R (R Z4843 u27 27) u72 72) u91 91),Z1019,Z1019⟩,⟨(R u102 Z1987 102),Z5866,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2708 113),Z7430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1212 22),Z5028,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2206,Z6843,Z2206,Z2206⟩,⟨Z2889,(R (R Z7677 u64 64) u128 128),Z2889,Z2889⟩⟩,⟨⟨(R u90 Z495 90),(R Z4124 u78 78),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1459,(R (R Z5249 u27 27) u91 91),Z1459,Z1459⟩,⟨Z2329,Z7050,Z2329,Z2329⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z748 u16 16),(R (R Z4512 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1755,(R (R Z5674 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2551 113),(R Z7309 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1037,(R Z4887 u72 72),Z1037,Z1037⟩,⟨Z2022,(R (R Z6446 u64 64) u128 128),Z2022,Z2022⟩,⟨(R Z2782 u86 86),(R (R Z7482 u64 64) u128 128),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z300,Z3866,Z300,Z300⟩,⟨Z1254,(R Z5083 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6908 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2952,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4206 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1517 93),Z5281,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7141 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4652,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u107 Z1827 107),(R (R Z5697 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),(R Z7332 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3420⟩⟩,⟨⟨⟨Z146,Z3715,Z146,Z146⟩,⟨(R u22 Z1111 22),Z4927,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2067,Z6745,Z2067,Z2067⟩,⟨(R u87 Z2828 87),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z3926 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1343 90),(R Z5153 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2250 43),Z6936,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2986,(R (R Z7841 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨Z603,Z4280,Z603,Z603⟩,⟨Z1608,Z5373,Z1608,Z1608⟩,⟨(R Z2486 u128 128),(R Z7193 u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u90 Z929 90),(R Z4744 u72 72),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1873,Z5759,Z1873,Z1873⟩,⟨Z2648,(R Z7360 u16 16),Z2648,Z2648⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,(R Z4781 u72 72),Z1001,Z1001⟩,⟨(R u102 Z1970 102),Z5802,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2673,Z7401,Z2673,Z2673⟩⟩,⟨⟨Z187,Z3794,Z187,Z187⟩,⟨(R u87 Z1188 87),(R (R Z5000 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6794,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2865 u64 64),Z7648,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4074 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1432,(R Z5187 u78 78),Z1432,Z1432⟩,⟨(R u45 Z2311 45),(R Z7003 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3052⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4498 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1675 u128 128),Z5413,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2523 49),(R Z7295 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,(R (R (R Z4847 u27 27) u72 72) u91 91),Z1024,Z1024⟩,⟨(R u102 Z1991 102),(R Z6134 u30 30),(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2720 113),Z7448,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3837,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u22 Z1216 22),Z5050,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u43 Z2216 43),(R Z6851 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2893,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R u90 Z505 90),(R Z4150 u78 78),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u93 Z1497 93),(R (R Z5254 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2335 45),(R Z7058 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z756,Z4574,Z756,Z756⟩,⟨Z1772,(R (R Z5678 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7318 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3680,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1042,(R Z4903 u72 72),Z1042,Z1042⟩,⟨Z2044,(R Z6580 u30 30),Z2044,Z2044⟩,⟨Z2795,(R Z7492 u30 30),Z2795,Z2795⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2237 107),(R Z6920 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2963,(R Z7785 u30 30),Z2963,Z2963⟩⟩,⟨⟨Z573,Z4214,Z573,Z573⟩,⟨(R u93 (R u90 Z1552 90) 93),Z5304,(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7173 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1837,(R (R Z5701 u27 27) u91 91),Z1837,Z1837⟩,⟨Z2626,(R Z7338 u16 16),Z2626,Z2626⟩,Z3434⟩⟩,⟨⟨⟨Z158,Z3735,Z158,Z158⟩,⟨(R u22 Z1118 22),Z4933,(R u22 Z1118 22),(R u22 Z1118 22)⟩,⟨(R u102 Z2076 102),(R Z6765 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R u87 Z2833 87),Z7574,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z357,(R (R (R Z4001 u27 27) u72 72) u91 91),Z357,Z357⟩,⟨(R u90 Z1347 90),(R Z5159 u78 78),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2270 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u90 Z2990 90)⟩,⟨⟨Z609,Z4303,Z609,Z609⟩,⟨(R u87 Z1618 87),Z5378,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2505 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z959 u23 23),(R Z4749 u72 72),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1882,Z5770,Z1882,Z1882⟩,⟨Z2652,(R (R Z7365 u16 16) u30 30),Z2652,Z2652⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3560,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1005,(R Z4793 u72 72),Z1005,Z1005⟩,⟨(R u102 Z1976 102),Z5808,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2677,Z7411,Z2677,Z2677⟩⟩,⟨⟨(R Z192 u72 72),Z3810,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u87 Z1192 87),Z5017,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2177,(R (R Z6805 u64 64) u128 128),Z2177,Z2177⟩,⟨Z2870,(R Z7655 u30 30),Z2870,Z2870⟩⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,⟨(R u90 Z1450 90),(R Z5191 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 Z2316 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z4504 u27 27) u91 91),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5665 u27 27) u91 91),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2527 49),(R Z7299 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1028,(R Z4863 u72 72),Z1028,Z1028⟩,⟨(R u102 Z1995 102),(R Z6262 u16 16),(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u22 Z2749 22),(R Z7455 u30 30),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨Z249,Z3855,Z249,Z249⟩,⟨Z1220,(R Z5066 u78 78),Z1220,Z1220⟩,⟨(R u43 Z2224 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),(R Z7738 u30 30),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4168 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u93 Z1506 93),Z5268,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z7073 u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z774,Z4582,Z774,Z774⟩,⟨Z1777,(R (R Z5689 u27 27) u91 91),Z1777,Z1777⟩,⟨(R u49 Z2576 49),(R Z7322 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3688,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1096 22),(R Z4911 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2049,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R Z7522 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z325 u23 23),Z3879,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u90 Z1335 90),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2241 107),(R Z6924 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2972 u26 26),(R Z7789 u30 30),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z588 u16 16),Z4235,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R Z5354 u27 27) u91 91),(R (R (R Z1593 u23 23) u27 27) u29 29),(R (R (R Z1593 u23 23) u27 27) u29 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7177 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1852,(R (R Z5705 u27 27) u91 91),Z1852,Z1852⟩,⟨Z2636,(R Z7343 u16 16),Z2636,Z2636⟩,Z3451⟩⟩,⟨⟨⟨Z162,Z3760,Z162,Z162⟩,⟨(R u87 Z1176 87),Z4943,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2083,(R Z6769 u16 16),Z2083,Z2083⟩,⟨Z2843,(R (R Z7596 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨Z365,(R Z4010 u72 72),Z365,Z365⟩,⟨(R u90 Z1351 90),(R Z5164 u78 78),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2274 107),Z6961,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2999⟩,⟨⟨Z614,(R (R Z4480 u27 27) u91 91),Z614,Z614⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5384,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7258 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u87 Z969 87),(R (R (R (R Z4756 u27 27) u72 72) u78 78) u91 91),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1886,Z5775,Z1886,Z1886⟩,⟨Z2660,(R Z7370 u16 16),Z2660,Z2660⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z992,(R (R Z4764 u72 72) u78 78),Z992,Z992⟩,⟨(R u45 Z1904 45),Z5780,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2666,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z167,Z3765,Z167,Z167⟩,⟨(R u87 Z1181 87),(R (R Z4992 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2100 u72 72),Z6779,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,(R Z7602 u30 30),Z2852,Z2852⟩⟩,⟨⟨(R Z375 u16 16),(R Z4036 u72 72),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u90 Z1356 90),(R Z5176 u78 78),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2294,(R Z6973 u30 30),Z2294,Z2294⟩,(R Z3021 u27 27)⟩,⟨⟨(R u45 Z622 45),(R (R Z4491 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1659,Z5389,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R (R Z7271 u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩⟩,⟨⟨⟨Z35,Z3608,Z35,Z35⟩,⟨Z1016,(R (R (R Z4839 u27 27) u72 72) u91 91),Z1016,Z1016⟩,⟨(R u102 Z1984 102),Z5840,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u49 Z2687 49),Z7424,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3825,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1199 87),Z5023,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2203,Z6824,Z2203,Z2203⟩,⟨Z2885,Z7668,Z2885,Z2885⟩⟩,⟨⟨(R Z483 u26 26),Z4112,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u90 Z1455 90),Z5204,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u109 Z2326 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3093⟩,⟨⟨Z741,(R (R Z4509 u27 27) u91 91),Z741,Z741⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5670 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2532 49),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1033,(R Z4870 u72 72),Z1033,Z1033⟩,⟨Z2018,(R Z6315 u30 30),Z2018,Z2018⟩,⟨(R u102 Z2772 102),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u22 Z264 22),Z3862,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u87 Z1236 87),(R Z5078 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2229 107),(R Z6892 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2946,(R Z7777 u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z542 107),(R Z4188 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1514 93),Z5275,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7138 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z813,Z4608,Z813,Z813⟩,⟨(R u107 Z1815 107),(R (R Z5694 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2603 113),(R Z7328 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3710,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1105 22),(R Z4919 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2058,(R (R Z6730 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2821,(R Z7534 u30 30),Z2821,Z2821⟩⟩,⟨⟨(R u87 Z343 87),Z3884,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1340 90),(R Z5148 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2247 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2983,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2983,Z2983⟩⟩,⟨⟨Z597,(R (R Z4268 u27 27) u91 91),Z597,Z597⟩,⟨(R u93 Z1602 93),(R (R Z5360 u27 27) u91 91),(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨Z2483,(R Z7185 u16 16),Z2483,Z2483⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z907 u26 26),(R (R (R Z4739 u27 27) u72 72) u91 91),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1861,Z5756,Z1861,Z1861⟩,⟨Z2645,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z997,(R (R (R Z4772 u27 27) u72 72) u91 91),Z997,Z997⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5786,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2670,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨Z181,Z3773,Z181,Z181⟩,⟨(R u87 Z1185 87),(R (R Z4997 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6786,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2861 u64 64),(R (R Z7629 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4052 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1413,(R Z5180 u78 78),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R Z6992 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z4495 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1672,Z5405,Z1672,Z1672⟩,⟨(R u113 Z2520 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3614,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1020,(R (R (R Z4844 u27 27) u72 72) u91 91),Z1020,Z1020⟩,⟨(R u102 Z1988 102),Z5868,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2712 113),(R (R Z7433 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3829,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1213 22),Z5038,(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u43 Z2212 43),(R (R Z6847 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2890 u128 128),(R (R Z7681 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4128 u78 78),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R Z1464 u91 91),(R (R Z5251 u27 27) u91 91),(R Z1464 u91 91),(R Z1464 u91 91)⟩,⟨(R u45 Z2330 45),(R Z7053 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z749 u16 16),Z4566,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1756 u38 38),(R (R Z5675 u27 27) u91 91),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u113 Z2552 113),(R Z7310 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3658,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R Z4899 u72 72),Z1038,Z1038⟩,⟨Z2028,(R Z6458 u30 30),Z2028,Z2028⟩,⟨Z2787,Z7483,Z2787,Z2787⟩⟩,⟨⟨Z302,Z3868,Z302,Z302⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R Z5084 u78 78),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2234 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2957,(R Z7782 u30 30),Z2957,Z2957⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4207 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1518 93),Z5282,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7142 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z826 u78 78),Z4676,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1828 107),(R (R Z5698 u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7333 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3424⟩⟩,⟨⟨⟨Z149,Z3716,Z149,Z149⟩,⟨(R u22 Z1114 22),Z4928,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2068,(R Z6748 u16 16),Z2068,Z2068⟩,⟨(R u87 Z2829 87),(R (R Z7560 u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z348 u72 72),Z3970,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1344 90),(R Z5154 u78 78),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u43 Z2251 43),(R Z6937 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u90 Z2987 90),(R (R Z7842 u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z604,Z4292,Z604,Z604⟩,⟨(R u93 (R u87 Z1612 87) 93),Z5375,(R u93 (R u87 Z1612 87) 93),(R u93 (R u87 Z1612 87) 93)⟩,⟨(R u49 Z2490 49),(R (R Z7201 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨(R Z932 u86 86),(R Z4745 u72 72),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1875,Z5760,Z1875,Z1875⟩,⟨Z2649,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2649,Z2649⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3547,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1002,(R Z4783 u72 72),Z1002,Z1002⟩,⟨(R u102 Z1972 102),Z5804,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2674,(R Z7402 u30 30),Z2674,Z2674⟩⟩,⟨⟨(R Z188 u72 72),Z3795,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u87 Z1189 87),(R (R Z5001 u27 27) u91 91),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2155,Z6796,Z2155,Z2155⟩,⟨(R Z2866 u64 64),(R (R Z7651 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z455,(R (R Z4075 u27 27) u91 91),Z455,Z455⟩,⟨Z1433,(R Z5188 u78 78),Z1433,Z1433⟩,⟨(R u45 Z2312 45),(R Z7005 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3056⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4499 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1676 u128 128),Z5415,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u49 Z2524 49),(R Z7296 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1025,(R (R (R Z4848 u27 27) u72 72) u91 91),Z1025,Z1025⟩,⟨(R u102 Z1992 102),(R Z6170 u16 16),(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨Z2731,Z7449,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1217 22),(R Z5057 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u43 Z2221 43),(R Z6852 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u49 Z2898 49),(R Z7734 u30 30),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4156 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u93 Z1501 93),(R (R Z5255 u27 27) u91 91),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u45 Z2336 45),(R Z7062 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3105⟩,⟨⟨Z758,Z4576,Z758,Z758⟩,⟨(R u102 Z1774 102),(R (R Z5679 u27 27) u91 91),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2556 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3683,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z1068 u23 23) u29 29),(R Z4904 u78 78),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2046,(R Z6586 u30 30),Z2046,Z2046⟩,⟨Z2801,(R Z7503 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z315,Z3876,Z315,Z315⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨(R u107 Z2238 107),(R Z6921 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2968 u26 26),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z579,Z4215,Z579,Z579⟩,⟨(R u90 Z1558 90),Z5306,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨Z2435,(R Z7174 u16 16),Z2435,Z2435⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4692,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1841,(R (R Z5702 u27 27) u91 91),Z1841,Z1841⟩,⟨Z2628,(R Z7339 u16 16),Z2628,Z2628⟩,Z3436⟩⟩,⟨⟨⟨Z159,Z3756,Z159,Z159⟩,⟨(R (R u22 Z1119 22) u30 30),Z4934,(R (R u22 Z1119 22) u30 30),(R (R u22 Z1119 22) u30 30)⟩,⟨(R u102 Z2077 102),(R Z6766 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2834,(R (R Z7577 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z359,(R (R (R Z4002 u27 27) u72 72) u91 91),Z359,Z359⟩,⟨(R u90 Z1348 90),(R Z5161 u78 78),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2271 107),(R Z6950 u30 30),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u90 Z2991 90)⟩,⟨⟨Z610,(R (R Z4474 u27 27) u91 91),Z610,Z610⟩,⟨Z1625,Z5379,Z1625,Z1625⟩,⟨(R u113 Z2506 113),(R Z7229 u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z960 u27 27),(R Z4750 u72 72),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1883,Z5771,Z1883,Z1883⟩,⟨Z2653,(R (R Z7366 u16 16) u30 30),Z2653,Z2653⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3561,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1006,(R Z4795 u72 72),Z1006,Z1006⟩,⟨(R u102 Z1979 102),Z5812,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2678,Z7413,Z2678,Z2678⟩⟩,⟨⟨(R Z193 u72 72),Z3811,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u87 Z1193 87),Z5018,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2178,(R Z6809 u30 30),Z2178,Z2178⟩,⟨Z2873,(R Z7656 u30 30),Z2873,Z2873⟩⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,⟨(R u90 Z1451 90),(R Z5192 u78 78),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 Z2317 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4505 u27 27) u91 91),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5666 u27 27) u91 91),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2528 49),(R Z7302 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R Z4864 u72 72),Z1029,Z1029⟩,⟨Z1996,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1996,Z1996⟩,⟨(R Z2755 u38 38),(R Z7456 u30 30),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u22 Z250 22),Z3858,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨Z1221,(R Z5067 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2225 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4172 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u93 Z1507 93),Z5270,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2358 109),(R Z7086 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z775,Z4584,Z775,Z775⟩,⟨Z1781,(R (R Z5690 u27 27) u91 91),Z1781,Z1781⟩,⟨(R u49 Z2579 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3694,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1098 22),(R Z4912 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2054,(R (R Z6670 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2815,Z7526,Z2815,Z2815⟩⟩,⟨⟨(R Z326 u23 23),Z3880,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u90 Z1336 90),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2243 43),(R Z6926 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2973,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R Z590 u16 16),Z4240,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R Z5356 u27 27) u91 91),(R (R (R Z1594 u23 23) u27 27) u29 29),(R (R (R Z1594 u23 23) u27 27) u29 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7178 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4716,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1853,(R (R Z5706 u27 27) u91 91),Z1853,Z1853⟩,⟨Z2639,(R Z7345 u16 16),Z2639,Z2639⟩,Z3452⟩⟩,⟨⟨⟨Z163,Z3761,Z163,Z163⟩,⟨(R u87 Z1177 87),Z4946,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u102 Z2086 102),(R (R Z6770 u16 16) u30 30),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2844,(R Z7598 u30 30),Z2844,Z2844⟩⟩,⟨⟨Z366,(R Z4011 u72 72),Z366,Z366⟩,⟨(R u90 Z1352 90),(R Z5172 u78 78),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2275 107),(R Z6962 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z615,(R (R Z4486 u27 27) u91 91),Z615,Z615⟩,⟨(R (R Z1650 u16 16) u64 64),Z5385,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7259 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z986 u91 91),(R (R Z4758 u72 72) u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1887,Z5776,Z1887,Z1887⟩,⟨Z2661,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2661,Z2661⟩,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z993,(R (R Z4765 u72 72) u78 78),Z993,Z993⟩,⟨(R u45 Z1905 45),Z5783,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2667,(R Z7390 u16 16),Z2667,Z2667⟩⟩,⟨⟨Z175,Z3767,Z175,Z175⟩,⟨(R u87 Z1182 87),(R (R Z4993 u27 27) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6781,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2853,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R Z377 u16 16),(R Z4040 u72 72),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u90 Z1357 90),(R Z5177 u78 78),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 Z2299 45),Z6978,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u45 Z625 45),(R (R Z4492 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1662,Z5398,Z1662,Z1662⟩,⟨(R u113 Z2516 113),Z7276,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1017,(R (R (R Z4840 u27 27) u72 72) u91 91),Z1017,Z1017⟩,⟨(R u102 Z1985 102),Z5861,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2688 49),(R Z7425 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1200 87),Z5025,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2204,(R (R Z6828 u64 64) u128 128),Z2204,Z2204⟩,⟨(R Z2887 u128 128),(R (R Z7672 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u90 Z488 90),Z4116,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1457,Z5205,Z1457,Z1457⟩,⟨(R u109 Z2327 109),(R (R Z7036 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3098⟩,⟨⟨(R Z746 u16 16),(R (R Z4510 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,(R (R Z5671 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u113 Z2549 113),(R Z7307 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1034,(R Z4873 u72 72),Z1034,Z1034⟩,⟨Z2020,(R Z6366 u30 30),Z2020,Z2020⟩,⟨(R u102 Z2774 102),(R (R Z7473 u64 64) u128 128),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨(R Z269 u38 38),Z3863,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1245,(R Z5079 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2230 107),Z6899,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2947,(R Z7778 u30 30),Z2947,Z2947⟩⟩,⟨⟨(R u107 Z545 107),Z4190,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u93 Z1515 93),Z5276,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7139 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z822,Z4616,Z822,Z822⟩,⟨(R u107 Z1818 107),(R (R Z5695 u27 27) u91 91),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2604 113),(R Z7330 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3417⟩⟩,⟨⟨⟨Z139,Z3712,Z139,Z139⟩,⟨(R u22 Z1107 22),(R Z4920 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2059,(R Z6732 u16 16),Z2059,Z2059⟩,⟨(R u87 Z2822 87),(R Z7536 u30 30),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z344,Z3885,Z344,Z344⟩,⟨(R u90 Z1341 90),(R Z5150 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2248 43),Z6933,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2984,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2984,Z2984⟩⟩,⟨⟨Z599,Z4274,Z599,Z599⟩,⟨(R u87 Z1606 87),(R (R Z5361 u27 27) u91 91),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R Z2484 u128 128),(R Z7186 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u90 Z923 90),(R Z4741 u72 72),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1862,Z5757,Z1862,Z1862⟩,⟨Z2646,(R Z7356 u16 16),Z2646,Z2646⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z998,(R Z4774 u72 72),Z998,Z998⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5787,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2671,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨Z182,Z3774,Z182,Z182⟩,⟨(R u87 Z1186 87),(R (R Z4998 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6788,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2862 u64 64),(R (R Z7632 u64 64) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R Z5181 u78 78),Z1430,Z1430⟩,⟨(R u45 Z2309 45),(R (R Z7000 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 Z659 109),(R (R Z4496 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1673 u128 128),Z5409,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2521 113),(R Z7293 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1021,(R (R (R Z4845 u27 27) u72 72) u91 91),Z1021,Z1021⟩,⟨(R u102 Z1989 102),Z5869,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2713 113),(R Z7435 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1214 22),Z5042,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u43 Z2213 43),(R Z6849 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2891 u128 128),(R (R Z7686 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z500,(R (R (R Z4142 u27 27) u78 78) u91 91),Z500,Z500⟩,⟨(R u93 Z1493 93),(R (R Z5252 u27 27) u91 91),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R Z7055 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3102⟩,⟨⟨Z752,Z4568,Z752,Z752⟩,⟨(R u102 Z1768 102),(R (R Z5676 u27 27) u91 91),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u113 Z2553 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3385⟩⟩,⟨⟨⟨Z87,Z3660,Z87,Z87⟩,⟨Z1040,(R Z4900 u72 72),Z1040,Z1040⟩,⟨Z2032,(R Z6574 u30 30),Z2032,Z2032⟩,⟨Z2789,(R (R Z7485 u64 64) u128 128),Z2789,Z2789⟩⟩,⟨⟨Z304,Z3873,Z304,Z304⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R Z5085 u78 78),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,⟨(R u107 Z2235 107),(R Z6917 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,(R Z7783 u30 30),Z2958,Z2958⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4208 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5295,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4680,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u107 Z1830 107),(R (R Z5699 u27 27) u91 91),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3432⟩⟩,⟨⟨⟨Z152,Z3719,Z152,Z152⟩,⟨(R (R u22 Z1116 22) u30 30),Z4930,(R (R u22 Z1116 22) u30 30),(R (R u22 Z1116 22) u30 30)⟩,⟨Z2069,(R (R Z6763 u64 64) u128 128),Z2069,Z2069⟩,⟨(R u87 Z2831 87),Z7568,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z354,(R Z3976 u72 72),Z354,Z354⟩,⟨(R u90 Z1345 90),(R Z5155 u78 78),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u43 Z2252 43),Z6939,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u90 Z2988 90),(R (R Z7847 u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z606,Z4300,Z606,Z606⟩,⟨(R u93 (R u87 Z1613 87) 93),Z5376,(R u93 (R u87 Z1613 87) 93),(R u93 (R u87 Z1613 87) 93)⟩,⟨(R u49 Z2491 49),(R Z7206 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3226⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z4747 u72 72),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1879,Z5768,Z1879,Z1879⟩,⟨Z2650,(R (R Z7363 u16 16) u30 30),Z2650,Z2650⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1003,(R (R (R Z4787 u27 27) u72 72) u91 91),Z1003,Z1003⟩,⟨(R u102 Z1973 102),Z5806,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2675,Z7406,Z2675,Z2675⟩⟩,⟨⟨(R Z189 u72 72),Z3799,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u87 Z1190 87),Z5012,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2175,(R Z6797 u30 30),Z2175,Z2175⟩,⟨Z2867,(R Z7653 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z459,(R (R Z4076 u27 27) u91 91),Z459,Z459⟩,⟨(R (R Z1434 u26 26) u27 27),(R Z5189 u78 78),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u109 Z2314 109),(R Z7006 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3067⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4500 u27 27) u91 91),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R Z1677 u128 128),Z5416,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u49 Z2525 49),(R Z7297 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1026,(R Z4859 u72 72),Z1026,Z1026⟩,⟨(R u102 Z1993 102),(R Z6172 u16 16),(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨Z2734,(R (R Z7452 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z244,Z3849,Z244,Z244⟩,⟨Z1218,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1218,Z1218⟩,⟨(R u43 Z2222 43),(R Z6853 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),(R Z7735 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z512,(R Z4164 u78 78),Z512,Z512⟩,⟨(R u93 Z1503 93),(R (R Z5256 u27 27) u91 91),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u45 Z2339 45),(R Z7066 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z772,Z4578,Z772,Z772⟩,⟨(R u102 Z1775 102),(R (R Z5687 u27 27) u91 91),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2557 113),(R Z7320 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3684,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 (R u87 Z1082 87) 93),(R Z4905 u78 78),(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨Z2047,(R Z6590 u30 30),Z2047,Z2047⟩,⟨Z2804,Z7507,Z2804,Z2804⟩⟩,⟨⟨Z318,Z3877,Z318,Z318⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R (R Z5131 u27 27) u78 78) u91 91),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u107 Z2239 107),(R Z6922 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2970 u26 26),(R Z7787 u30 30),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z586 u16 16),Z4220,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1572,Z5307,Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R Z7175 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1849,(R (R Z5703 u27 27) u91 91),Z1849,Z1849⟩,⟨Z2633,(R Z7341 u16 16),Z2633,Z2633⟩,Z3437⟩⟩,⟨⟨⟨Z160,Z3758,Z160,Z160⟩,⟨(R (R u22 Z1121 22) u30 30),(R (R Z4940 u27 27) u91 91),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨(R u102 Z2078 102),(R Z6767 u16 16),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2840,(R Z7579 u30 30),Z2840,Z2840⟩⟩,⟨⟨Z360,(R (R (R Z4003 u27 27) u72 72) u91 91),Z360,Z360⟩,⟨(R u90 Z1349 90),(R Z5162 u78 78),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2272 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u90 Z2992 90)⟩,⟨⟨Z612,(R (R Z4476 u27 27) u91 91),Z612,Z612⟩,⟨Z1630,Z5380,Z1630,Z1630⟩,⟨(R u113 Z2507 113),(R (R Z7237 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R Z962 u23 23) u27 27),(R (R Z4751 u72 72) u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1884,Z5772,Z1884,Z1884⟩,⟨Z2654,(R (R Z7367 u16 16) u30 30),Z2654,Z2654⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3581,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1007,(R Z4796 u72 72),Z1007,Z1007⟩,⟨(R u102 Z1981 102),Z5814,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2679,(R Z7414 u30 30),Z2679,Z2679⟩⟩,⟨⟨Z194,Z3818,Z194,Z194⟩,⟨(R u87 Z1194 87),Z5019,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2195,(R Z6820 u30 30),Z2195,Z2195⟩,⟨Z2878,(R Z7658 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z472,Z4096,Z472,Z472⟩,⟨(R u90 Z1452 90),(R (R Z5196 u27 27) u91 91),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u109 Z2322 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3077 u64 64)⟩,⟨⟨(R Z696 u30 30),(R (R Z4506 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5667 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2529 49),(R Z7303 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z4865 u72 72),Z1030,Z1030⟩,⟨Z2006,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2006,Z2006⟩,⟨Z2762,(R Z7457 u30 30),Z2762,Z2762⟩⟩,⟨⟨(R u22 Z255 22),Z3859,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1226 u23 23),(R Z5069 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2226 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4176 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u93 Z1509 93),Z5271,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R Z7098 u30 30),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z776,Z4586,Z776,Z776⟩,⟨(R u43 Z1789 43),(R (R Z5691 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2586 49),(R Z7325 u16 16),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3696,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1099 22),(R Z4914 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2055,(R Z6715 u16 16),Z2055,Z2055⟩,⟨(R u87 Z2817 87),(R (R Z7530 u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u87 Z340 87),Z3881,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u90 Z1337 90),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2244 43),(R Z6927 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u90 Z2976 90),(R Z7791 u30 30),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z591 u16 16),Z4252,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R Z5357 u27 27) u91 91),(R (R (R Z1598 u23 23) u27 27) u29 29),(R (R (R Z1598 u23 23) u27 27) u29 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7180 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4720,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1856,(R (R Z5707 u27 27) u91 91),Z1856,Z1856⟩,⟨Z2640,(R Z7347 u16 16),Z2640,Z2640⟩,Z3454⟩⟩,⟨⟨⟨Z164,Z3762,Z164,Z164⟩,⟨(R u87 Z1178 87),Z4948,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u102 Z2087 102),(R Z6774 u16 16),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2846,(R Z7599 u30 30),Z2846,Z2846⟩⟩,⟨⟨Z369,(R Z4012 u72 72),Z369,Z369⟩,⟨(R u90 Z1353 90),(R Z5173 u78 78),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2276 107),Z6967,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z616,(R (R Z4488 u27 27) u91 91),Z616,Z616⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5386,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2511 113),(R Z7260 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z989,(R (R Z4759 u72 72) u78 78),Z989,Z989⟩,⟨Z1888,Z5777,Z1888,Z1888⟩,⟨Z2663,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2663,Z2663⟩,Z3501⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31612 ok31612)
